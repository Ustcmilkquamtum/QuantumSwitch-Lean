import Paper.Lower.Environment.Step

/-!
# Iterated fresh-record estimate for arbitrary finite memory
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

open scoped Kronecker

variable {R E Z W : Type} [Fintype W] (u : W → ℂ) (D : ℕ → R → CMatrix W)

/-- The matrix of a test with initial memory u and successive transition
matrices D m, applied in chronological order. -/
def sequential : (s : ℕ) → Matrix W (Words s R) ℂ
  | 0 => of fun w _ => u w
  | m+1 => appendStep (sequential m) (D m)

variable {n s : ℕ} {T X Y : Register} [Fintype R] [Fintype E] [DecidableEq E]
  {c : Comb T X Y n} {ι : R ↪ E} {d : E} (e : Fin 0 ↪o Fin n)

omit [Fintype E] in
theorem contract_initial (v : Space c E Z → ℂ) (z : Z) (w : W) (x : Fin n → E)
    (y : c.env × Y) :
    contract c ι e d (sequential u D 0) v ((z,w),x,y) = u w * v (z,x,y) := by
  rw [contract_apply, ite_eq_left (Subsingleton.elim _ _)]
  have h (a : Words 0 E) : overwrite e.toEmbedding x a = x := by
    rw [show a = x ∘ e.toEmbedding from Subsingleton.elim _ _, overwrite_self]
  simp [sequential,h]

variable [Fintype Z]

theorem initial_weight (ι : R ↪ E) (d : E) (v : Space c E Z → ℂ) :
    weight (contract c ι e d (sequential u D 0) v) = weight u * weight v := by
  rw [weight, ← Equiv.sum_comp (rearrange (E := E) (Z := Z) (W := W) c).symm,
    Fintype.sum_prod_type]
  rw [weight, weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨z,x,y⟩ _ => ?_
  simp only [rearrange, Equiv.coe_fn_symm_mk, contract_initial, norm_mul, mul_pow,
    ← Finset.sum_mul]

variable [DecidableEq W] [DecidableEq Z] {b : Base T E n} {v : Space c E Z → ℂ}

omit [Fintype Z] in
theorem initial_before {m : ℕ} (ι : R ↪ E) (d : E) (hv : v ∈ sector c Z (b.before m)) :
    contract c ι e d (sequential u D 0) v ∈ sector c (Z × W) (b.before m) := by
  let B : (Space c E Z → ℂ) →ₗ[ℂ] (Space c E (Z × W) → ℂ) := {
    toFun v z := u z.1.2 * v (z.1.1,z.2)
    map_add' _ _ := by funext z; simp [mul_add]
    map_smul' _ _ := by funext z; simp [mul_left_comm] }
  have he : contract c ι e d (sequential u D 0) v = B v := by
    funext ⟨⟨z,w⟩,x,y⟩
    exact contract_initial u D e _ _ _ _ _
  rw [he]
  clear he
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨A,hA,z,x,rfl⟩ := hv
    have h : B (atom c A z x) = ∑ w, u w • atom c A (z,w) x := by
      funext ⟨⟨z',w'⟩,h,y⟩
      by_cases hz : z = z' <;> simp [B, atom, hz, Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (atom_mem hA _ _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul a _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

theorem contract_before (ι : R ↪ E) (d : E) (p : Fin n) (f : Fin s ↪o Fin n)
    (he : ∀ i, f i < p) (hv : v ∈ sector c Z (b.before p.val)) :
    contract c ι f d (sequential u D s) v ∈ sector c (Z × W) (b.before p.val) := by
  induction s with
  | zero => exact initial_before u D f ι d hv
  | succ s ih =>
    rw [sequential, contract_next]
    exact Base.touch_before (he _) _ (ih (init f) (fun i => he i.castSucc))

theorem sequential_bound (ι : R ↪ E) (d : E) (f : Fin s ↪o Fin n)
    {A : R → CMatrix T} (he : ∀ i, b.family (f i) = embed ι A)
    (hv : v ∈ sector c Z (b.before 0)) (hu : weight u = 1)
    {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hD : ∀ m, Bound (a m) (∑ i, D m i ⊗ₖ A i)) :
    weight (contract c ι f d (sequential u D s) v) ≤
      (∏ m ∈ Finset.range s, a m) * weight v := by
  induction s with
  | zero => rw [initial_weight, hu]; simp
  | succ s ih =>
    rw [sequential, contract_next]
    let p := f (Fin.last s)
    have hh : v ∈ sector c Z (b.before p.val) :=
      sector_mono (fun _ h j _ => h j (Nat.zero_le _)) hv
    have hl : ∀ i, init f i < p := fun i => f.strictMono i.castSucc_lt_last
    have hp := contract_before u D ι d p (init f) hl hh
    refine (step_bound ι d (D s) (he (Fin.last s)) hp (hD s)).trans ?_
    rw [Finset.prod_range_succ, mul_comm _ (a s), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (init f) (fun i => he i.castSucc)) (ha s)

end

end QuantumSwitch.Paper.Lower.Environment
