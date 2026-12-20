import Accuracy.Lower.Frame.Replacement

/-!
# A simultaneous replacement estimate

The occurrence can consume an additional index. Its local operator is
the row of the individual variations. The input register storing the
index gives the sum of the original squared norms.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped Kronecker

variable {T X Y : Register} {n : ℕ} {E R L : Type} [Fintype E] [Fintype R] [Fintype L]
  [DecidableEq R] [DecidableEq L] {C : Comb T X Y n} {b : Base T E n}
  {s : Fin n}

def rowRule (R : Type) [DecidableEq R] (F : L → E → CMatrix T) :
    Rule T E (L × R) R :=
  fun a j => if j.2 = a then F j.1 else 0

def stay (R : Type) [DecidableEq R] (A : E → CMatrix T) : Rule T E R R :=
  fun a j => if j = a then A else 0

def atLabel (C : Comb T X Y n) (E R : Type) (l : L) :
    (Space C E R → ℂ) →ₗ[ℂ] (Space C E (L × R) → ℂ) where
  toFun v z := if l = z.1.1 then v (z.1.2,z.2) else 0
  map_add' u v := by funext z; by_cases h : l = z.1.1 <;> simp [h]
  map_smul' a v := by funext z; by_cases h : l = z.1.1 <;> simp [h]

def gather (v : L → Space C E R → ℂ) : Space C E (L × R) → ℂ :=
  fun z => v z.1.1 (z.1.2,z.2)

omit [Fintype R] [Fintype E] [DecidableEq R] in
theorem gather_eq (v : L → Space C E R → ℂ) :
    gather v = ∑ l, atLabel C E R l (v l) := by
  funext z
  simp [gather, atLabel]

omit [DecidableEq R] [DecidableEq L] in
theorem gather_weight (v : L → Space C E R → ℂ) :
    weight (gather v) = ∑ l, weight (v l) := by
  simp only [weight, Fintype.sum_prod_type, gather]

omit [Fintype R] [Fintype E] [Fintype L] in
theorem atLabel_atom (A : Family T E n) (r : R) (x : X) (l : L) :
    atLabel C E R l (atom C A r x) = atom C A (l,r) x := by
  funext ⟨⟨a,t⟩,z⟩
  simp [atLabel, atom, ite_and]

theorem row_pair {u v : Space C E R → ℂ} {F : L → E → CMatrix T}
    {l : L} (h : (u,v) ∈ replacement C R b s (F l)) :
    (u,atLabel C E R l v) ∈ paired C b s (rowRule R F) (stay (L × R) (b.family s)) := by
  change ((u,v).1,atLabel C E R l (u,v).2) ∈ _
  generalize (u,v) = z at *
  induction h using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨A,hA,r,x,rfl⟩
    have hp := pair_insert (c := C) hA (l,r) x (rowRule R F) (stay (L × R) (b.family s))
    unfold rowRule stay at hp
    rw [insert_diagonal _ _ _ (Prod.snd : L × R → R) (fun j => F j.1),
      insert_diagonal _ _ _ (fun j : L × R => j) (fun _ => b.family s)] at hp
    rw [← hA s le_rfl, Function.update_eq_self, hA s le_rfl] at hp
    simp only [atLabel_atom]
    exact hp
  | zero => simp; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj =>
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact Submodule.add_mem _ hi hj
  | smul z _ _ hi =>
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul]
    exact Submodule.smul_mem _ z hi

theorem row_pairs {u v : L → Space C E R → ℂ} {F : L → E → CMatrix T}
    (h : ∀ l, (u l,v l) ∈ replacement C R b s (F l)) :
    (∑ l, u l,gather v) ∈ paired C b s (rowRule R F) (stay (L × R) (b.family s)) := by
  rw [gather_eq, pair_sum]
  exact Submodule.sum_mem _ fun l _ => row_pair (h l)

theorem stay_isometry (R : Type) [Fintype R] [DecidableEq R]
    {A : E → CMatrix T} (ha : innerStep A A = 1) :
    (localOp (stay R A))ᴴ * localOp (stay R A) = 1 := by
  rw [← effect_eq]
  ext ⟨r,x⟩ ⟨t,y⟩
  simp only [effect, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · by_cases h : r = t
    · subst t
      simp [stay, ha, Matrix.one_apply]
    · simp [stay, Ne.symm h, h, innerStep]
  · intro a _ ha'
    simp [stay, Ne.symm ha', innerStep]

/-- Row bound with no spectator. -/
def rowTable (F : L → E → CMatrix T) : Matrix (E × T) (L × T) ℂ :=
  Matrix.of fun p q => F q.1 p.1 p.2 q.2

omit [DecidableEq L] in
theorem row_rule_bound {F : L → E → CMatrix T} {a : ℝ} (R : Type) [Fintype R]
    [DecidableEq R] (h : Bound a (rowTable F)) : Bound a (localOp (rowRule R F)) := by
  let e : ((L × R) × T) ≃ (R × L × T) :=
    (Equiv.prodCongr (Equiv.prodComm L R) (Equiv.refl T)).trans (Equiv.prodAssoc R L T)
  let f := Equiv.prodAssoc R E T
  have he : localOp (rowRule R F) = Matrix.of fun i j =>
      ((1 : CMatrix R) ⊗ₖ rowTable F) (f i) (e j) := by
    ext ⟨⟨r,i⟩,x⟩ ⟨⟨l,t⟩,y⟩
    by_cases h : r = t
    · subst t; simp [localOp, rowRule, rowTable, e, f, Matrix.one_apply]
    · simp [localOp, rowRule, rowTable, e, f, Matrix.one_apply, h, Ne.symm h]
  rw [he]
  exact h.tensor_left.permute e f

theorem row_estimate [Nonempty E] {u v : L → Space C E R → ℂ} {F : L → E → CMatrix T}
    {a : ℝ} (hF : Bound a (rowTable F))
    (h : ∀ l, (u l,v l) ∈ replacement C R b s (F l)) :
    weight (∑ l, u l) ≤ a * ∑ l, weight (v l) := by
  rw [← gather_weight]
  apply local_bound (row_pairs h)
  apply effect_le
  intro w
  have hi := stay_isometry (L × R) (b.iso s)
  have he : weight (localOp (stay (L × R) (b.family s)) *ᵥ w) = weight w := by
    apply Complex.ofReal_injective
    rw [← overlap_self, ← overlap_self w, adjoint_pair (localOp _) _ _, Matrix.mulVec_mulVec,
      hi, Matrix.one_mulVec]
  rw [he]
  exact row_rule_bound R hF _

end QuantumSwitch.Accuracy.Lower.Frame
