import Paper.Lower.Environment

/-!
# Trace-decreasing clean records within a trace-preserving flagged slot
-/

namespace QuantumSwitch.Accuracy.Lower.FlagWindow

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Young
open scoped Kronecker Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {n s : ℕ} {T X Y : Register} {R E Z W : Type}
  [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  [Fintype R] {c : Comb T X Y n} {b : Base T E n}
  (ι : R ↪ E) (d : E) {A : R → CMatrix T}

/- Reading an active flag annihilates every other branch of the instrument. -/
omit [Fintype Z] [Fintype W] [DecidableEq W] in
theorem selected_seen (D : R → CMatrix W) {F : E → CMatrix T} (h : ∀ i, F (ι i) = A i) :
    seen F (readStep (Z := Z) ι d D) = seen (embed ι A) (readStep (Z := Z) ι d D) := by
  ext ⟨⟨⟨z,w⟩,e⟩,x⟩ ⟨⟨u,v⟩,y⟩
  rw [seen, seen, Matrix.of_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : ∃ i, f = ι i
  · obtain ⟨i,rfl⟩ := hf
    rw [embed_in,h]
  · simp [readStep,embed_zero ι D (not_exists.mp hf)]

theorem step (D : R → CMatrix W) {p : Fin n} (hp : ∀ i, b.family p (ι i) = A i)
    {v : Space c E (Z × W) → ℂ} (hv : v ∈ sector c (Z × W) (b.before p.val))
    {a : ℝ} (h : Bound a (∑ i, D i ⊗ₖ A i)) :
    weight (touch c p (readStep ι d D) v) ≤ a * weight v := by
  have : Nonempty E := ⟨d⟩
  have he := fresh_le (readStep ι d D) (1 : CMatrix ((Z × W) × E)) hv (a := a)
    (fun u => by
      rw [seen_iso (b.iso p),selected_seen ι d D hp]
      exact read_seen_bound ι d D A h u)
  rwa [touch_identity] at he

/-- An arbitrary set of physical times, with no conditioning on the flags
seen between consecutive selected positions. -/
theorem on_positions (u : W → ℂ) (D : ℕ → R → CMatrix W) (f : Fin s ↪o Fin n)
    (he : ∀ i j, b.family (f i) (ι j) = A j)
    {v : Space c E Z → ℂ} (hv : v ∈ sector c Z (b.before 0)) (hu : weight u = 1)
    {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hD : ∀ m, Bound (a m) (∑ i, D m i ⊗ₖ A i)) :
    weight (contract c ι f d (sequential u D s) v) ≤
      (∏ m ∈ Finset.range s, a m) * weight v := by
  induction s with
  | zero => rw [initial_weight,hu]; simp
  | succ s ih =>
    rw [sequential,contract_next]
    let p := f (Fin.last s)
    have hh : v ∈ sector c Z (b.before p.val) :=
      sector_mono (fun _ h j _ => h j (Nat.zero_le _)) hv
    have hl : ∀ i, init f i < p := fun i => f.strictMono i.castSucc_lt_last
    have hp := contract_before u D ι d p (init f) hl hh
    refine (step ι d (D s) (he (Fin.last s)) hp (hD s)).trans ?_
    rw [Finset.prod_range_succ,mul_comm _ (a s),mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (init f) (fun i => he i.castSucc)) (ha s)

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
