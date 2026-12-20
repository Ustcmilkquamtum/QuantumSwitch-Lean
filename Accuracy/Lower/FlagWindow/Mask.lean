import Paper.Lower.Environment

/-!
# Orthogonal flag slices and untouched environment observables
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

variable {n s : ℕ} {T X Y : Register} {R E Z D : Type} [DecidableEq D]
    (c : Comb T X Y n) (flag : E → D) (ω : Fin n → D)

def mask (v : Space c E Z → ℂ) (z : Space c E Z) : ℂ :=
  if flag ∘ z.2.1 = ω then v z else 0

theorem mask_nonzero {v : Space c E Z → ℂ} {z : Space c E Z}
    (h : mask c flag ω v z ≠ 0) : flag ∘ z.2.1 = ω ∧ v z ≠ 0 := by
  by_cases hz : flag ∘ z.2.1 = ω
  · exact ⟨hz,by simpa [mask,hz] using h⟩
  · exact (h (by simp [mask,hz])).elim

theorem mask_total [Fintype D] [Fintype E] [Fintype Z] (v : Space c E Z → ℂ) :
    ∑ φ, weight (mask c flag φ v) = weight v := by
  rw [weight]
  simp only [weight]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by simp [mask,apply_ite,ite_pow]

variable (ι : R ↪ E) (e : Fin s ↪o Fin n) {clean : D}

omit [DecidableEq D] in
theorem fixed_flag (hf : ∀ i, flag (ι i) = clean)
    (h : Fin n → E) (x : Words s R) (hx : h ∘ e = ι ∘ x) (y : Words s R) :
    flag ∘ overwrite e.toEmbedding h (ι ∘ y) = flag ∘ h := by
  funext p
  by_cases hp : ∃ i, e.toEmbedding i = p
  · obtain ⟨i,rfl⟩ := hp
    have hi : h (e.toEmbedding i) = ι (x i) := congrFun hx i
    rw [Function.comp_apply,overwrite_in,Function.comp_apply,Function.comp_apply,hi,hf,hf]
  · rw [Function.comp_apply,overwrite_out _ (not_exists.mp hp)]; rfl

variable [Fintype E] [DecidableEq E] [Fintype R]

theorem mask_commute (hf : ∀ i, flag (ι i) = clean) (M : CMatrix (Words s R))
    (v : Space c E Z → ℂ) :
    lift c ι e M (mask c flag ω v) = mask c flag ω (lift c ι e M v) := by
  funext z
  by_cases h : ∃ x : Words s R, z.2.1 ∘ e = ι ∘ x
  · obtain ⟨x,hx⟩ := h
    conv_rhs => rw [mask]
    rw [lift_of_record _ _ _ _ _ _ x hx,
      lift_of_record _ _ _ _ _ _ x hx]
    simp only [mask,fixed_flag flag ι e hf z.2.1 x hx]
    split <;> simp_all only [mul_zero, Finset.sum_const_zero]
  · rw [mask,lift_zero _ _ _ _ _ _ (not_exists.mp h),lift_zero _ _ _ _ _ _ (not_exists.mp h)]
    simp

variable [Fintype D] [Fintype Z]

theorem sum_lift (hf : ∀ i, flag (ι i) = clean) (M : CMatrix (Words s R))
    (v : Space c E Z → ℂ) :
    ∑ φ, weight (lift c ι e M (mask c flag φ v)) = weight (lift c ι e M v) := by
  simp only [mask_commute c flag _ ι e hf, mask_total]

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
