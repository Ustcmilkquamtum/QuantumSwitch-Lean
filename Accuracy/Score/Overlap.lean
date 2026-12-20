import Accuracy.Score.Trace
import Accuracy.Score.BellMetric

/-! # Bell mass against a maximally mixed reference, with arbitrary correlated inputs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

theorem port_partial (t : Fin m) : partialTraceA (port (1 : CMatrix I) t) = 1 := by
  ext x y
  have he : (x t = y t ∧ restrict I t x = restrict I t y) ↔ x = y := by
    constructor
    · exact fun h => (Equiv.funSplitAt t I).injective (Prod.ext h.1 h.2)
    · rintro rfl; exact ⟨rfl,rfl⟩
  simp only [partialTraceA, port_entry, rest_product]
  simp [Matrix.one_apply, ite_and, ← he]

variable [Nonempty I]

theorem port_mixed (t : Fin m) (X : CMatrix (Words m I)) :
    ((J I t * (J I t)ᴴ) * (mixed I ⊗ₖ X)).trace.re =
      X.trace.re / (Fintype.card I : ℝ)^2 := by
  have h : (port (1 : CMatrix I) t * ((1 : CMatrix I) ⊗ₖ X)).trace = X.trace := by
    simpa [port_partial, Matrix.kronecker] using
      (partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right
        (port (1 : CMatrix I) t) X).symm
  have ht := congrArg Complex.re h
  rw [port_one, ← Complex.ofReal_natCast, real_smul, Matrix.smul_mul, real_trace_smul] at ht
  rw [mixed, Matrix.smul_kronecker, Matrix.mul_smul, real_trace_smul, ← ht]
  field_simp

theorem gamma_mixed (X : CMatrix (Words m I)) :
    (Γ I m * (mixed I ⊗ₖ X)).trace.re =
      (m / (Fintype.card I : ℝ)^2) * X.trace.re := by
  simp only [Γ, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, port_mixed, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem high_mixed {α β : ℝ} (ha : 0 < α) (hm : (m : ℝ) ≤ β * (Fintype.card I : ℝ)^2)
    {X : CMatrix (Words m I)} (hx : 0 ≤ X) :
    (high α (Γ I m) * (mixed I ⊗ₖ X)).trace.re ≤ β / α * X.trace.re := by
  have h := pair_mono (high_bound α (Γ_nonneg m).nonneg) (kron_nonneg (mixed_nonneg I) hx)
  rw [Matrix.smul_mul, real_trace_smul, gamma_mixed] at h
  have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hm)
    (Complex.nonneg_iff.mp hx.posSemidef.trace_nonneg).1
  apply (mul_le_mul_iff_right₀ ha).mp
  exact h.trans (h'.trans (by rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']))

end QuantumSwitch.Accuracy.Score
