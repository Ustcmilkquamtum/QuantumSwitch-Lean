import Accuracy.Optimal.Moments.Highest
import Accuracy.Optimal.Moments.EndpointCost

/-! # Extraction of one orientation after an arbitrary product of letters -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

variable {H : Type} [Fintype H] [DecidableEq H]
  {b p : ℝ} {c e : Bit} {z : ℂ}

omit [NeZero k] in
theorem orientation (C : Couple k H) (X : Register) (b : ℝ) (c e : Bit)
    (z : ℂ) (hz : ‖z‖ = 1) :
    liftOp X (C.balanced c e ((b:ℂ)*z)) =
      ((b:ℂ)*z) • circular (liftOp X (C.paired c e)) (liftOp X (C.paired e c)) z := by
  have hc : ((b:ℂ)*z)*conj z^2 = conj ((b:ℂ)*z) := by
    rw [sq,← mul_assoc, mul_assoc (b:ℂ),Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]
    simp
  rw [circular,smul_add,smul_smul,hc,Couple.balanced,liftOp,
    Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.kronecker_smul]
  rfl

omit [NeZero k] in
theorem recover (C : Couple k H) (T : Op H Y X) (v : X × H → ℂ)
    (c e : Bit) (n : ℕ) (hb : 0 < b)
    (h : ∀ z : ℂ, ‖z‖ ≤ b → mag (T *ᵥ orbit (C.balanced c e z) v n) ≤ p) :
    mag (T *ᵥ orbit (C.paired c e) v n) ≤ p / b^n := by
  apply top_mode _ _ T v
  intro z hz
  have he := h ((b:ℂ)*z) (by simp [hz,Real.norm_of_nonneg hb.le])
  rw [orbit,orientation C X b c e z hz,smul_pow,Matrix.smul_mulVec,Matrix.mulVec_smul,
    mag_scale,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le,hz,mul_one] at he
  exact (le_div_iff₀' (by positivity)).mpr he

omit [NeZero k] in
theorem radius_le (k m : ℕ) (ha : 0 ≤ A) : radius k A m ≤ A^m := by
  have hu : 0 ≤ slope k A m := by unfold slope; positivity
  unfold radius bulk
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hu (by simp)))

end QuantumSwitch.Accuracy.Optimal.Moments
