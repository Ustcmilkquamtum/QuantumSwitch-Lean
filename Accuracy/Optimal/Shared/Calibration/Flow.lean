import Accuracy.Optimal.Shared.Calibration.DiagonalMoment
import Accuracy.Optimal.Shared.Calibration.Angle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Conjugate exponential paths and their velocities -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

variable {T : Type} [Fintype T] [DecidableEq T]

def velocity (φ : T → ℝ) (W : Frame T) :=
  orbit W (Matrix.diagonal (fun i => (φ i:ℂ) * Complex.I))

theorem velocity_skew (φ : T → ℝ) (W : Frame T) : star (velocity φ W) = -velocity φ W := by
  have he : (Matrix.diagonal (fun i => (φ i:ℂ) * Complex.I))ᴴ =
      -Matrix.diagonal (fun i => (φ i:ℂ) * Complex.I) := by
    ext i j
    by_cases h : i = j <;> simp [h,Matrix.diagonal_apply,Complex.conj_I]
    grind
  rw [Matrix.star_eq_conjTranspose,velocity,orbit_apply,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,he,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc]

def arc (φ : T → ℝ) (W : Frame T) (t : ℝ) : Frame T :=
  ⟨NormedSpace.exp (t • velocity φ W),by
    let _ : NormedAlgebra ℚ (CMatrix T) := .restrictScalars ℚ ℂ (CMatrix T)
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff,star_smul,star_trivial,velocity_skew,smul_neg]⟩

theorem arc_zero (φ : T → ℝ) (W : Frame T) : arc φ W 0 = 1 := by
  apply Subtype.ext
  change NormedSpace.exp ((0:ℝ) • velocity φ W) = 1
  simp

theorem arc_one (φ : T → ℝ) (W : Frame T) :
    (arc φ W 1).val = W.val * Matrix.diagonal (fun i => phase (φ i)) * W.valᴴ := by
  change NormedSpace.exp ((1:ℝ) • velocity φ W) = _
  rw [one_smul,velocity,orbit_apply,exp_diagonal_unitary]
  rfl

theorem arc_shift (φ : T → ℝ) (W V : Frame T) :
    arc φ (W*V) 1 = W * arc φ V 1 * W⁻¹ := by
  apply Subtype.ext
  change (arc φ (W*V) 1).val = W.val * (arc φ V 1).val * W.valᴴ
  rw [arc_one,arc_one]
  change (W.val*V.val) * _ * (W.val*V.val)ᴴ = _
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem arc_continuous (φ : T → ℝ) :
    Continuous (fun z : Frame T × ℝ => arc φ z.1 z.2) := by
  let _ : NormedAlgebra ℚ (CMatrix T) := .restrictScalars ℚ ℂ (CMatrix T)
  apply Continuous.subtype_mk
  exact NormedSpace.exp_continuous.comp
    (continuous_snd.smul ((orbit_continuous _).comp continuous_fst))

theorem arc_derivative (φ : T → ℝ) (U W : Frame T) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (U * arc φ W s).val)
      ((U * arc φ W t).val * velocity φ W) t := by
  have h := (hasDerivAt_exp_smul_const (velocity φ W) t).const_mul U.val
  rw [← Matrix.mul_assoc] at h
  exact h

variable [Nonempty T]

theorem velocity_moment (φ : T → ℝ) (hf : ∀ i, |φ i| ≤ 8) (ht : |∑ i, φ i| ≤ 8)
    (L : CMatrix T →ₗ[ℝ] ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hl : ∀ A, |L A| ≤ B * hs A) {m : ℕ} (hm : 0 < m) :
    (∫ W : Frame T, |L (velocity φ W)|^(2*m) ∂unitaryHaarMeasure) ≤
      (65536 * B^2*m / Fintype.card T)^m := by
  apply diagonal_moment _ _ _ L hb hl hm
  · simpa using hf
  · rw [← Finset.sum_mul,← Complex.ofReal_sum,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact ht

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
