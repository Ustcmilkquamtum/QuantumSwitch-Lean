import Accuracy.Score.Polar.Determinant
import QIT.Symmetry.UnitaryTwirl

/-! # Linear changes of variables for the two flat volumes -/

open Matrix QIT MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

def J (A : CMatrix I) : ℝ≥0∞ := ENNReal.ofReal (jac A)
def D (C : Herm I) : ℝ≥0∞ := ENNReal.ofReal (‖C.val.det‖ ^ Fintype.card I)

theorem D_gram (A : CMatrix I) : D (gram A) = J A := by
  simp only [D, gram, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, J, jac]
  rw [pow_mul, sq]

theorem J_mul (A B : CMatrix I) : J (A * B) = J A * J B := by
  simp only [J, jac, Matrix.det_mul, norm_mul, mul_pow]
  exact ENNReal.ofReal_mul (pow_nonneg (norm_nonneg A.det) _)

theorem J_ne_top (A : CMatrix I) : J A ≠ ⊤ := ENNReal.ofReal_ne_top

theorem jac_pos {A : CMatrix I} (hA : IsUnit A) : 0 < jac A := by
  have h := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact pow_pos (norm_pos_iff.mpr h.ne_zero) _

theorem J_ne_zero {A : CMatrix I} (hA : IsUnit A) : J A ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (jac_pos hA)).ne'

theorem scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (ν : Measure E) [IsAddHaarMeasure ν]
    (L : E →ₗ[ℝ] E) {a : ℝ} (hL : |L.det| = a) (ha : 0 < a)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, f (L X) ∂ν) = (ENNReal.ofReal a)⁻¹ * ∫⁻ X, f X ∂ν := by
  have h : L.det ≠ 0 := abs_pos.mp (hL.symm ▸ ha)
  rw [← lintegral_map hf L.continuous_of_finiteDimensional.measurable,
      map_linearMap_addHaar_eq_smul_addHaar ν h, abs_inv, hL, ENNReal.ofReal_inv_of_pos ha,
      lintegral_smul_measure, smul_eq_mul]

variable {A : CMatrix I}

theorem right_scale (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (hA : IsUnit A)
    {f : CMatrix I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, f (X * A) ∂ν) = (J A)⁻¹ * ∫⁻ X, f X ∂ν :=
  scale ν (right A) (by rw [det_right, abs_of_pos (jac_pos hA)]) (jac_pos hA) hf

theorem left_scale (ν : Measure (CMatrix I)) [IsAddHaarMeasure ν] (hA : IsUnit A)
    {f : CMatrix I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ X, f (A * X) ∂ν) = (J A)⁻¹ * ∫⁻ X, f X ∂ν :=
  scale ν (left A) (by rw [det_left, abs_of_pos (jac_pos hA)]) (jac_pos hA) hf

theorem congruence_scale (η : Measure (Herm I)) [IsAddHaarMeasure η] (hA : IsUnit A)
    {f : Herm I → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ C, f (congruence A C) ∂η) = (J A)⁻¹ * ∫⁻ C, f C ∂η :=
  scale η (congruence A) (det_congruence A) (jac_pos hA) hf

end QuantumSwitch.Accuracy.Score.Polar
