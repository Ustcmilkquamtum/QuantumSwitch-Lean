import Accuracy.Optimal.Precision.Signed.Fresh

/-! # Averaging the calibration error over the fresh coordinate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

theorem ray_pair (x y : Fin k → ℂ) :
    ray x ⊗ₖ ray y = ray (pairVector x y) := by
  ext
  simp [ray,vecMulVec,pairVector]
  ring

theorem score (r : Bit) (A : CMatrix (Pair k)) (z : Pair k → ℂ) (v : Fin k → ℂ) :
    energy (foldPair r (Iso.back A (ray z))) v =
      (k:ℝ)⁻¹ * ∑ i, ‖overlap z (A *ᵥ insert r i *ᵥ v)‖^2 := by
  rw [foldPair,← Complex.coe_smul,energy,Matrix.smul_mulVec,Matrix.sum_mulVec,
    overlap_smul_right,Complex.re_ofReal_mul,overlap_sum_right,Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← insert_back]
  change energy _ v = _
  rw [Iso.back,Iso.back,← energy_pull,← energy_pull]
  exact realForm_ray _ _

theorem back_pos {T U : Type} [Fintype T] [Fintype U] (A : Matrix T U ℂ)
    {Z : CMatrix T} (hz : 0 ≤ Z) : 0 ≤ Iso.back A Z :=
  ((Matrix.nonneg_iff_posSemidef.mp hz).conjTranspose_mul_mul_same _).nonneg

theorem error_cost [NeZero k] (r : Bit) {A : CMatrix (Pair k)} {B : ℝ}
    (h : ProductBound A (B / Real.sqrt k)) {x y : Fin k → ℂ}
    (hx : weight x = 1) (hy : weight y = 1) :
    foldPair r (Iso.back A (ray x ⊗ₖ ray y)) ≤
      (B^2/(k:ℝ)^2) • (1 : CMatrix (Fin k)) := by
  rw [ray_pair]
  refine form_le_of_unit (fold_nonneg _ (back_pos A (ray_nonneg _))).posSemidef.isHermitian ?_
  intro v hv
  change energy _ v ≤ _
  rw [score]
  calc
    _ ≤ (k:ℝ)⁻¹ * (B / Real.sqrt k)^2 := by
      refine mul_le_mul_of_nonneg_left (sum_squares ?_) (by positivity)
      intro w hw
      simp only [← overlap_smul_right,← Matrix.mulVec_smul A,← overlap_sum_right,
        ← Matrix.mulVec_sum,insert_sum]
      split
      · exact h _ _ _ _ hx hy hw hv
      · exact h _ _ _ _ hx hy hv hw
    _ = _ := by rw [div_pow,Real.sq_sqrt (by positivity)]; field_simp


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
