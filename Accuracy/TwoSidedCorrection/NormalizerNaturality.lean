import Accuracy.TwoSidedCorrection.Normalization
import Mathlib.Analysis.Matrix.PosDef

/-!
# Moving a private record past the preparation normalizer

Intertwining positive Grams across a rectangular embedding suffices.
In particular neither the private dilation dimension nor the number of
late spectators enters the implementation of the inverse square root.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem sqrt_full_rank {R : Matrix α α ℂ} (hR : R.PosSemidef)
    (h : ‖1 - R‖ < 1) : IsUnit (psdSqrt R).det := by
  apply (psdSqrt R).isUnit_iff_isUnit_det.mp
  apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
  rw [pow_two, psdSqrt_mul_self_of_posSemidef hR]
  exact full_rank_of_near_one R h

omit [DecidableEq β] in
theorem positive_sum_kernel {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hu : IsUnit P.det) (D : Matrix α β ℂ) (hz : P * D + D * Q = 0) : D = 0 := by
  have htr : (Dᴴ * P * D).trace + (D * Q * Dᴴ).trace = 0 := by
    rw [Matrix.trace_mul_comm (D * Q), Matrix.mul_assoc, ← Matrix.trace_add, ← Matrix.mul_add,
      hz, Matrix.mul_zero, Matrix.trace_zero]
  have hzero : Dᴴ * P * D = 0 := by
    apply (hp.conjTranspose_mul_mul_same D).trace_eq_zero_iff.mp
    refine le_antisymm ?_ (hp.conjTranspose_mul_mul_same D).trace_nonneg
    exact (le_add_of_nonneg_right (hq.mul_mul_conjTranspose_same D).trace_nonneg).trans htr.le
  have hD : psdSqrt P * D = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, (psdSqrt_pos _).isHermitian.eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc Dᴴ, psdSqrt_mul_self_of_posSemidef hp, hzero]
  calc
    D = P⁻¹ * (P * D) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = 0 := by
      have hs : P * D = 0 := by
        rw [← psdSqrt_mul_self_of_posSemidef hp, Matrix.mul_assoc, hD, Matrix.mul_zero]
      rw [hs, Matrix.mul_zero]

theorem normalizer_natural {R : Matrix α α ℂ} {S : Matrix β β ℂ}
    (hR : R.PosSemidef) (hS : S.PosSemidef)
    (h : ‖1 - R‖ < 1) (g : ‖1 - S‖ < 1)
    (D : Matrix α β ℂ) (hd : R * D = D * S) :
    normalizer R * D = D * normalizer S := by
  have he : psdSqrt R * D = D * psdSqrt S := by
    apply sub_eq_zero.mp
    apply positive_sum_kernel (psdSqrt_pos R) (psdSqrt_pos S) (sqrt_full_rank hR h)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (psdSqrt S),
      psdSqrt_mul_self_of_posSemidef hR, psdSqrt_mul_self_of_posSemidef hS,
      Matrix.mul_assoc, hd]
    abel
  unfold normalizer
  calc
    _ = (psdSqrt R)⁻¹ * (D * psdSqrt S) * (psdSqrt S)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (sqrt_full_rank hS g),
        Matrix.mul_one]
    _ = _ := by
      rw [← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (sqrt_full_rank hR h),
        Matrix.one_mul]

end

end QuantumSwitch.Accuracy.TwoSided
