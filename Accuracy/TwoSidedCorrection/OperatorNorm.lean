import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith

/-!
# Rectangular operator-norm estimates for the two-sided construction

Throughout this directory the unadorned matrix norm denotes the Euclidean
operator norm. The estimates do not depend on any of the dimensions.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [DecidableEq β] in
theorem opNorm_le_one_iff_gram_le_one (K : Matrix β α ℂ) :
    ‖K‖ ≤ 1 ↔ Kᴴ * K ≤ 1 := by
  let _ : CStarAlgebra (Matrix α α ℂ) := {}
  have hp : 0 ≤ Kᴴ * K := (posSemidef_conjTranspose_mul_self K).nonneg
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ hp, l2_opNorm_conjTranspose_mul_self]
  simpa only [pow_two, one_mul] using
    (sq_le_sq₀ (norm_nonneg K) (show (0 : ℝ) ≤ 1 by exact zero_le_one)).symm

omit [DecidableEq β] in
theorem opNorm_le_one_of_isometry {K : Matrix β α ℂ} (hk : Kᴴ * K = 1) :
    ‖K‖ ≤ 1 :=
  (opNorm_le_one_iff_gram_le_one _).mpr hk.le

theorem opNorm_one_le (α : Type*) [Fintype α] [DecidableEq α] :
    ‖(1 : Matrix α α ℂ)‖ ≤ 1 :=
  opNorm_le_one_of_isometry (by rw [conjTranspose_one, Matrix.one_mul])

omit [DecidableEq β] in
theorem left_contraction {K : Matrix β α ℂ} (hk : ‖K‖ ≤ 1)
    (A : Matrix α γ ℂ) : ‖K * A‖ ≤ ‖A‖ := by
  exact (l2_opNorm_mul K A).trans (mul_le_of_le_one_left (norm_nonneg _) hk)

omit [DecidableEq γ] in
theorem right_contraction {K : Matrix β α ℂ} (hk : ‖K‖ ≤ 1)
    (A : Matrix γ β ℂ) : ‖A * K‖ ≤ ‖A‖ := by
  exact (l2_opNorm_mul A K).trans (mul_le_of_le_one_right (norm_nonneg _) hk)

theorem compressed_opNorm_le {K : Matrix β α ℂ} (hk : ‖K‖ ≤ 1)
    (A : Matrix β β ℂ) : ‖Kᴴ * A * K‖ ≤ ‖A‖ := by
  refine (right_contraction hk _).trans (left_contraction ?_ _)
  rwa [l2_opNorm_conjTranspose]

omit [DecidableEq α] in
theorem sandwich_opNorm_le (A : Matrix α β ℂ) (B : Matrix β γ ℂ) (C : Matrix γ δ ℂ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul A B) (norm_nonneg C))

omit [Fintype α] [DecidableEq β] in
theorem gram_deficit_eq {K S : Matrix β α ℂ} (hs : Sᴴ * S = 1) :
    1 - Kᴴ * K = Sᴴ * (S - K) + (Sᴴ - Kᴴ) * K := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hs, sub_add_sub_cancel]

/-- The effect lost outside the common amplitude has norm at most twice
the amplitude error. This is the effect estimate immediately before (114). -/
theorem gram_deficit_le {K S : Matrix β α ℂ} (hs : Sᴴ * S = 1)
    (hk : Kᴴ * K ≤ 1) :
    ‖1 - Kᴴ * K‖ ≤ 2 * ‖K - S‖ := by
  have hs' : ‖Sᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact opNorm_le_one_of_isometry hs
  rw [gram_deficit_eq hs, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_sub_rev S K] using left_contraction hs' (S - K)
  · have h := right_contraction ((opNorm_le_one_iff_gram_le_one K).mpr hk) (Sᴴ - Kᴴ)
    rw [← conjTranspose_sub, l2_opNorm_conjTranspose, norm_sub_rev S K, conjTranspose_sub] at h
    exact h

omit [DecidableEq β] in
/-- The polar normalization in equation (102) is deterministic once the
positive inverse square root is defined on the entire program space. -/
theorem normalized_preparation_isometry (A : Matrix β α ℂ) (W : Matrix α α ℂ)
    (hW : Wᴴ = W) (hGram : W * (Aᴴ * A) * W = 1) :
    (A * W)ᴴ * (A * W) = 1 := by
  rw [conjTranspose_mul, hW]
  simpa only [Matrix.mul_assoc] using hGram

end

end QuantumSwitch.Accuracy.TwoSided
