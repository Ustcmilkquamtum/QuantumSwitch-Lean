import Accuracy.TwoSidedCorrection.OperatorNorm
import QIT.Util.Matrix.PosSqrt
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-!
# Uniform normalization bounds

Accuracy note, Draft 2, equations (94), (96), (102), (103) and (110).
The inverse square root is taken on the entire input space. The error of
the first-order expansion is at most three times the squared Gram deficit.
All bounds are finite-dimensional inequalities with explicit constants.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

def normalizer (R : Matrix α α ℂ) : Matrix α α ℂ := (psdSqrt R)⁻¹

theorem normalizer_pos (R : Matrix α α ℂ) : (normalizer R).PosSemidef :=
  (psdSqrt_pos R).inv

theorem full_rank_of_near_one (R : Matrix α α ℂ) (h : ‖1 - R‖ < 1) :
    IsUnit R := by
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h

theorem normalizer_identities {R : Matrix α α ℂ} (hR : R.PosSemidef)
    (h : ‖1 - R‖ < 1) :
    normalizer R * R * normalizer R = 1 ∧ normalizer R * normalizer R * R = 1 := by
  let S := psdSqrt R
  have hss : S * S = R := psdSqrt_mul_self_of_posSemidef hR
  have hu : IsUnit S := by
    apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
    rw [pow_two, hss]
    exact full_rank_of_near_one R h
  have hdet := S.isUnit_iff_isUnit_det.mp hu
  change S⁻¹ * R * S⁻¹ = 1 ∧ S⁻¹ * S⁻¹ * R = 1
  rw [← hss]
  constructor
  · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hdet]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]

theorem preparation_isometry (A : Matrix β α ℂ) (h : ‖1 - Aᴴ * A‖ < 1) :
    (A * normalizer (Aᴴ * A))ᴴ * (A * normalizer (Aᴴ * A)) = 1 :=
  normalized_preparation_isometry _ _ (normalizer_pos _).isHermitian.eq
    (normalizer_identities (posSemidef_conjTranspose_mul_self _) h).1

/-- For a positive matrix W the scalar inequality |w−1| ≤ |w²−1|
follows from a positive sandwich, avoiding an eigenbasis choice. -/
theorem deviation_le_square_deviation {W : Matrix α α ℂ} (hW : W.PosSemidef) :
    ‖W - 1‖ ≤ ‖W * W - 1‖ := by
  let _ : CStarAlgebra (Matrix α α ℂ) := {}
  have hp : (W * W + (W + W)).PosSemidef := by
    have hsq := posSemidef_conjTranspose_mul_self W
    rw [hW.isHermitian.eq] at hsq
    exact hsq.add (hW.add hW)
  have hle : (W - 1)ᴴ * (W - 1) ≤ (W * W - 1)ᴴ * (W * W - 1) := by
    rw [Matrix.le_iff]
    have heq : (W * W - 1)ᴴ * (W * W - 1) - (W - 1)ᴴ * (W - 1) =
        (W - 1)ᴴ * (W * W + (W + W)) * (W - 1) := by
      simp only [conjTranspose_sub, conjTranspose_mul, hW.isHermitian.eq, conjTranspose_one]
      noncomm_ring
    rw [heq]
    exact hp.conjTranspose_mul_mul_same _
  have hh := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (posSemidef_conjTranspose_mul_self _).nonneg
  rw [l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose_mul_self] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [pow_two] using hh)

theorem normalizer_deviation {R : Matrix α α ℂ} (hR : R.PosSemidef)
    (h : ‖1 - R‖ ≤ 1 / 2) :
    ‖normalizer R * normalizer R - 1‖ ≤ 2 * ‖1 - R‖ ∧
      ‖normalizer R - 1‖ ≤ 2 * ‖1 - R‖ := by
  let W := normalizer R
  have hsq : W * W * R = 1 :=
    (normalizer_identities hR (lt_of_le_of_lt h (by norm_num))).2
  have haux : ‖W * W - 1‖ ≤ ‖W * W‖ * ‖1 - R‖ := by
    have heq : W * W - 1 = W * W * (1 - R) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hsq]
    rw [heq]
    exact Matrix.l2_opNorm_mul _ _
  have hnorm : ‖W * W‖ ≤ 2 := by
    have hn := norm_sub_norm_le (W * W) (1 : Matrix α α ℂ)
    linarith only [hn, opNorm_one_le α, haux,
      mul_le_mul_of_nonneg_left h (norm_nonneg (W * W))]
  have hb := haux.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  exact ⟨hb, (deviation_le_square_deviation (normalizer_pos R)).trans hb⟩

/-- Matrix expansion of R^(-1/2). The estimate holds even when the
program space is larger than the resource support. -/
theorem normalizer_remainder {R : Matrix α α ℂ} (hR : R.PosSemidef)
    (h : ‖1 - R‖ ≤ 1 / 2) :
    ‖normalizer R - 1 - (2⁻¹ : ℂ) • (1 - R)‖ ≤ 3 * ‖1 - R‖ ^ 2 := by
  let W := normalizer R
  have hsq : W * W * R = 1 :=
    (normalizer_identities hR (lt_of_le_of_lt h (by norm_num))).2
  have hid : (2 : ℂ) • (W - 1 - (2⁻¹ : ℂ) • (1 - R)) =
      (W * W - 1) * (1 - R) - (W - 1) * (W - 1) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      one_smul, two_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul _ _ R,
      hsq, Matrix.one_mul]
    noncomm_ring
  obtain ⟨hb, hw⟩ := normalizer_deviation hR h
  have hh := (congrArg norm hid).le.trans ((norm_sub_le _ _).trans
    (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)))
  rw [norm_smul, Complex.norm_two] at hh
  have h1 := mul_le_mul_of_nonneg_right hb (norm_nonneg (1 - R))
  have h2 := mul_self_le_mul_self (norm_nonneg _) hw
  change ‖W - 1 - (2⁻¹ : ℂ) • (1 - R)‖ ≤ _
  linarith only [hh, h1, h2]

/-- (110), before compression of the early program. The product of the
nonconstant numerator and the normalization deviation is included. -/
theorem normalize_amplitude {R : Matrix α α ℂ} (hR : R.PosSemidef)
    (h : ‖1 - R‖ ≤ 1 / 2) (N V : Matrix β α ℂ) (hV : ‖V‖ ≤ 1) :
    ‖N * normalizer R - (N + (2⁻¹ : ℂ) • (V * (1 - R)))‖ ≤
      ‖N - V‖ * (2 * ‖1 - R‖) + 3 * ‖1 - R‖ ^ 2 := by
  have heq : N * normalizer R - (N + (2⁻¹ : ℂ) • (V * (1 - R))) =
      (N - V) * (normalizer R - 1) +
        V * (normalizer R - 1 - (2⁻¹ : ℂ) • (1 - R)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (normalizer_deviation hR h).2 (norm_nonneg _))
  · exact (left_contraction hV _).trans (normalizer_remainder hR h)

end

end QuantumSwitch.Accuracy.TwoSided
