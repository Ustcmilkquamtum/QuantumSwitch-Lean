import Accuracy.TwoSidedCorrection.Taylor
import Accuracy.TwoSidedCorrection.Normalization

/-!
# Cancellation after polar normalization

The exact Gram matrix and the numerator from (94)–(96) are expressed on
the same input and output spaces. The estimate on the normalized error
also applies to a numerator with an additional perturbation.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem opNorm_le_one_of_projection (P : Matrix α α ℂ)
    (hp : Pᴴ = P) (hP : P * P = P) : ‖P‖ ≤ 1 := by
  rw [opNorm_le_one_iff_gram_le_one, hp, hP, Matrix.le_iff]
  have h := posSemidef_conjTranspose_mul_self (1 - P)
  rw [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero] at h
  exact h

theorem opNorm_complement_le_one (P : Matrix α α ℂ)
    (hp : Pᴴ = P) (hP : P * P = P) : ‖1 - P‖ ≤ 1 := by
  apply opNorm_le_one_of_projection
  · rw [conjTranspose_sub, conjTranspose_one, hp]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self,
      sub_zero]

/-- R in (94) on the original input space. D embeds the isometry with
the resource appended. -/
def idealGram (H P : Matrix α α ℂ) (D : Matrix α γ ℂ) : Matrix γ γ ℂ :=
  Dᴴ * ((1 + H) * P * (1 + H)) * D

omit [Fintype γ] [DecidableEq γ] in
theorem idealGram_eq (H P : Matrix α α ℂ) (D : Matrix α γ ℂ)
    (hh : Hᴴ = H) (hp : Pᴴ = P) (hP : P * P = P) :
    idealGram H P D = (P * (1 + H) * D)ᴴ * (P * (1 + H) * D) := by
  have merge (X : Matrix α γ ℂ) : P * (P * X) = P * X := by
    rw [← Matrix.mul_assoc, hP]
  simp only [idealGram, conjTranspose_mul, conjTranspose_add, hh, hp, conjTranspose_one,
    Matrix.mul_assoc, merge]

theorem idealGram_deficit (H P : Matrix α α ℂ) (D : Matrix α γ ℂ)
    (hh : Hᴴ = H) (hp : Pᴴ = P) (hP : P * P = P)
    (hPD : P * D = D) (hm : Dᴴ * ((1 + H) * (1 + H)) * D = 1) :
    ‖1 - idealGram H P D‖ ≤ ‖H * D‖ ^ 2 := by
  have hDP : Dᴴ * P = Dᴴ := by
    simpa only [conjTranspose_mul, hp] using congrArg Matrix.conjTranspose hPD
  rw [idealGram, preparation_gram H P D hDP hPD hm, sub_sub_cancel]
  have eq : Dᴴ * (H * (1 - P) * H) * D = (H * D)ᴴ * (1 - P) * (H * D) := by
    simp only [conjTranspose_mul, hh, Matrix.mul_assoc]
  rw [eq, pow_two]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [l2_opNorm_conjTranspose] using
    right_contraction (opNorm_complement_le_one P hp hP) (H * D)ᴴ

/-- The entire second-order Taylor polynomial agrees with the numerator
required for the cancellation in (96). -/
theorem ideal_polynomial (H P : Matrix α α ℂ) (J : Matrix α β ℂ)
    (V : Matrix β γ ℂ) (hP : P * P = P) (hp : Pᴴ = P)
    (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1)
    (hint : P * J = J * (V * Vᴴ)) (hm : Jᴴ * ((1 + H) * (1 + H)) * J = 1) :
    let D := J * V
    numerator₂ (generator H P) (secondGenerator H P) Jᴴ (Jᴴ * H) D (P * H * D) =
      V + (2⁻¹ : ℂ) • (V * (idealGram H P D - 1)) := by
  intro D
  have hPD : P * D = D := by
    unfold D
    rw [← Matrix.mul_assoc, hint]
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hjd : Jᴴ * D = V := by rw [show D = J * V by rfl, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have h := compressed_second_order H P J V hP hp hJ hV hint hm
  change Jᴴ * (linearTerm H P + linearTerm H P + doubleQuadratic H P) * D =
    V * (idealGram H P D - 1) at h
  rw [← h]
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  apply (smul_right_injective _ htwo)
  dsimp only
  rw [smul_add, smul_smul, mul_inv_cancel₀ htwo, one_smul, numerator₂, hjd]
  simp only [smul_add, smul_smul, mul_inv_cancel₀ htwo, one_smul]
  simp only [two_smul, linearTerm, doubleQuadratic, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc, hPD]
  abel

omit [DecidableEq β] in
/-- A numerator whose second-order correction is V(R−1)/2 retains only
the numerator error and a squared Gram deficit after normalization. -/
theorem normalized_error {R : Matrix γ γ ℂ} (hR : R.PosSemidef)
    (h : ‖1 - R‖ ≤ 1 / 2) (N V : Matrix β γ ℂ) (hV : ‖V‖ ≤ 1) {ε : ℝ}
    (hn : ‖N - (V + (2⁻¹ : ℂ) • (V * (R - 1)))‖ ≤ ε) :
    ‖N * normalizer R - V‖ ≤ 2 * ε + 4 * ‖1 - R‖ ^ 2 := by
  have hδ : 0 ≤ ‖1 - R‖ := norm_nonneg _
  have hε := (norm_nonneg _).trans hn
  have hs : ‖(2⁻¹ : ℂ) • (V * (R - 1))‖ ≤ ‖1 - R‖ / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_two, ← div_eq_inv_mul, norm_sub_rev (1 : Matrix γ γ ℂ)]
    exact div_le_div_of_nonneg_right (left_contraction hV _) zero_le_two
  have hnv : ‖N - V‖ ≤ ε + ‖1 - R‖ / 2 := by
    have hsum := (norm_add_le _ _).trans (add_le_add hn hs)
    rw [sub_add_eq_sub_sub, sub_add_cancel] at hsum
    exact hsum
  have hmid := normalize_amplitude hR h N V hV
  have hsum := (norm_add_le _ _).trans (add_le_add hmid hn)
  have heq : N * normalizer R - (N + (2⁻¹ : ℂ) • (V * (1 - R))) +
      (N - (V + (2⁻¹ : ℂ) • (V * (R - 1)))) = N * normalizer R - V := by
    rw [← neg_sub R (1 : Matrix γ γ ℂ), Matrix.mul_neg, smul_neg]
    abel
  rw [heq] at hsum
  refine hsum.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hnv (show 0 ≤ 2 * ‖1 - R‖ by positivity),
    mul_le_mul_of_nonneg_left h hε]

/-- Cubic error for the ideal amplitude of (96) with all constants shown.
The two-insertion bound in (89) enters through the edge estimates. -/
theorem ideal_amplitude [Nonempty α] (H P : Matrix α α ℂ) (J : Matrix α β ℂ)
    (V : Matrix β γ ℂ) (hH : Hᴴ = H) (hP : P * P = P) (hp : Pᴴ = P)
    (hJ : Jᴴ * J = 1) (hV : Vᴴ * V = 1)
    (hint : P * J = J * (V * Vᴴ)) (hm : Jᴴ * ((1 + H) * (1 + H)) * J = 1)
    {t C B : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hC : 0 ≤ C)
    (hδ : ‖H * (J * V)‖ ^ 2 ≤ C * t ^ 2) (hsmall : C * t ^ 2 ≤ 1 / 2)
    (e : EdgeBounds (generator H P) (secondGenerator H P) Jᴴ (Jᴴ * H)
      (J * V) (P * H * (J * V)) (C * t) (C * t ^ 2))
    (hB : ‖generator H P + secondGenerator H P‖ ≤ B) :
    let D := J * V
    let R := idealGram H P D
    ‖Jᴴ * (1 + H) * NormedSpace.exp (generator H P + secondGenerator H P) *
        (P * (1 + H) * D) * normalizer R - V‖ ≤
      (18 + 6 * Real.exp B * (1 + 2 * B)) * C ^ 2 * t ^ 3 := by
  intro D R
  have hPD : P * D = D := by
    unfold D
    rw [← Matrix.mul_assoc, hint]
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hmoment : Dᴴ * ((1 + H) * (1 + H)) * D = 1 := by
    unfold D
    rw [conjTranspose_mul]
    simpa only [Matrix.mul_assoc, Matrix.one_mul] using
      (congrArg (fun A : Matrix β β ℂ => Vᴴ * A * V) hm).trans (by rw [Matrix.mul_one, hV])
  have hR : R.PosSemidef := by
    unfold R
    rw [idealGram_eq H P D hH hp hP]
    exact posSemidef_conjTranspose_mul_self _
  have hbound : ‖1 - R‖ ≤ C * t ^ 2 :=
    (idealGram_deficit H P D hH hp hP hPD hmoment).trans hδ
  have hn := numerator_cubic (generator H P) (secondGenerator H P) Jᴴ (Jᴴ * H)
    D (P * H * D) ht ht1 hC e hB
  rw [ideal_polynomial H P J V hP hp hJ hV hint hm] at hn
  rw [Matrix.mul_add Jᴴ, Matrix.mul_one, Matrix.mul_add P, Matrix.mul_one, Matrix.add_mul P, hPD]
  refine (normalized_error hR (hbound.trans hsmall) _ _ (opNorm_le_one_of_isometry hV) hn).trans ?_
  have h4 : ‖1 - R‖ ^ 2 ≤ C ^ 2 * t ^ 3 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht ht1 (by decide : 3 ≤ 2 * 2)) (sq_nonneg _)
  linarith only [h4]

end

end QuantumSwitch.Accuracy.TwoSided
