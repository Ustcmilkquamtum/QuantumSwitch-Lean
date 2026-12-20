import Accuracy.TwoSidedCorrection.ClippingCompression
import Accuracy.TwoSidedCorrection.Ideal
import Accuracy.TwoSidedCorrection.EdgeEstimates

/-!
# Bias and the middle projection in (100)–(103)

Q₀ is the early cutoff on the physical program, J appends that program,
K appends the port resource, A is the raw mean, and P its compression.
The leakage after the first interaction is controlled by the centered
second moment, with no commutation assumption on Q₀ and A.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]


theorem compressed_difference (A : Matrix β β ℂ) {X Y : Matrix β α ℂ}
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖Xᴴ * A * X - Yᴴ * A * Y‖ ≤ 2 * ‖A‖ * ‖Y - X‖ := by
  have he : Xᴴ * A * X - Yᴴ * A * Y = (X - Y)ᴴ * A * X + Yᴴ * (A * (X - Y)) := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hy' : ‖Yᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have h₁ := (right_contraction hx _).trans (l2_opNorm_mul (X - Y)ᴴ A)
  rw [l2_opNorm_conjTranspose] at h₁
  have h₂ := (left_contraction hy' _).trans (l2_opNorm_mul A (X - Y))
  rw [he, norm_sub_rev Y X]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans (le_of_eq (by ring))

theorem outside_cutoff (Q₀ A : Matrix β β ℂ) (J : Matrix β α ℂ)
    (hp : Q₀ᴴ = Q₀) (hP : Q₀ * Q₀ = Q₀) (hj : ‖J‖ ≤ 1) :
    ‖Jᴴ * (Q₀ * A * Q₀) * J - Jᴴ * A * J‖ ≤ 2 * ‖A‖ * ‖(1 - Q₀) * J‖ := by
  have h := compressed_difference A
    ((left_contraction (opNorm_le_one_of_projection Q₀ hp hP) J).trans hj) hj
  simpa only [conjTranspose_mul, hp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using h

theorem outside_bias (Q₀ A : Matrix β β ℂ) (J : Matrix β α ℂ)
    (hp : Q₀ᴴ = Q₀) (hP : Q₀ * Q₀ = Q₀) (hj : Jᴴ * J = 1) {d : ℝ} (ha : ‖A‖ ≤ 4 * d ^ 2) :
    ‖Jᴴ * (Q₀ * A * Q₀) * J - Jᴴ * A * J‖ ≤ 8 * d ^ 2 * ‖(1 - Q₀) * J‖ := by
  refine (outside_cutoff Q₀ A J hp hP (opNorm_le_one_of_isometry hj)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (norm_nonneg _)

/-- The middle projection term in (101). -/
theorem middle_cutoff (Q₀ A : Matrix β β ℂ) (J : Matrix β α ℂ) (P : Matrix α α ℂ)
    (K : Matrix α γ ℂ) (hp : Q₀ᴴ = Q₀) (hP : Q₀ * Q₀ = Q₀) (ha : Aᴴ = A) (hk : ‖K‖ ≤ 1) :
    ‖(J * K)ᴴ * (A * (1 - Q₀) * A) * (J * K)‖ ≤
      2 * (‖(1 - Q₀) * J‖ * ‖P‖) ^ 2 + 2 * ‖Kᴴ * programVariance A J P * K‖ := by
  let Q := 1 - Q₀
  let X := Q * (A * (J * K))
  have hq : Qᴴ = Q := by rw [show Q = 1 - Q₀ by rfl, conjTranspose_sub, conjTranspose_one, hp]
  have hQ : Q * Q = Q := by
    unfold Q
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
  have hx : Xᴴ * X = (J * K)ᴴ * (A * Q * A) * (J * K) := by
    have merge (Y : Matrix β γ ℂ) : Q * (Q * Y) = Q * Y := by rw [← Matrix.mul_assoc, hQ]
    simp only [X, conjTranspose_mul, hq, ha, Matrix.mul_assoc, merge]
  have hs : X = Q * J * P * K + Q * (programError A J P * K) := by
    simp only [X, programError, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h₁ := (right_contraction hk _).trans (l2_opNorm_mul (Q * J) P)
  have h₂ := left_contraction (opNorm_complement_le_one Q₀ hp hP) (programError A J P * K)
  have hb : ‖X‖ ≤ ‖Q * J‖ * ‖P‖ + ‖programError A J P * K‖ := by
    rw [hs]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hv : ‖Kᴴ * programVariance A J P * K‖ = ‖programError A J P * K‖ ^ 2 := by
    rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_mul]
    simp only [programVariance, Matrix.mul_assoc]
  change ‖(J * K)ᴴ * (A * Q * A) * (J * K)‖ ≤
    2 * (‖Q * J‖ * ‖P‖) ^ 2 + 2 * ‖Kᴴ * programVariance A J P * K‖
  rw [← hx, l2_opNorm_conjTranspose_mul_self, ← pow_two, hv]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  nlinarith only [sq_nonneg (‖Q * J‖ * ‖P‖ - ‖programError A J P * K‖)]

/-- The cost of both outside projections and the middle one. -/
theorem cutoff_square (Q₀ A : Matrix β β ℂ) (J : Matrix β α ℂ) (P : Matrix α α ℂ)
    (K : Matrix α γ ℂ) (hp : Q₀ᴴ = Q₀) (hP : Q₀ * Q₀ = Q₀) (ha : Aᴴ = A)
    (hj : ‖J‖ ≤ 1) (hk : ‖K‖ ≤ 1) :
    ‖(J * K)ᴴ * ((Q₀ * A * Q₀) * (Q₀ * A * Q₀)) * (J * K) -
      (J * K)ᴴ * (A * A) * (J * K)‖ ≤
      2 * ‖A‖ ^ 2 * ‖(1 - Q₀) * J‖ +
      (2 * (‖(1 - Q₀) * J‖ * ‖P‖) ^ 2 + 2 * ‖Kᴴ * programVariance A J P * K‖) := by
  have he : (Q₀ * A * Q₀) * (Q₀ * A * Q₀) = Q₀ * (A * Q₀ * A) * Q₀ := by
    have merge (X : Matrix β β ℂ) : Q₀ * (Q₀ * X) = Q₀ * X := by rw [← Matrix.mul_assoc, hP]
    simp only [Matrix.mul_assoc, merge]
  have hd : (J * K)ᴴ * (A * Q₀ * A) * (J * K) - (J * K)ᴴ * (A * A) * (J * K) =
      -((J * K)ᴴ * (A * (1 - Q₀) * A) * (J * K)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, neg_sub]
  have hs := outside_cutoff Q₀ (A * Q₀ * A) (J * K) hp hP ((right_contraction hk _).trans hj)
  have hx : ‖A * Q₀ * A‖ ≤ ‖A‖ ^ 2 := by
    rw [pow_two]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (right_contraction (opNorm_le_one_of_projection Q₀ hp hP) _) (norm_nonneg _))
  have hy : ‖(1 - Q₀) * (J * K)‖ ≤ ‖(1 - Q₀) * J‖ := by
    rw [← Matrix.mul_assoc]
    exact right_contraction hk _
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((J * K)ᴴ * (A * Q₀ * A) * (J * K)) _).trans ?_
  rw [hd, norm_neg]
  exact add_le_add (hs.trans (by gcongr)) (middle_cutoff Q₀ A J P K hp hP ha hk)

end

end QuantumSwitch.Accuracy.TwoSided
