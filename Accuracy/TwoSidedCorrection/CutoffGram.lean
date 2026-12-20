import Accuracy.TwoSidedCorrection.Cutoff

/-!
# The mean of the preparation Gram operator in (103)

We keep the norms of the raw estimator and the cutoff leakage explicit.
The middle projection contributes two copies of the compressed variance,
and replacing the raw second moment by the ideal square contributes one.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def squarePrep (A : Matrix α α ℂ) (K : Matrix α γ ℂ) : Matrix γ γ ℂ :=
  Kᴴ * ((1 + A) * (1 + A)) * K

omit [DecidableEq γ] [Fintype γ] in
theorem squarePrep_expand (A : Matrix α α ℂ) (K : Matrix α γ ℂ) :
    squarePrep A K = Kᴴ * K + Kᴴ * A * K + Kᴴ * A * K + Kᴴ * (A * A) * K := by
  simp only [squarePrep, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, add_assoc]

omit [DecidableEq β] in
theorem centered_square (A : Matrix β β ℂ) (J : Matrix β α ℂ) (P : Matrix α α ℂ)
    (ha : Aᴴ = A) (hj : Jᴴ * J = 1) (hm : Jᴴ * A * J = P) :
    Jᴴ * (A * A) * J - P * P = programVariance A J P := by
  have h₁ : Jᴴ * A * (J * P) = P * P := by rw [← Matrix.mul_assoc, hm]
  have h₂ : Pᴴ * Jᴴ * (A * J) = Pᴴ * P := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hm]
  have h₃ : Pᴴ * Jᴴ * (J * P) = Pᴴ * P := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hj, Matrix.one_mul]
  rw [programVariance, programError, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    ha, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h₁, h₂, h₃, sub_self, sub_zero,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem cutoff_gram_difference (Q₀ A : Matrix β β ℂ) (J : Matrix β α ℂ) (P : Matrix α α ℂ)
    (K : Matrix α γ ℂ) (hp : Q₀ᴴ = Q₀) (hP : Q₀ * Q₀ = Q₀) (ha : Aᴴ = A)
    (hj : Jᴴ * J = 1) (hm : Jᴴ * A * J = P) (hk : ‖K‖ ≤ 1) :
    ‖squarePrep (Q₀ * A * Q₀) (J * K) - squarePrep P K‖ ≤
      (4 * ‖A‖ + 2 * ‖A‖ ^ 2) * ‖(1 - Q₀) * J‖ +
      2 * (‖(1 - Q₀) * J‖ * ‖P‖) ^ 2 + 3 * ‖Kᴴ * programVariance A J P * K‖ := by
  let B := Q₀ * A * Q₀
  let Y := J * K
  let U := Yᴴ * B * Y - Kᴴ * P * K
  let W := Yᴴ * (B * B) * Y - Yᴴ * (A * A) * Y
  let T := Kᴴ * programVariance A J P * K
  have h₀ : Yᴴ * Y = Kᴴ * K := by
    rw [show Y = J * K by rfl, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hj,
      Matrix.one_mul]
  have h₁ : U = Kᴴ * (Jᴴ * B * J - Jᴴ * A * J) * K := by
    rw [hm]
    simp only [U, Y, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h₂ : T = Yᴴ * (A * A) * Y - Kᴴ * (P * P) * K := by
    unfold T
    rw [← centered_square A J P ha hj hm]
    simp only [Y, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h₃ : squarePrep B Y - squarePrep P K = U + U + W + T := by
    rw [squarePrep_expand, squarePrep_expand, h₀, h₂]
    unfold U W
    abel
  have h₄ : ‖U‖ ≤ 2 * ‖A‖ * ‖(1 - Q₀) * J‖ := by
    have hk' : ‖Kᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    rw [h₁]
    exact (right_contraction hk _).trans ((left_contraction hk' _).trans
      (outside_cutoff _ _ _ hp hP (opNorm_le_one_of_isometry hj)))
  have h₅ := cutoff_square Q₀ A J P K hp hP ha (opNorm_le_one_of_isometry hj) hk
  rw [h₃]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₄ h₄)) h₅))
    (le_refl ‖T‖)).trans ?_)
  unfold T
  exact le_of_eq (by ring)

end

end QuantumSwitch.Accuracy.TwoSided
