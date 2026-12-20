import Accuracy.TwoSidedCorrection.OperatorNorm
import Mathlib.Tactic.Abel

/-!
# Cancellation of the normalization error under compression

The embedded numerator carries a half Gram correction. Its ideal part
cancels exactly, leaving one half of the compressed Gram error. This
argument does not assume that a program is left unchanged by the actual
normalized preparation.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

theorem compress_diff {E : Matrix γ α ℂ} {F : Matrix δ β ℂ} (he : Eᴴ * E = 1)
    (hf : Fᴴ * F = 1) (A B : Matrix δ γ ℂ) :
    ‖Fᴴ * A * E - Fᴴ * B * E‖ ≤ ‖A - B‖ := by
  have hf' : ‖Fᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact opNorm_le_one_of_isometry hf
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (right_contraction (opNorm_le_one_of_isometry he) _).trans (left_contraction hf' _)

theorem compressed_normalization {E : Matrix γ α ℂ} {F : Matrix δ β ℂ} (he : Eᴴ * E = 1)
    (hf : Fᴴ * F = 1) {V : Matrix δ γ ℂ} {v : Matrix β α ℂ} (hv : ‖v‖ ≤ 1)
    (hi : Fᴴ * V = v * Eᴴ) (A N : Matrix δ γ ℂ) (R : Matrix γ γ ℂ) (r : Matrix α α ℂ)
    {ε η θ : ℝ} (ha : ‖A - (N + (2⁻¹ : ℂ) • (V * (1 - R)))‖ ≤ ε)
    (hn : ‖Fᴴ * N * E - (v + (2⁻¹ : ℂ) • (v * (r - 1)))‖ ≤ η)
    (hr : ‖Eᴴ * R * E - r‖ ≤ θ) :
    ‖Fᴴ * A * E - v‖ ≤ ε + η + θ / 2 := by
  let T := N + (2⁻¹ : ℂ) • (V * (1 - R))
  have ht : Fᴴ * T * E - v =
      Fᴴ * N * E - (v + (2⁻¹ : ℂ) • (v * (r - 1))) -
        (2⁻¹ : ℂ) • (v * (Eᴴ * R * E - r)) := by
    unfold T
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc Fᴴ V, hi, Matrix.mul_assoc v, Matrix.mul_assoc v,
      Matrix.mul_sub Eᴴ, Matrix.mul_one, Matrix.sub_mul, he]
    simp only [Matrix.mul_sub, Matrix.mul_one, smul_sub]
    abel
  have hs : ‖(2⁻¹ : ℂ) • (v * (Eᴴ * R * E - r))‖ ≤ θ / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_two, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((left_contraction hv _).trans hr) (by norm_num)
  rw [add_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Fᴴ * T * E) _).trans
    (add_le_add ((compress_diff he hf A T).trans ha) ?_)
  rw [ht]
  exact (norm_sub_le _ _).trans (add_le_add hn hs)

end

end QuantumSwitch.Accuracy.TwoSided
