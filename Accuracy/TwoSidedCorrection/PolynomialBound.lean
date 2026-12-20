import Accuracy.TwoSidedCorrection.Taylor

/-!
# Size of the truncated numerator before program averaging

First-order compression is supplied separately. Each quadratic term
uses either a first-order estimate at each end or one second-order
estimate against an unperturbed contraction.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]

theorem polynomial_bound (G D : Matrix α α ℂ)
    (L₀ L₁ : Matrix β α ℂ) (R₀ R₁ : Matrix α γ ℂ)
    {u w b : ℝ} (e : EdgeBounds G D L₀ L₁ R₀ R₁ u w)
    (hl : ‖L₀‖ ≤ 1)
    (hb : ‖L₁ * R₀ + L₀ * G * R₀ + L₀ * R₁‖ ≤ b) :
    ‖numerator₂ G D L₀ L₁ R₀ R₁ - L₀ * R₀‖ ≤ b + 4 * u ^ 2 + w := by
  have mul {X : Matrix β α ℂ} {Y : Matrix α γ ℂ} (hx : ‖X‖ ≤ u) (hy : ‖Y‖ ≤ u) :
      ‖X * Y‖ ≤ u ^ 2 := by
    rw [pow_two]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h₁ : ‖L₁ * G * R₀‖ ≤ u ^ 2 := by
    rw [Matrix.mul_assoc]
    exact mul e.left e.rightG
  have h₂ : ‖L₀ * D * R₀‖ ≤ w := by
    rw [Matrix.mul_assoc]
    exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans e.rightD)
  have h₃ : ‖(2⁻¹ : ℂ) • (L₀ * G * G * R₀)‖ ≤ u ^ 2 := by
    rw [norm_smul, norm_inv, Complex.norm_two, Matrix.mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (mul e.leftG e.rightG)
  have h₄ := mul e.left e.right
  have h₅ := mul e.leftG e.right
  rw [numerator₂, add_assoc (L₀ * R₀), add_sub_cancel_left]
  have h₆ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have h₇ := (norm_add_le _ _).trans (add_le_add h₆ h₃)
  have h₈ := (norm_add_le _ _).trans (add_le_add h₇ h₄)
  have h₉ := (norm_add_le _ _).trans (add_le_add h₈ h₅)
  exact ((norm_add_le _ _).trans (add_le_add hb h₉)).trans (le_of_eq (by ring))

end

end QuantumSwitch.Accuracy.TwoSided
