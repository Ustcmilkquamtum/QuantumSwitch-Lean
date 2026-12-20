import Accuracy.TwoSidedCorrection.Preparation
import Accuracy.TwoSidedCorrection.LateError
import Accuracy.TwoSidedCorrection.PolynomialBound

/-!
# The numerator with both program registers still open

The exterior map in (109) is identified with the actual early preparation.
We prove the second-order bound before contracting the programs, which
is needed to obtain a fourth-order error in the first line of (110).
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq σ] [DecidableEq r]

def senderNumerator (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p : Matrix (ι × β) (ι × β) ℂ) (V : Matrix (ι × β) (ι × α) ℂ)
    (C : Matrix (ι × γ) (ι × α) ℂ) : Matrix (ι × β) (ι × α) ℂ :=
  (append (ι := ι) (α := β) χ)ᴴ * (1 + correction β r H) * rotation H r p * withPorts σ r V *
    rawPreparation χ H C

def secondCoefficient (b : ℝ) :=
  cubicCoefficient b + (37 * b ^ 2 + 4 * (5832 * b) ^ 2 + 5832 * b)

omit [Fintype β] [DecidableEq β] in
theorem exterior_eq (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (V : Matrix (ι × β) (ι × α) ℂ) (C : Matrix (ι × γ) (ι × α) ℂ) :
    exterior χ H (V * Cᴴ) C = withPorts σ r V * (inputAction r H C * append χ) := by
  rw [inputAction, withPorts_adjoint, Matrix.mul_assoc _ (withPorts σ r C), withPorts_append,
    exterior, ← withPorts_mul]
  simp only [Matrix.mul_assoc]

theorem senderNumerator_eq (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p : Matrix (ι × β) (ι × β) ℂ) (V : Matrix (ι × β) (ι × α) ℂ)
    (C : Matrix (ι × γ) (ι × α) ℂ) :
    let A := correction β r H
    let J := append (ι := ι) (α := β) χ
    senderNumerator χ H p V C =
      (Jᴴ + Jᴴ * A) * rotation H r p * (J * V + exterior χ H (V * Cᴴ) C) := by
  rw [senderNumerator, rawPreparation, Matrix.mul_add, Matrix.mul_one,
    Matrix.add_mul 1 (inputAction r H C),
    Matrix.one_mul, Matrix.mul_assoc _ (withPorts σ r V), Matrix.mul_add, withPorts_append,
    ← exterior_eq]

theorem MomentRate.second {h μ t b : ℝ} (hb : MomentRate h μ t b) :
    2 * h ≤ (b * t) ^ 2 := (Real.sqrt_le_iff.mp hb.single).2

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem sender_linear (p : Matrix (ι × β) (ι × β) ℂ)
    {V : Matrix (ι × β) (ι × α) ℂ} {C : Matrix (ι × γ) (ι × α) ℂ}
    (hv : ‖V‖ ≤ 1) (hc : ‖C‖ ≤ 6) :
    let A := correction β r H
    let J := append (ι := ι) (α := β) χ
    let G := generator A (withPorts σ r p)
    ‖Jᴴ * A * (J * V) + Jᴴ * G * (J * V) + Jᴴ * exterior χ H (V * Cᴴ) C‖ ≤ 37 * h := by
  intro A J G
  have h₁ : ‖Jᴴ * A * (J * V)‖ ≤ h := by
    rw [← Matrix.mul_assoc, m.average, Matrix.smul_mul, Matrix.one_mul,
      norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg m.h_nonneg]
    exact mul_le_of_le_one_right m.h_nonneg hv
  have h₂ : Jᴴ * G * (J * V) = 0 := by
    rw [← Matrix.mul_assoc, m.generator_mean, Matrix.zero_mul]
  have h₃ : ‖Jᴴ * exterior χ H (V * Cᴴ) C‖ ≤ ‖C‖ ^ 2 * h := by
    rw [exterior_eq, ← Matrix.mul_assoc, withPorts_append_adjoint, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (inputAction r H C)]
    exact (left_contraction hv _).trans (m.input_mean_norm C)
  rw [h₂, add_zero]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) m.h_nonneg
  linarith only [h₄]

theorem numerator_size [Nonempty ((ι × β × σ) × r)]
    {p : Matrix (ι × β) (ι × β) ℂ} (hp : ‖p‖ ≤ 2) (hP : pᴴ = p)
    {V : Matrix (ι × β) (ι × α) ℂ} {C : Matrix (ι × γ) (ι × α) ℂ}
    (hv : ‖V‖ ≤ 1) (hc : ‖C‖ ≤ 6) {t b : ℝ} (hb : MomentRate h μ t b) :
    ‖senderNumerator χ H p V C - V‖ ≤ secondCoefficient b * t ^ 2 := by
  have hd : ‖V * Cᴴ‖ ≤ 6 := by
    refine (left_contraction hv _).trans ?_
    rwa [l2_opNorm_conjTranspose]
  have hj := append_isometry (ι := ι) (α := β) χ m.normalized
  have hl : ‖(append (ι := ι) (α := β) χ)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact opNorm_le_one_of_isometry hj
  have h₁ := m.estimated_remainder hp hP hv hd hc hb
  have h₂ := polynomial_bound _ _ _ _ _ _ (m.estimated_edges hp hP hv hd hc hb)
    hl (m.sender_linear p hv hc)
  rw [← Matrix.mul_assoc (append χ)ᴴ (append χ) V, hj, Matrix.one_mul] at h₂
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_cancel] at h₃
  rw [senderNumerator_eq]
  refine h₃.trans ?_
  have ht := pow_le_pow_of_le_one hb.nonneg hb.small (show 2 ≤ 3 by decide)
  have h₄ : 0 ≤ cubicCoefficient b := by unfold cubicCoefficient; positivity
  unfold secondCoefficient
  nlinarith only [hb.second, m.h_nonneg, mul_le_mul_of_nonneg_left ht h₄]

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
