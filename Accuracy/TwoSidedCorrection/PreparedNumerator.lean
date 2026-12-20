import Accuracy.TwoSidedCorrection.EstimatedNumerator

/-!
# Normalizing before either program is discarded

The inverse square root is calculated on the complete program input.
The bound in (110) before program averaging is fourth order.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq σ] [DecidableEq r]

def prepGram (χ : Matrix σ r ℂ) (H : Blocks ι σ) (C : Matrix (ι × γ) (ι × α) ℂ) :=
  (rawPreparation χ H C)ᴴ * rawPreparation χ H C

def senderAmplitude (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p : Matrix (ι × β) (ι × β) ℂ) (V : Matrix (ι × β) (ι × α) ℂ)
    (C : Matrix (ι × γ) (ι × α) ℂ) : Matrix (ι × β) (ι × α) ℂ :=
  (append (ι := ι) (α := β) χ)ᴴ * (1 + correction β r H) * rotation H r p * withPorts σ r V *
    preparation χ H C

def gramCoefficient (b : ℝ) := 1332 * b ^ 2

def fourthCoefficient (b : ℝ) :=
  secondCoefficient b * (2 * gramCoefficient b) + 3 * gramCoefficient b ^ 2

theorem senderAmplitude_eq (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p : Matrix (ι × β) (ι × β) ℂ) (V : Matrix (ι × β) (ι × α) ℂ)
    (C : Matrix (ι × γ) (ι × α) ℂ) :
    senderAmplitude χ H p V C = senderNumerator χ H p V C * normalizer (prepGram χ H C) := by
  simp only [senderAmplitude, senderNumerator, preparation, prepGram, Matrix.mul_assoc]

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem gram_bound {C : Matrix (ι × γ) (ι × α) ℂ} (hc : ‖C‖ ≤ 6)
    {t b : ℝ} (hb : MomentRate h μ t b) :
    ‖1 - prepGram χ H C‖ ≤ gramCoefficient b * t ^ 2 := by
  refine (m.raw_gram_bound C).trans ?_
  calc
    _ ≤ (b * t) ^ 2 * (6 ^ 2 + 6 ^ 4) := by
      have hh := m.h_nonneg
      gcongr
      exact hb.second
    _ = _ := by unfold gramCoefficient; ring

theorem prepared_isometry {C : Matrix (ι × γ) (ι × α) ℂ} (hc : ‖C‖ ≤ 6)
    {t b : ℝ} (hb : MomentRate h μ t b) (hs : gramCoefficient b * t ^ 2 ≤ 1 / 2) :
    (preparation χ H C)ᴴ * preparation χ H C = 1 :=
  preparation_isometry _ (lt_of_le_of_lt ((m.gram_bound hc hb).trans hs) (by norm_num))

theorem normalized_numerator [Nonempty ((ι × β × σ) × r)]
    {p : Matrix (ι × β) (ι × β) ℂ} (hp : ‖p‖ ≤ 2) (hP : pᴴ = p)
    {V : Matrix (ι × β) (ι × α) ℂ} {C : Matrix (ι × γ) (ι × α) ℂ}
    (hv : ‖V‖ ≤ 1) (hc : ‖C‖ ≤ 6) {t b : ℝ} (hb : MomentRate h μ t b)
    (hs : gramCoefficient b * t ^ 2 ≤ 1 / 2) :
    ‖senderAmplitude χ H p V C -
      (senderNumerator χ H p V C + (2⁻¹ : ℂ) • (V * (1 - prepGram χ H C)))‖ ≤
      fourthCoefficient b * t ^ 4 := by
  have hr := m.gram_bound hc hb
  rw [senderAmplitude_eq]
  refine (normalize_amplitude (R := prepGram χ H C)
    (posSemidef_conjTranspose_mul_self _) (hr.trans hs) _ _ hv).trans ?_
  have hn := m.numerator_size hp hP hv hc hb
  calc
    _ ≤ (secondCoefficient b * t ^ 2) * (2 * (gramCoefficient b * t ^ 2)) +
       3 * (gramCoefficient b * t ^ 2) ^ 2 := by
      have h₀ := (norm_nonneg _).trans hn
      gcongr
    _ = _ := by unfold fourthCoefficient; ring

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
