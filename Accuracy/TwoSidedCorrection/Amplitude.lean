import Accuracy.TwoSidedCorrection.EarlyCompression
import Accuracy.TwoSidedCorrection.Extension

/-!
# Combining the two program errors and the normalization in (108)

V is the live isometry, W adds the late program, and X adds the early one.
All comparisons concern the actual fixed-isometry amplitude after the
sender and both programs have been contracted. The quantitative inputs
are the estimates (103) and (106).
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ δ η κ ξ σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype η] [Fintype κ]
  [Fintype ξ] [Fintype σ] [Fintype r] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ] [DecidableEq η] [DecidableEq κ] [DecidableEq ξ]
  [DecidableEq σ] [DecidableEq r]

def amplitudeCoefficient (b : ℝ) :=
  fourthCoefficient b + 48 + cubicCoefficient b + 165 * b ^ 2

theorem amplitude_scalar {t b h μ : ℝ} (hb : MomentRate h μ t b) :
    fourthCoefficient b * t ^ 4 +
      (8 * t ^ 4 + (cubicCoefficient b * t ^ 3 + 162 * h * t)) +
      (80 * t ^ 4 + 6 * h * t) / 2 ≤ amplitudeCoefficient b * t ^ 3 := by
  have ht := hb.nonneg
  have hc := hb.bound
  have h₁ := pow_le_pow_of_le_one ht hb.small (show 3 ≤ 4 by decide)
  have h₂ : 0 ≤ fourthCoefficient b := by
    unfold fourthCoefficient secondCoefficient gramCoefficient cubicCoefficient
    positivity
  have h₃ : h ≤ (b * t) ^ 2 := by linarith only [hb.second, sq_nonneg (b * t)]
  unfold amplitudeCoefficient
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₁ h₂, mul_le_mul_of_nonneg_right h₃ ht]

theorem compressed_rotation {E : Matrix γ α ℂ} {F : Matrix δ β ℂ} (he : Eᴴ * E = 1)
    (hf : Fᴴ * F = 1) {W : Matrix δ γ ℂ} {V : Matrix β α ℂ} (hw : W * E = F * V)
    (hv : ‖V‖ ≤ 1) {N : Matrix δ γ ℂ} {R : Matrix δ δ ℂ} {D : Matrix β β ℂ}
    {s t : ℝ} (hn : ‖N - R * W‖ ≤ s) (hr : ‖Fᴴ * R * F - D‖ ≤ t) :
    ‖Fᴴ * N * E - D * V‖ ≤ s + t := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Fᴴ * (R * W) * E) _).trans
    (add_le_add ((compress_diff he hf _ _).trans hn) ?_)
  have heq : Fᴴ * (R * W) * E = Fᴴ * R * F * V := by simp only [Matrix.mul_assoc, hw]
  rw [heq, ← Matrix.sub_mul]
  exact (right_contraction hv (Fᴴ * R * F - D)).trans hr

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)
    {V : Matrix (ι × β) (ι × α) ℂ} {W : Matrix (ι × δ) (ι × γ) ℂ}
    {X : Matrix (ι × κ) (ι × η) ℂ}
    {e : Matrix γ α ℂ} {f : Matrix δ β ℂ} {g : Matrix η γ ℂ} {k : Matrix κ δ ℂ}
    {p : Matrix (ι × δ) (ι × δ) ℂ} {p' : Matrix (ι × κ) (ι × κ) ℂ}
    {C : Matrix (ι × ξ) (ι × η) ℂ} {t b : ℝ}

include m

theorem contracted_numerator [Nonempty ((ι × δ × σ) × r)]
    (hv : Vᴴ * V = 1) (late : Extension V W e f) (early : Extension W X g k)
    (hb : MomentRate h μ t b)
    (hp : ‖p‖ ≤ 2) (hP : pᴴ = p)
    (hi : (spectator ι k)ᴴ * p' = p * (spectator ι k)ᴴ)
    (hr : ‖p * spectator ι f - spectator ι f * (V * Vᴴ)‖ ^ 2 ≤ t)
    (hbias : ‖(spectator ι f)ᴴ * (p * spectator ι f - spectator ι f * (V * Vᴴ))‖ ≤ t)
    (ha : let G := withPorts σ r (spectator ι g)
          ‖Gᴴ * inputAction r H C * G - inputAction r H W‖ ≤ 8 * t ^ 4) :
    ‖(spectator ι (k * f))ᴴ * senderNumerator χ H p' X C * spectator ι (g * e) -
      (V + (2⁻¹ : ℂ) • (V * (prepGram χ H V - 1)))‖ ≤
      8 * t ^ 4 + (cubicCoefficient b * t ^ 3 + 162 * h * t) := by
  let E := spectator ι e
  let F := spectator ι f
  let N := (spectator ι k)ᴴ * senderNumerator χ H p' X C * spectator ι g
  let R := rotated χ H p (W * Wᴴ)
  have hm : ‖N - R * W‖ ≤ 8 * t ^ 4 :=
    (m.early_mean_error early.input k hi early.left hP (opNorm_le_one_of_isometry late.iso) C).trans ha
  have hl := m.late_error late.output hp hP
    (opNorm_le_one_of_projection _ (range_hermitian W) (range_square late.iso))
    (range_hermitian W) (opNorm_le_one_of_projection _ (range_hermitian V) (range_square hv))
    (range_hermitian V) late.projection hb hr hbias
  have heq : (spectator ι (k * f))ᴴ * senderNumerator χ H p' X C * spectator ι (g * e) =
      Fᴴ * N * E := by
    simp only [N, E, F, ← spectator_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [heq, ← m.rotationPolynomial_ideal hv]
  exact compressed_rotation (spectator_isometry late.input) (spectator_isometry late.output)
    late.forward (opNorm_le_one_of_isometry hv) hm hl

theorem amplitude_bound [Nonempty ((ι × δ × σ) × r)] [Nonempty ((ι × κ × σ) × r)]
    (hv : Vᴴ * V = 1) (late : Extension V W e f) (early : Extension W X g k)
    (hb : MomentRate h μ t b) (hs : gramCoefficient b * t ^ 2 ≤ 1 / 2)
    (hp : ‖p‖ ≤ 2) (hP : pᴴ = p) (hp' : ‖p'‖ ≤ 2) (hP' : p'ᴴ = p') (hc : ‖C‖ ≤ 6)
    (hi : (spectator ι k)ᴴ * p' = p * (spectator ι k)ᴴ)
    (hr : ‖p * spectator ι f - spectator ι f * (V * Vᴴ)‖ ^ 2 ≤ t)
    (hbias : ‖(spectator ι f)ᴴ * (p * spectator ι f - spectator ι f * (V * Vᴴ))‖ ≤ t)
    (ha : let G := withPorts σ r (spectator ι g)
          ‖Gᴴ * inputAction r H C * G - inputAction r H W‖ ≤ 8 * t ^ 4)
    (hR : let G := spectator ι g
          ‖Gᴴ * prepGram χ H C * G - prepGram χ H W‖ ≤ 80 * t ^ 4 + 6 * h * t) :
    ‖(spectator ι (k * f))ᴴ * senderAmplitude χ H p' X C * spectator ι (g * e) - V‖ ≤
      amplitudeCoefficient b * t ^ 3 := by
  have combined := late.compose early
  have hu := m.normalized_numerator hp' hP' (opNorm_le_one_of_isometry early.iso) hc hb hs
  have hn := m.contracted_numerator hv late early hb hp hP hi hr hbias ha
  have h₀ : ‖(spectator ι (g * e))ᴴ * prepGram χ H C * spectator ι (g * e) -
      prepGram χ H V‖ ≤ 80 * t ^ 4 + 6 * h * t := by
    have he := spectator_isometry (ι := ι) late.input
    have heq : (spectator ι (g * e))ᴴ * prepGram χ H C * spectator ι (g * e) =
        (spectator ι e)ᴴ *
          ((spectator ι g)ᴴ * prepGram χ H C * spectator ι g) * spectator ι e := by
      simp only [← spectator_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [heq, ← late.gram χ H]
    exact (compress_diff he he _ _).trans hR
  exact (compressed_normalization (spectator_isometry combined.input)
    (spectator_isometry combined.output) (opNorm_le_one_of_isometry hv)
    combined.left _ _ _ _ hu hn h₀).trans (amplitude_scalar hb)

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
