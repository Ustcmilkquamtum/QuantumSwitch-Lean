import Accuracy.TwoSidedCorrection.NormalizerNaturality
import Accuracy.TwoSidedCorrection.PreparedNumerator

/-!
# Preparation intertwines changes of spectator registers

Both directions of the Bell contraction must intertwine. This also
transports the normalization on the entire program input.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {ι α β γ δ σ r : Type}
    [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype σ] [Fintype r]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    [DecidableEq σ] [DecidableEq r]
    {C : Matrix (ι × β) (ι × α) ℂ} {D : Matrix (ι × δ) (ι × γ) ℂ}
    {e : Matrix γ α ℂ} {f : Matrix δ β ℂ}

omit [DecidableEq α] [DecidableEq γ] in
theorem inputAction_natural (H : Blocks ι σ)
    (hc : D * spectator ι e = spectator ι f * C)
    (ha : Dᴴ * spectator ι f = spectator ι e * Cᴴ) :
    inputAction r H D * withPorts σ r (spectator ι e) =
      withPorts σ r (spectator ι e) * inputAction r H C := by
  rw [inputAction, inputAction, withPorts_adjoint, withPorts_adjoint, Matrix.mul_assoc,
    withPorts_mul, hc, ← withPorts_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (withPorts σ r Dᴴ), correction_spectator, ← Matrix.mul_assoc,
    withPorts_mul, ha, ← withPorts_mul]
  simp only [Matrix.mul_assoc]

namespace ResourceMoments

theorem preparation_natural {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ t b : ℝ}
    (m : ResourceMoments χ H h μ) (hb : MomentRate h μ t b) (hs : gramCoefficient b * t ^ 2 ≤ 1 / 2)
    (hC : ‖C‖ ≤ 6) (hD : ‖D‖ ≤ 6)
    (hc : D * spectator ι e = spectator ι f * C)
    (ha : Dᴴ * spectator ι f = spectator ι e * Cᴴ) :
    preparation χ H D * spectator ι e = withPorts σ r (spectator ι e) * preparation χ H C := by
  have h := inputAction_natural (r := r) H hc ha
  have hw : rawPreparation χ H D * spectator ι e =
      withPorts σ r (spectator ι e) * rawPreparation χ H C := by
    rw [rawPreparation, rawPreparation, Matrix.mul_assoc, ← withPorts_append,
      ← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, h, ← Matrix.mul_assoc,
      Matrix.mul_add, Matrix.mul_one]
  have hw' : (rawPreparation χ H D)ᴴ * withPorts σ r (spectator ι e) =
      spectator ι e * (rawPreparation χ H C)ᴴ := by
    simp only [rawPreparation, conjTranspose_mul, conjTranspose_add, conjTranspose_one,
      m.input_adjoint]
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, h, ← Matrix.mul_assoc (spectator ι e),
      ← withPorts_append_adjoint, Matrix.mul_assoc,
      Matrix.mul_add (withPorts σ r (spectator ι e)), Matrix.mul_one]
  have hg : prepGram χ H D * spectator ι e = spectator ι e * prepGram χ H C := by
    rw [prepGram, prepGram, Matrix.mul_assoc, hw, ← Matrix.mul_assoc, hw', Matrix.mul_assoc]
  have hnorm := normalizer_natural (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _)
    (lt_of_le_of_lt ((m.gram_bound hD hb).trans hs) (by norm_num))
    (lt_of_le_of_lt ((m.gram_bound hC hb).trans hs) (by norm_num)) (spectator ι e) hg
  change normalizer ((rawPreparation χ H D)ᴴ * rawPreparation χ H D) * spectator ι e =
    spectator ι e * normalizer ((rawPreparation χ H C)ᴴ * rawPreparation χ H C) at hnorm
  simp only [preparation, Matrix.mul_assoc, hnorm]
  rw [← Matrix.mul_assoc, hw, Matrix.mul_assoc]

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
