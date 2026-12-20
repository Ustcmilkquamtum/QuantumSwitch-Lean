import Accuracy.TwoSidedCorrection.PreparedNumerator

/-!
# Identifying the ideal polynomial with the preparation Gram matrix

The projected vector used for the cancellation in (95) is exactly the
unnormalized ideal preparation followed by the isometry V. We also verify
naturality of this Gram matrix when a spectator program is appended.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ δ σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq δ] [DecidableEq σ] [DecidableEq r]

omit [Fintype α] [DecidableEq β] in
theorem withPorts_iso {V : Matrix (ι × β) (ι × α) ℂ} (hv : Vᴴ * V = 1) :
    (withPorts σ r V)ᴴ * withPorts σ r V = 1 := by
  rw [withPorts_adjoint, withPorts_mul, hv, withPorts_one]

omit [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem range_hermitian (V : Matrix (ι × β) (ι × α) ℂ) : (V * Vᴴ)ᴴ = V * Vᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

omit [DecidableEq β] in
theorem range_square {V : Matrix (ι × β) (ι × α) ℂ} (hv : Vᴴ * V = 1) :
    V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv, Matrix.one_mul]

theorem lifted_projected (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    {V : Matrix (ι × β) (ι × α) ℂ} (hv : Vᴴ * V = 1) :
    withPorts σ r V * rawPreparation χ H V =
      withPorts σ r (V * Vᴴ) * (1 + correction β r H) * (append χ * V) := by
  rw [rawPreparation, inputAction, ← Matrix.mul_assoc, input_correction _ _ (withPorts_iso hv),
    withPorts_adjoint, withPorts_mul, Matrix.mul_assoc _ (withPorts σ r V), withPorts_append]

theorem raw_natural (χ : Matrix σ r ℂ) (H : Blocks ι σ) (e : Matrix γ α ℂ) (f : Matrix δ β ℂ)
    {V : Matrix (ι × β) (ι × α) ℂ} {W : Matrix (ι × δ) (ι × γ) ℂ}
    (hi : W * spectator ι e = spectator ι f * V)
    (hi' : Wᴴ * spectator ι f = spectator ι e * Vᴴ) :
    rawPreparation χ H W * spectator ι e =
      withPorts σ r (spectator ι e) * rawPreparation χ H V := by
  let E := withPorts σ r (spectator ι e)
  let F := withPorts σ r (spectator ι f)
  have h₁ : withPorts σ r W * E = F * withPorts σ r V := by
    simp only [E, F, withPorts_mul, hi]
  have h₂ : (withPorts σ r W)ᴴ * F = E * (withPorts σ r V)ᴴ := by
    simp only [E, F, withPorts_adjoint, withPorts_mul, hi']
  have h₃ : inputAction r H W * E = E * inputAction r H V := by
    rw [inputAction, Matrix.mul_assoc, h₁, Matrix.mul_assoc, ← Matrix.mul_assoc (correction δ r H),
      correction_spectator, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, inputAction]
    simp only [Matrix.mul_assoc, E]
  rw [rawPreparation, rawPreparation, Matrix.mul_assoc, ← withPorts_append,
    ← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, h₃, ← Matrix.mul_assoc E,
    Matrix.mul_add, Matrix.mul_one]

theorem gram_natural (χ : Matrix σ r ℂ) (H : Blocks ι σ) {e : Matrix γ α ℂ} (he : eᴴ * e = 1)
    (f : Matrix δ β ℂ) {V : Matrix (ι × β) (ι × α) ℂ} {W : Matrix (ι × δ) (ι × γ) ℂ}
    (hi : W * spectator ι e = spectator ι f * V)
    (hi' : Wᴴ * spectator ι f = spectator ι e * Vᴴ) :
    (spectator ι e)ᴴ * prepGram χ H W * spectator ι e = prepGram χ H V := by
  rw [prepGram, prepGram, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc,
    raw_natural χ H e f hi hi', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (withPorts σ r (spectator ι e))ᴴ, withPorts_iso (spectator_isometry he), Matrix.one_mul]

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem ideal_prepGram {V : Matrix (ι × β) (ι × α) ℂ} (hv : Vᴴ * V = 1) :
    prepGram χ H V =
      idealGram (correction β r H) (withPorts σ r (V * Vᴴ)) (append χ * V) := by
  have hp : (withPorts σ r (V * Vᴴ))ᴴ = withPorts σ r (V * Vᴴ) := by
    rw [withPorts_adjoint, range_hermitian]
  have hP : withPorts σ r (V * Vᴴ) * withPorts σ r (V * Vᴴ) = withPorts σ r (V * Vᴴ) := by
    rw [withPorts_mul, range_square hv]
  rw [idealGram_eq _ _ _ m.hermitian hp hP, ← lifted_projected χ H hv,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (withPorts σ r V)ᴴ,
    withPorts_iso hv, Matrix.one_mul]
  rfl

theorem rotationPolynomial_ideal {V : Matrix (ι × β) (ι × α) ℂ} (hv : Vᴴ * V = 1) :
    rotationPolynomial χ H (V * Vᴴ) (V * Vᴴ) * V =
      V + (2⁻¹ : ℂ) • (V * (prepGram χ H V - 1)) := by
  have hp : (withPorts σ r (V * Vᴴ))ᴴ = withPorts σ r (V * Vᴴ) := by
    rw [withPorts_adjoint, range_hermitian]
  have hP : withPorts σ r (V * Vᴴ) * withPorts σ r (V * Vᴴ) = withPorts σ r (V * Vᴴ) := by
    rw [withPorts_mul, range_square hv]
  rw [rotationPolynomial_mul, m.ideal_prepGram hv]
  exact ideal_polynomial _ _ _ V hP hp (append_isometry χ m.normalized) hv
    (withPorts_append _ _) m.normalized_square

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
