import Accuracy.TwoSidedCorrection.EstimatedNumerator
import Accuracy.TwoSidedCorrection.RotationNaturality

/-!
# Contracting the early program in the numerator

The late registers remain open. Every map to the left of the corrected
preparation acts trivially on the early program. Only the bias of the
compressed early correction contributes to the error.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ δ η σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype η]
  [Fintype σ] [Fintype r] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ] [DecidableEq η] [DecidableEq σ] [DecidableEq r]

def readout (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p : Matrix (ι × β) (ι × β) ℂ) (V : Matrix (ι × β) (ι × α) ℂ) :
    Matrix (ι × β) ((ι × α × σ) × r) ℂ :=
  (append (ι := ι) (α := β) χ)ᴴ * (1 + correction β r H) * rotation H r p * withPorts σ r V

omit [Fintype γ] [DecidableEq α] [DecidableEq γ] in
theorem readout_natural (χ : Matrix σ r ℂ) (H : Blocks ι σ) (g : Matrix γ α ℂ) (k : Matrix δ β ℂ)
    {p : Matrix (ι × β) (ι × β) ℂ} {p' : Matrix (ι × δ) (ι × δ) ℂ}
    {V : Matrix (ι × β) (ι × α) ℂ} {V' : Matrix (ι × δ) (ι × γ) ℂ}
    (hp : (spectator ι k)ᴴ * p' = p * (spectator ι k)ᴴ)
    (hv : (spectator ι k)ᴴ * V' = V * (spectator ι g)ᴴ) :
    (spectator ι k)ᴴ * readout χ H p' V' =
      readout χ H p V * (withPorts σ r (spectator ι g))ᴴ := by
  rw [spectator_adjoint] at hp hv ⊢
  have h₁ : withPorts σ r (spectator ι kᴴ) * (1 + correction δ r H) =
      (1 + correction β r H) * withPorts σ r (spectator ι kᴴ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, correction_spectator]
  have h₂ : withPorts σ r (spectator ι kᴴ) * withPorts σ r V' =
      withPorts σ r V * (withPorts σ r (spectator ι g))ᴴ := by
    rw [withPorts_mul, hv, withPorts_adjoint, withPorts_mul]
  rw [readout, readout, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← withPorts_append_adjoint, Matrix.mul_assoc _ (withPorts σ r (spectator ι kᴴ))
      (1 + correction δ r H), h₁, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (withPorts σ r (spectator ι kᴴ)), rotation_natural H kᴴ hp,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (withPorts σ r (spectator ι kᴴ)), h₂,
    ← Matrix.mul_assoc]

theorem readout_ideal (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (p : Matrix (ι × β) (ι × β) ℂ) (V : Matrix (ι × β) (ι × α) ℂ) :
    readout χ H p V * rawPreparation χ H V = rotated χ H p (V * Vᴴ) * V := by
  change senderNumerator χ H p V V = _
  rw [senderNumerator_eq, rotated, exterior]
  simp only [Matrix.mul_assoc, Matrix.add_mul]

theorem early_mean (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    {g : Matrix γ α ℂ} (hg : gᴴ * g = 1) (k : Matrix δ β ℂ)
    {p : Matrix (ι × β) (ι × β) ℂ} {p' : Matrix (ι × δ) (ι × δ) ℂ}
    {V : Matrix (ι × β) (ι × α) ℂ} {V' : Matrix (ι × δ) (ι × γ) ℂ}
    (hp : (spectator ι k)ᴴ * p' = p * (spectator ι k)ᴴ)
    (hv : (spectator ι k)ᴴ * V' = V * (spectator ι g)ᴴ)
    (C : Matrix (ι × η) (ι × γ) ℂ) :
    let G := withPorts σ r (spectator ι g)
    (spectator ι k)ᴴ * senderNumerator χ H p' V' C * spectator ι g =
      readout χ H p V * ((1 + Gᴴ * inputAction r H C * G) * append χ) := by
  intro G
  have he : Gᴴ * G = 1 := by
    rw [show G = withPorts σ r (spectator ι g) by rfl, withPorts_adjoint, withPorts_mul,
      spectator_isometry hg, withPorts_one]
  change (spectator ι k)ᴴ * (readout χ H p' V' * rawPreparation χ H C) * spectator ι g = _
  rw [← Matrix.mul_assoc, readout_natural _ _ _ _ hp hv, rawPreparation,
    Matrix.mul_assoc _ _ (spectator ι g), Matrix.mul_assoc _ _ (spectator ι g),
    ← withPorts_append]
  change readout χ H p V * Gᴴ * ((1 + inputAction r H C) * (G * append χ)) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ G, ← Matrix.mul_assoc Gᴴ,
    ← Matrix.mul_assoc Gᴴ _ G,
    Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, he]

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem readout_norm {p : Matrix (ι × β) (ι × β) ℂ} {V : Matrix (ι × β) (ι × α) ℂ}
    (hp : pᴴ = p) (hv : ‖V‖ ≤ 1) : ‖readout χ H p V‖ ≤ 1 := by
  have ha : ‖(append χ)ᴴ * (1 + correction β r H)‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_add, conjTranspose_one, m.hermitian]
    apply opNorm_le_one_of_isometry
    rw [conjTranspose_mul, conjTranspose_add, conjTranspose_one, m.hermitian,
      Matrix.mul_assoc, ← Matrix.mul_assoc (1 + correction β r H), ← Matrix.mul_assoc,
      m.normalized_square]
  exact (right_contraction ((withPorts_norm V).trans hv) _).trans
    ((right_contraction (rotation_norm m hp) _).trans ha)

theorem early_mean_error {g : Matrix γ α ℂ} (hg : gᴴ * g = 1) (k : Matrix δ β ℂ)
    {p : Matrix (ι × β) (ι × β) ℂ} {p' : Matrix (ι × δ) (ι × δ) ℂ}
    {V : Matrix (ι × β) (ι × α) ℂ} {V' : Matrix (ι × δ) (ι × γ) ℂ}
    (hp : (spectator ι k)ᴴ * p' = p * (spectator ι k)ᴴ)
    (hv : (spectator ι k)ᴴ * V' = V * (spectator ι g)ᴴ) (hp₀ : pᴴ = p) (hv₀ : ‖V‖ ≤ 1)
    (C : Matrix (ι × η) (ι × γ) ℂ) :
    let G := withPorts σ r (spectator ι g)
    ‖(spectator ι k)ᴴ * senderNumerator χ H p' V' C * spectator ι g -
      rotated χ H p (V * Vᴴ) * V‖ ≤ ‖Gᴴ * inputAction r H C * G - inputAction r H V‖ := by
  rw [early_mean χ H hg k hp hv, ← readout_ideal, rawPreparation, ← Matrix.mul_sub,
    ← Matrix.sub_mul, add_sub_add_left_eq_sub]
  exact (left_contraction (m.readout_norm hp₀ hv₀) _).trans
    (right_contraction (opNorm_le_one_of_isometry (append_isometry _ m.normalized)) _)

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
