import Accuracy.TwoSidedCorrection.ResourceMoments
import Accuracy.TwoSidedCorrection.CutoffGram

/-!
# Deterministic preparation for every early program input

The map C in (102) is the coherent average followed on its input by
the Young cutoff. This argument needs only its operator norm and the
first two moment identities. No estimate on a typical input is used
to prove invertibility.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β σ r : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r]

def inputAction (r : Type*) [Fintype r] [DecidableEq r] (H : Blocks ι σ)
    (C : Matrix (ι × β) (ι × α) ℂ) :=
  (withPorts σ r C)ᴴ * correction β r H * withPorts σ r C

def rawPreparation (χ : Matrix σ r ℂ) (H : Blocks ι σ) (C : Matrix (ι × β) (ι × α) ℂ) :=
  (1 + inputAction r H C) * append χ

def preparation (χ : Matrix σ r ℂ) (H : Blocks ι σ) (C : Matrix (ι × β) (ι × α) ℂ) :=
  let W := rawPreparation χ H C
  W * normalizer (Wᴴ * W)

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)
  (C : Matrix (ι × β) (ι × α) ℂ)

include m

omit [Fintype α] [DecidableEq α] in
theorem input_adjoint : (inputAction r H C)ᴴ = inputAction r H C := by
  simp only [inputAction, conjTranspose_mul, conjTranspose_conjTranspose, m.hermitian,
    Matrix.mul_assoc]

theorem input_mean :
    (append χ)ᴴ * inputAction r H C * append χ = (-h : ℂ) • (Cᴴ * C) := by
  rw [inputAction, withPorts_adjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    withPorts_append_adjoint, Matrix.mul_assoc _ (withPorts σ r C), withPorts_append,
    Matrix.mul_assoc Cᴴ, ← Matrix.mul_assoc _ _ C, Matrix.mul_assoc Cᴴ,
    m.average, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

theorem input_single :
    ‖inputAction r H C * append χ‖ ≤ ‖C‖ ^ 2 * Real.sqrt (2 * h) := by
  rw [inputAction, Matrix.mul_assoc _ (withPorts σ r C), withPorts_append,
    Matrix.mul_assoc, ← Matrix.mul_assoc (correction β r H)]
  have hb := withPorts_norm (σ := σ) (r := r) C
  have ha : ‖(withPorts σ r C)ᴴ‖ ≤ ‖C‖ := by rwa [l2_opNorm_conjTranspose]
  exact (opNorm_product ha (opNorm_product m.single_norm (le_refl ‖C‖))).trans
    (le_of_eq (by ring))

theorem input_mean_norm :
    ‖(append χ)ᴴ * inputAction r H C * append χ‖ ≤ ‖C‖ ^ 2 * h := by
  rw [m.input_mean C, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    m.h_nonneg, l2_opNorm_conjTranspose_mul_self]
  exact le_of_eq (by ring)

theorem input_second_norm :
    ‖(append χ)ᴴ * (inputAction r H C * inputAction r H C) * append χ‖ ≤ ‖C‖ ^ 4 * (2 * h) := by
  have h₀ : (append χ)ᴴ * (inputAction r H C * inputAction r H C) * append χ =
      (inputAction r H C * append χ)ᴴ * (inputAction r H C * append χ) := by
    simp only [conjTranspose_mul, m.input_adjoint, Matrix.mul_assoc]
  rw [h₀, l2_opNorm_conjTranspose_mul_self, ← pow_two]
  refine (pow_le_pow_left₀ (norm_nonneg _) (m.input_single C) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by linarith [m.h_nonneg])]
  exact le_of_eq (by ring)

theorem raw_gram :
    (rawPreparation χ H C)ᴴ * rawPreparation χ H C = squarePrep (inputAction r H C) (append χ) := by
  simp only [rawPreparation, squarePrep, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
    m.input_adjoint, Matrix.mul_assoc]

/-- The whole-space estimate of (103). -/
theorem raw_gram_bound :
    ‖1 - (rawPreparation χ H C)ᴴ * rawPreparation χ H C‖ ≤
      2 * h * (‖C‖ ^ 2 + ‖C‖ ^ 4) := by
  rw [norm_sub_rev, m.raw_gram C, squarePrep_expand, append_isometry _ m.normalized,
    add_assoc 1, add_assoc 1, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  have hn := m.input_mean_norm C
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hn hn)) (m.input_second_norm C)).trans
    (le_of_eq (by ring))

theorem preparation_iso (hs : 2 * h * (‖C‖ ^ 2 + ‖C‖ ^ 4) < 1) :
    (preparation χ H C)ᴴ * preparation χ H C = 1 :=
  preparation_isometry _ (lt_of_le_of_lt (m.raw_gram_bound C) hs)

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
