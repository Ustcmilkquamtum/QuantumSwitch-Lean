import Accuracy.TwoSidedCorrection.EarlyGram

/-!
# Equations (98) and (103) on the resource and all auxiliary registers

The bound comes from the true second moment of the sender correction,
with the prescribed first-row cutoff and n = d²L. The dimension of the
environment of the early calls is unrestricted.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary.ResourceMoments

open Matrix Tracial Program
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ} {ι β γ σ r : Type} [Fintype ι] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq β] [DecidableEq γ] [DecidableEq σ] [DecidableEq r]
  {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem portKet_norm : ‖portKet ι γ χ‖ ≤ 1 :=
  (norm_submatrix_le _ (before ι γ σ r).symm.injective Function.injective_id).trans
    (opNorm_le_one_of_isometry (append_isometry _ m.normalized))

theorem portAction_norm : ‖portAction β γ r H‖ ≤ 4 :=
  (norm_submatrix_le _ (after ι β γ σ r).symm.injective
    (after ι β γ σ r).symm.injective).trans m.norm_correction

omit [Fintype β] [Fintype γ] in
theorem portAction_adjoint : (portAction β γ r H)ᴴ = portAction β γ r H := by
  rw [portAction, conjTranspose_submatrix, m.hermitian]

theorem portAction_moment (V : Matrix (ι × β) ι ℂ) (hv : Vᴴ * V = 1) :
    let A := portAction β γ r H
    let K := portKet ι γ χ
    let W := V ⊗ₖ (1 : Matrix (Extra γ σ r) (Extra γ σ r) ℂ)
    Kᴴ * (Wᴴ * (A * A) * W) * K = (2 * h : ℂ) • (1 : Matrix (ι × γ) (ι × γ) ℂ) := by
  dsimp only
  rw [portAction_second (γ := γ) H χ V]
  have h₁ : (append χ)ᴴ * correction (β × γ) r (square H) * append χ =
      (2 * h : ℂ) • (1 : Matrix (ι × β × γ) (ι × β × γ) ℂ) := by
    rw [← correction_square, m.average_square]
  rw [inputAction, withPorts_adjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    withPorts_append_adjoint, Matrix.mul_assoc _ (withPorts σ r (parallel γ V)), withPorts_append,
    Matrix.mul_assoc (parallel γ V)ᴴ, ← Matrix.mul_assoc _ _ (parallel γ V),
    Matrix.mul_assoc (parallel γ V)ᴴ, h₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    parallel_isometry hv]

set_option synthInstance.maxSize 512 in
theorem early_program [Nonempty ι] [NeZero n] {L : ℕ} (hL : 0 < L)
    (hn : n = earlyCount (Fintype.card ι) L)
    (V : Matrix (ι × β) ι ℂ) (hv : Vᴴ * V = 1) :
    let v := productVector (Fin n) (choiVector V)
    let C := earlyAverage n L ι β γ
    let G := spectator ι (single γ v)
    let T := withPorts σ r G
    let W := parallel γ V
    ‖Tᴴ * inputAction r H C * T - inputAction r H W‖ ≤ 8 * (L : ℝ)⁻¹ ^ 4 ∧
      ‖Gᴴ * prepGram χ H C * G - prepGram χ H W‖ ≤
        80 * (L : ℝ)⁻¹ ^ 4 + 6 * h * (L : ℝ)⁻¹ := by
  intro v C G T W
  have h₂ := m.portAction_moment (γ := γ) V hv
  have h₂' : ‖(2 * h : ℂ) • (1 : Matrix (ι × γ) (ι × γ) ℂ)‖ ≤ 2 * h := by
    rw [norm_smul, Complex.norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg m.h_nonneg]
    exact mul_le_of_le_one_right (by linarith [m.h_nonneg]) (opNorm_one_le _)
  obtain ⟨hb,hr⟩ := early_estimator hL hn V hv (portAction β γ r H) m.portAction_adjoint
    m.portAction_norm (portKet ι γ χ) m.portKet_norm (h := h) (by dsimp only; rw [h₂]; exact h₂')
  constructor
  · unfold T G C W v
    rw [inputAction_compressed, inputAction_parallel]
    let e := before ι γ σ r
    have hre (X Y : Matrix (ι × Extra γ σ r) (ι × Extra γ σ r) ℂ) :
        ‖X.submatrix e e - Y.submatrix e e‖ ≤ ‖X - Y‖ :=
      norm_submatrix_le (X - Y) e.injective e.injective
    exact (hre _ _).trans hb
  · unfold G C W v
    rw [prepGram, prepGram, m.raw_gram, m.raw_gram, squarePrep_average H χ V L,
      squarePrep_parallel H χ V]
    exact hr

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary.ResourceMoments
