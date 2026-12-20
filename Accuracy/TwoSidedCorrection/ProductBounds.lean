import Accuracy.TwoSidedCorrection.ResourceMoments

/-!
# Products of two or more insertions

For j ≥ 3 the middle word may be any rectangular map with norm at most
4^(j−3). The base and step lemmas show this bound for every admissible
chain of external contractions, allowing dimensions to change at each step.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ δ η σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype η] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
  [DecidableEq η] [DecidableEq σ] [DecidableEq r]

theorem chain_base {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖withPorts σ r U‖ ≤ (4 : ℝ) ^ 0 := by
  rw [pow_zero]
  exact (withPorts_norm U).trans hu

/-- Pull the two exterior contractions through the resource embeddings. -/
theorem exterior_bound {L : Matrix (ι × δ) (ι × β) ℂ} {R : Matrix (ι × α) (ι × γ) ℂ}
    (hl : ‖L‖ ≤ 1) (hr : ‖R‖ ≤ 1) (χ : Matrix σ r ℂ)
    (Y : Matrix ((ι × β × σ) × r) ((ι × α × σ) × r) ℂ) :
    ‖((append χ)ᴴ * withPorts σ r L * Y * withPorts σ r R * append χ :
      Matrix (ι × δ) (ι × γ) ℂ)‖ ≤
    ‖((append χ)ᴴ * Y * append χ : Matrix (ι × β) (ι × α) ℂ)‖ := by
  rw [withPorts_append_adjoint, Matrix.mul_assoc _ (withPorts σ r R), withPorts_append,
    Matrix.mul_assoc L, ← Matrix.mul_assoc _ _ R, Matrix.mul_assoc L]
  exact (right_contraction hr _).trans (left_contraction hl _)

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem chain_step {M : Matrix ((ι × β × σ) × r) ((ι × α × σ) × r) ℂ}
    {n : ℕ} (hm : ‖M‖ ≤ 4 ^ n) {U : Matrix (ι × γ) (ι × β) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖withPorts σ r U * correction β r H * M‖ ≤ (4 : ℝ) ^ (n + 1) := by
  rw [pow_succ']
  exact opNorm_product ((left_contraction ((withPorts_norm U).trans hu) _).trans
    m.norm_correction) hm

theorem left_single_norm :
    ‖((append χ)ᴴ * correction α r H : Matrix (ι × α) ((ι × α × σ) × r) ℂ)‖ ≤
      Real.sqrt (2 * h) := by
  rw [← l2_opNorm_conjTranspose, conjTranspose_mul, m.hermitian, conjTranspose_conjTranspose]
  exact m.single_norm

/-- The compressed product estimate at j = 2 in (89). -/
theorem compressed_two {L : Matrix (ι × δ) (ι × β) ℂ} {R : Matrix (ι × α) (ι × γ) ℂ}
    {U : Matrix (ι × β) (ι × α) ℂ} (hl : ‖L‖ ≤ 1) (hu : ‖U‖ ≤ 1) (hr : ‖R‖ ≤ 1) :
    ‖((append χ)ᴴ * withPorts σ r L *
      (correction β r H * withPorts σ r U * correction α r H) *
      withPorts σ r R * append χ : Matrix (ι × δ) (ι × γ) ℂ)‖ ≤ 2 * h := by
  refine (exterior_bound hl hr _ _).trans ?_
  have hu' := (withPorts_norm (σ := σ) (r := r) U).trans hu
  have hb := opNorm_product (m.left_single_norm (α := β))
    ((left_contraction hu' _).trans (m.single_norm (α := α)))
  rw [← pow_two, Real.sq_sqrt (by linarith [m.h_nonneg])] at hb
  simpa only [Matrix.mul_assoc] using hb

/-- The compressed product estimate for j = n+3 in (89). -/
theorem compressed_long {L : Matrix (ι × δ) (ι × η) ℂ} {R : Matrix (ι × α) (ι × γ) ℂ}
    {U : Matrix (ι × β) (ι × α) ℂ} (hl : ‖L‖ ≤ 1) (hu : ‖U‖ ≤ 1) (hr : ‖R‖ ≤ 1)
    {n : ℕ} {M : Matrix ((ι × η × σ) × r) ((ι × β × σ) × r) ℂ} (hm : ‖M‖ ≤ 4 ^ n) :
    ‖((append χ)ᴴ * withPorts σ r L *
      (correction η r H * M * correction β r H * withPorts σ r U * correction α r H) *
      withPorts σ r R * append χ : Matrix (ι × δ) (ι × γ) ℂ)‖ ≤
      Real.sqrt (2 * h) * 4 ^ n * Real.sqrt (180 * μ) := by
  refine (exterior_bound hl hr _ _).trans ?_
  have hb := opNorm_product (opNorm_product (m.left_single_norm (α := η)) hm) (m.double_norm hu)
  simpa only [Matrix.mul_assoc] using hb

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
