import Accuracy.TwoSidedCorrection.ProductBounds
import Accuracy.TwoSidedCorrection.EstimatedEdges
import QuantumSwitch.Circuits.Basic

/-!
# Rectangular products in Lemma S4.3

The middle of the word, after stripping off three corrections and
the three adjoining contractions, can pass through any finite sequence
of auxiliary spaces. Its length counts the remaining corrections.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι σ r : Type} [Fintype ι] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq r]

inductive Middle (H : Blocks ι σ) (r : Type) [Fintype r] [DecidableEq r] (α : Register) :
    (β : Register) → ℕ → Matrix ((ι × β × σ) × r) ((ι × α × σ) × r) ℂ → Prop where
  | base {β : Register} {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
      Middle H r α β 0 (withPorts σ r U)
  | step {β γ : Register} {n : ℕ} {M : Matrix ((ι × β × σ) × r) ((ι × α × σ) × r) ℂ}
      (hm : Middle H r α β n M) {U : Matrix (ι × γ) (ι × β) ℂ} (hu : ‖U‖ ≤ 1) :
      Middle H r α γ (n+1) (withPorts σ r U * correction β r H * M)

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ t b : ℝ} (m : ResourceMoments χ H h μ)
  {α β γ δ η : Register}

include m

theorem chain_norm {n : ℕ} {M : Matrix ((ι × β × σ) × r) ((ι × α × σ) × r) ℂ}
    (hm : Middle H r α β n M) : ‖M‖ ≤ 4 ^ n := by
  induction hm with
  | base hu => exact chain_base hu
  | step _ hu ih => exact m.chain_step ih hu

theorem two_insertions (hb : MomentRate h μ t b)
    {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖(correction β r H * (withPorts σ r U * (correction α r H * append χ)) :
      Matrix ((ι × β × σ) × r) (ι × α) ℂ)‖ ≤ b * t^2 :=
  (m.double_norm hu).trans hb.double

/-- The j = n+3 branch. The j = 2 estimate is compressed_two. -/
theorem product_chain (hb : MomentRate h μ t b)
    {L : Matrix (ι × δ) (ι × η) ℂ} {R : Matrix (ι × α) (ι × γ) ℂ}
    {U : Matrix (ι × β) (ι × α) ℂ} (hl : ‖L‖ ≤ 1) (hu : ‖U‖ ≤ 1) (hr : ‖R‖ ≤ 1)
    {n : ℕ} {M : Matrix ((ι × η × σ) × r) ((ι × β × σ) × r) ℂ}
    (hm : Middle H r β η n M) :
    ‖((append χ)ᴴ * withPorts σ r L *
      (correction η r H * M * correction β r H * withPorts σ r U * correction α r H) *
      withPorts σ r R * append χ : Matrix (ι × δ) (ι × γ) ℂ)‖ ≤
      b^2 * 4^(n+3) * t^3 := by
  refine (m.compressed_long hl hu hr (m.chain_norm hm)).trans ?_
  have ht := hb.nonneg
  have hp := hb.bound
  calc
    _ ≤ (b*t) * 4^n * (b*t^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hb.single (by positivity)) hb.double
        (Real.sqrt_nonneg _) (by positivity)
    _ = b^2 * 4^n * t^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_add_right n 3))
      (sq_nonneg _)) (by positivity)

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
