import Accuracy.TwoSidedCorrection.IdealBridge
import Accuracy.TwoSidedCorrection.OverlapComparison

/-!
# Adjoining a pure program to a live isometry

The two intertwinings describe the action of the live isometry and of its
adjoint on the subspaces where the spectator program has the prescribed
state. They imply the same identity for the range projection.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ δ η κ σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype η] [Fintype κ]
  [Fintype σ] [Fintype r] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ] [DecidableEq η] [DecidableEq κ] [DecidableEq σ] [DecidableEq r]

structure Extension (V : Matrix (ι × β) (ι × α) ℂ) (W : Matrix (ι × δ) (ι × γ) ℂ)
    (e : Matrix γ α ℂ) (f : Matrix δ β ℂ) : Prop where
  input : eᴴ * e = 1
  output : fᴴ * f = 1
  iso : Wᴴ * W = 1
  forward : W * spectator ι e = spectator ι f * V
  backward : Wᴴ * spectator ι f = spectator ι e * Vᴴ

namespace Extension

variable {V : Matrix (ι × β) (ι × α) ℂ} {W : Matrix (ι × δ) (ι × γ) ℂ}
    {e : Matrix γ α ℂ} {f : Matrix δ β ℂ} (m : Extension V W e f)

include m

omit [DecidableEq δ] in
theorem left : (spectator ι f)ᴴ * W = V * (spectator ι e)ᴴ := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose m.backward

omit [DecidableEq δ] in
theorem projection : W * Wᴴ * spectator ι f = spectator ι f * (V * Vᴴ) := by
  rw [Matrix.mul_assoc, m.backward, ← Matrix.mul_assoc, m.forward, Matrix.mul_assoc]

theorem gram (χ : Matrix σ r ℂ) (H : Blocks ι σ) :
    (spectator ι e)ᴴ * prepGram χ H W * spectator ι e = prepGram χ H V :=
  gram_natural χ H m.input _ m.forward m.backward

omit [DecidableEq κ] in
theorem compose {X : Matrix (ι × κ) (ι × η) ℂ} {g : Matrix η γ ℂ} {k : Matrix κ δ ℂ}
    (p : Extension W X g k) : Extension V X (g * e) (k * f) := by
  refine ⟨?_, ?_, p.iso, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, p.input, Matrix.one_mul, m.input]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc kᴴ, p.output, Matrix.one_mul, m.output]
  · rw [← spectator_mul, ← spectator_mul, ← Matrix.mul_assoc, p.forward, Matrix.mul_assoc,
      m.forward, Matrix.mul_assoc]
  · rw [← spectator_mul, ← spectator_mul, ← Matrix.mul_assoc, p.backward, Matrix.mul_assoc,
      m.backward, Matrix.mul_assoc]

end Extension

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
