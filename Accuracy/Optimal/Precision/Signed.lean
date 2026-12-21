import Accuracy.Optimal.Moments.Targets
import Accuracy.Optimal.Moments.Shear
import Accuracy.Optimal.Shared.Collective

/-!
# Signed collective readout used by the directional transfer estimate

The hypotheses involve a density on the released tape. Group flags are
kept coherent. The external instrument produces a decomposition dominated
by the original density and can choose both directions after the outcome.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Shared
open scoped MatrixOrder ComplexOrder

variable {q : ℕ}

def tiltLink (c d : Bit) (u w : Fin k → ℂ) (t : ℝ) : CMatrix (Data k) :=
  let H := off c d (vecMulVec u (star w))
  t • (H + Hᴴ)

def signedMark (q : ℕ) (a : Axes k) (c d : Bit) : CMatrix (Tape k q × Fin k) :=
  (k:ℂ)⁻¹ • ∑ i, ∑ j, collectiveOp q (a.unitOp (c,i) (d,j)) ⊗ₖ
    (Matrix.single i j (1:ℂ))

def SignedMoment (ρ : CMatrix (Tape k q)) (A t : ℝ) : Prop :=
  ∀ (a : Axes k) (c d : Bit), c ≠ d → ∀ (u w : Fin k → ℂ), weight u = 1 → weight w = 1 →
    (ρ * wordPower q (a.represent ((1 - tiltLink c d u w t)⁻¹))).trace.re ≤
      Real.exp (A * load q k * t^2)

def SignedEstimate : Prop :=
  ∀ A b : ℝ, 1 ≤ A → 0 < b → b ≤ 1/2 →
    ∃ B : ℝ, 0 < B ∧ ∃ k₀ : ℕ, ∀ {k q : ℕ} [NeZero k], k₀ ≤ k → 1 ≤ load q k →
      ∀ ρ : CMatrix (Tape k q), 0 ≤ ρ → ρ.trace.re ≤ 1 →
      SignedMoment ρ A (b * Real.sqrt (k / (k + load q k))) →
      ∀ {Z : Type} [Fintype Z] (σ : Z → CMatrix (Tape k q)),
      (∀ z, 0 ≤ σ z) → ∑ z, σ z ≤ ρ →
      ∀ (a : Z → Axes k) (c d : Bit), c ≠ d →
      ∃ P : Z → CMatrix (Tape k q),
        (∀ z, (signedMark q (a z) c d)ᴴ * signedMark q (a z) c d ≤
          P z ⊗ₖ (1 : CMatrix (Fin k))) ∧
        (∀ z, (P z)ᴴ = P z) ∧
        ∑ z, (σ z * ((P z)ᴴ * P z)).trace.re ≤ B * ((k + load q k) / k)^2

end QuantumSwitch.Accuracy.Optimal.Precision
