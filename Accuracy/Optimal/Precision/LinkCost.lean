import Accuracy.Optimal.Precision.PaidSignal

/-!
# The link part of a compensated derivative on a sliced output

A fixed matrix can slice a released coordinate and keep every remaining
coordinate as a spectator. All slices share a single Haar variable for
each tag, throughout the adaptive run.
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

open World Film

namespace Wave

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [NeZero k] [NeZero K]
    (x : Wave k K X) (c d : Bit) (G : Geometry k) (O : Angles k K)

def links (p : Pair k) :=
  x.corrected c d G O p - x.pulse (A K) c d p

def sliced (M : Matrix (Fin k × Y) (WireOut k K × X) ℂ) :=
  ∑ i : Fin k, ∑ j : Fin k, act ((Matrix.single i j (1:ℂ)) ⊗ₖ (1 : CMatrix Y))
    (act M (x.links c d G O (i,j)))

end Wave

def LinkCost (K : ℕ) [NeZero K] : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ (k : ℕ) [NeZero k] (q : ℕ) (z : ℝ), 0 ≤ z →
    ∀ (C : Circuit k K (2*q)) (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y]
      (S : Capture C X) (p : Trial K) (G : Geometry k) (O : Angles k K),
    Prior.Allowed O z G → ∀ (c d : Bit), c ≠ d →
    ∀ M : Matrix (Fin k × Y) (WireOut k K × Capture.Hidden k X) ℂ,
    ((S.wave G O p).sliced c d G O M).mass ≤
      A * ((q:ℝ) * z / k)^2 * (act M (S.wave G O p).field).mass

end QuantumSwitch.Accuracy.Optimal.Precision
