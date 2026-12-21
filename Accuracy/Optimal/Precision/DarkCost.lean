import Accuracy.Optimal.Precision.PaidSignal

/-!
# A second-moment estimate for the non-star B derivatives

The effect is independent of all Haar frames. Its second moment in the
ordinary state can be estimated after a measurement on the private tape.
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
open scoped MatrixOrder ComplexOrder

def DarkCost (K : ℕ) [NeZero K] : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ (k : ℕ) [NeZero k] (q : ℕ), 1 ≤ q →
    ∀ (C : Circuit k K (2*q)) (X : Type) [Fintype X] [DecidableEq X]
      (S : Capture C X) (p : Trial K) (G : Geometry k) (O : Angles k K)
      (z : ℝ), 0 < z → z ≤ 1 → Prior.Allowed O z G →
    ∀ (c d : Bit), c ≠ d →
    ∀ P : CMatrix (WireOut k K × Capture.Hidden k X), 0 ≤ P →
    let x := S.wave G O p
    (∑ m, ((x.pulse (B K) c d m).duet (act P (x.pulse (B K) c d m))).re) ≤
      A * q * k * Real.sqrt (act P x.field).mass

end QuantumSwitch.Accuracy.Optimal.Precision
