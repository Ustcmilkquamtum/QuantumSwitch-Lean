import Accuracy.Optimal.Precision.InputPrices

/-! # The slot containing both derivatives in the AB comparison -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def DefectLocal (D : ℝ) : Prop :=
  ∀ (F : Frames k K) (c e : Bit) (t : Fin q)
    (v : Pair k → S.Evidence C a → ℂ),
    c ≠ e → (∀ l, (S.law C a F).filtration.Past (atB t) (v l)) →
    weight ((k:ℂ)⁻¹ • ∑ l, S.defect C a F c e t l *ᵥ v l) ≤
      D / (k:ℝ)^2 * S.atX C a t v

end Setting

def PairPrice : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ {k K q R : ℕ} [NeZero k] [NeZero K]
    (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K), S.DefectLocal C a D

end QuantumSwitch.Accuracy.Optimal.Precision
