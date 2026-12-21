import Accuracy.Optimal.Precision.LocalPrices
import Accuracy.Optimal.Precision.DiagonalTrace
import Accuracy.Optimal.Precision.RowNorm

/-! # Two local bounds at coincident B positions -/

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

def inputX (y z : Fin k) : CMatrix ((S.staged C a).mid s) :=
  (1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ
    ((((S.staged C a).deck.gate s).relay
      (resetLaw (boost 1 e e (fun _ => columnUnit (y,z))))) ⊗ₖ
      (1 : CMatrix ((S.staged C a).tapes.mid s)))

def portX (y z : Fin k) : CMatrix (S.Evidence C a) :=
  S.retainB C a F s * S.inputX C a e s y z * (S.retainB C a F s)ᴴ

structure CoincidentLocal (D : ℝ) : Prop where
  incoming : ∀ (F : Frames k K) (e : Bit) (s : Fin q)
    (v : Fin k → S.Evidence C a → ℂ),
    (∀ y, (S.law C a F).filtration.Past (atB s) (v y)) →
    testLine (S.portX C a F e s) v ≤ D * testLine (S.Bline C a 0 s) v
  rough : ∀ (c e : Bit) (s : Fin q), c ≠ e →
    RowNorm (D*k) (S.rowB C a c e s)

end Setting

def CoincidentPrice : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ {k K q R : ℕ} [NeZero k] [NeZero K]
    (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K), S.CoincidentLocal C a D

end QuantumSwitch.Accuracy.Optimal.Precision
