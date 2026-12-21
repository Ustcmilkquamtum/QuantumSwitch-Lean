import Accuracy.Optimal.Precision.DirectedRows
import Accuracy.Optimal.Shared.DirectionBell

/-! # Bell tests on either coordinate of the actual recovered B list -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared

def EX (b : Bit) (y z : Fin k) : CMatrix (Release k) :=
  expose (groups (fun _ => if b = 0 then columnUnit (y,z) ⊗ₖ (1 : CMatrix (Fin k))
    else (1 : CMatrix (Fin k)) ⊗ₖ columnUnit (y,z)))

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

def Bline (b : Bit) (t : Fin q) (y z : Fin k) : CMatrix (S.Evidence C a) :=
  PhysicalPlan.attach C (S.campaign a)
    ((S.staged C a).rightTape (fun _ => atSite t (EX b y z))) 1

def DirectionBound (b : Bit) (T : Finset (Fin q)) : Prop :=
  ∃ J : Readout k (S.Rest C a), ∀ {I : Type} [Fintype I]
    (v : I → Fin k → Film k K (S.Evidence C a)),
    (∑ t ∈ T, ∑ i, ∑ y, ∑ z,
      ((v i y).duet (Film.act (S.Bline C a b t y z) (v i z))).re) ≤
        ((k:ℝ)^2+T.card) * ∑ i, S.directed C a J (v i)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
