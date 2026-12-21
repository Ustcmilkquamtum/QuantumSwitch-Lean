import Accuracy.Optimal.Precision.Program.Derivative

/-! # Carrying a history-dependent mark from its cut to the final registers -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

open Transcript World PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (p : Trial K)
    (s : Fin q) (c e : Bit)

abbrev ControlAt :=
  Frozen (S.staged C a).tapes (atA s) (CMatrix (Release k))

def event (T : ControlAt S C a s) (Z : CMatrix (Fin k)) : CMatrix (S.Evidence C a) :=
  attach C (S.campaign a) ((S.staged C a).conditioned (fun m =>
    atSite s (T.live (Fin.last q) m))) Z

def localEvent (T : ControlAt S C a s) (Z : CMatrix (Fin k)) :
    CMatrix ((S.staged C a).mid s) :=
  (S.staged C a).midControl (Frozen.atLeft s T Z) s

theorem event_eq (T : ControlAt S C a s) (Z : CMatrix (Fin k)) :
    event S C a s T Z = (S.staged C a).realize (Frozen.atLeft s T Z) := by
  rw [event,conditioned_shown]
  exact congrArg (S.staged C a).showControl
    (funext fun n => (focusA_last s (T.live (Fin.last q) n) Z).symm)

theorem carry (T : ControlAt S C a s) (Z : CMatrix (Fin k))
    (v : (S.staged C a).mid s → ℂ) :
    event S C a s T Z *ᵥ ((S.law C a F).between s *ᵥ v) =
      (S.law C a F).between s *ᵥ (localEvent S C a s T Z *ᵥ v) := by
  erw [event_eq,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact congrArg (fun M => M *ᵥ v) (((S.staged C a).spectator
    (Frozen.atLeft s T Z) S.G S.O F).middle s le_rfl).direct

theorem split_event (T : ControlAt S C a s) (Z : CMatrix (Fin k))
    (v : (S.staged C a).mid s → ℂ) (z : IndexAt S C a s) :
    piece (localEvent S C a s T Z *ᵥ v) z =
      (Z ⊗ₖ T.mid s z.2.2.2) *ᵥ piece v z := by
  simp only [localEvent,PhysicalPlan.midControl,Frozen.atLeft,focusA_origin]
  exact piece_control _ _ _ _


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
