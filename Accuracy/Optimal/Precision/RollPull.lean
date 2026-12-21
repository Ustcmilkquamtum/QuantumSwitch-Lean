import Accuracy.Optimal.Precision.FreshControl
import Accuracy.Optimal.Precision.MixedResponse
import Accuracy.Optimal.Precision.PrivateMarks

/-!
# Pullback of a release in the actual adaptive plan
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

open Moments Transcript

namespace Transcript

variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T]
    {X Y M N : Register} (e : T ≃ S × Release k)
    (I : ADevice k K M N) (D D' : Env k K → Matrix Y X ℂ)

theorem rollout_cross (Z : CMatrix S) (V : N → CMatrix (Release k)) :
    (rollout e D I)ᴴ * control Y (fun n => appear e Z (V n)) * rollout e D' I =
      Z ⊗ₖ Live.cross D D' (Iso.back I (fresh N V)) := by
  let W := Live.process (N := Register.of (Release k × N)) D I
  have h : (rollout e D I)ᴴ =
      Iso.perm (((1 : CMatrix S) ⊗ₖ W)ᴴ) (Equiv.refl _) (record e Y N) := rfl
  rw [h,control_appear,rollout,Iso.perm_mul,Iso.perm_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,← Live.process_cross (N := Register.of (Release k × N))]
  rfl

end Transcript

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d) (H : L.Memory) (B : ℝ) (c e : Bit)
    (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k)) (A D : Box k K)

def aEffect :=
  Iso.back (L.tapes.A s) (aUnit K B c e l m ⊗ₖ (1 : CMatrix (L.tapes.mid s)))

def bEffect :=
  Iso.back (L.tapes.B s) (fresh (L.tapes.live s.succ)
    (fun n => bProbe ((H s).live s.succ n).By c e l m))

theorem left_cross :
    (L.first A s)ᴴ * L.midControl (L.leftOp B c e s l m Z) s * L.first D s =
      referee Z s.val s.val ⊗ₖ
        Live.cross (Y := (L.deck.gate s).firstWire) ((L.deck.gate s).firstCall A)
          ((L.deck.gate s).firstCall D) (L.aEffect B c e s l m) := by
  have h := rollout_cross (Y := (L.deck.gate s).firstWire) (snocA k s.val s.val)
    (L.tapes.A s) ((L.deck.gate s).firstCall A) ((L.deck.gate s).firstCall D)
    (referee Z s.val s.val) (fun _ => aUnit K B c e l m)
  simp only [fresh_const,← focusA_origin] at h
  exact h

theorem right_cross :
    (L.second A s)ᴴ * L.liveControl (L.rightOp H c e s l m Z) s.succ * L.second D s =
      referee Z (s.val+1) s.val ⊗ₖ
        Live.cross (X := (L.deck.gate s).firstWire) ((L.deck.gate s).secondCall A)
          ((L.deck.gate s).secondCall D) (L.bEffect H c e s l m) := by
  have h := rollout_cross (X := (L.deck.gate s).firstWire) (snocB k (s.val+1) s.val)
    (L.tapes.B s) ((L.deck.gate s).secondCall A) ((L.deck.gate s).secondCall D)
    (referee Z (s.val+1) s.val) (fun n => bProbe ((H s).live s.succ n).By c e l m)
  simp only [← focusB_origin] at h
  exact h

theorem bEffect_at (n j : L.tapes.mid s) :
    part (L.bEffect H c e s l m) n j =
      part (Iso.back (L.tapes.B s)
        (bProbe ((H s).mid s n).By c e l m ⊗ₖ (1 : CMatrix (L.tapes.live s.succ)))) n j :=
  fresh_back _ (fun v => bProbe ((H s).mid s v).By c e l m)
    (fun v => bProbe ((H s).live s.succ v).By c e l m)
    (fun r i f j hi => congrArg (fun Q : Bank k K => bProbe Q.By c e l m)
      ((H s).second s le_rfl r i f j hi)) _ _

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
