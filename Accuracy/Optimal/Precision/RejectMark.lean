import Accuracy.Optimal.Precision.Rejected
import Accuracy.Optimal.Precision.Conditional

/-!
# The prohibited component vanishes on the ordinary emitted list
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

open Shared Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

abbrev beforeA (s : Fin q) := S.saved (select q a) (atA s)

def refuse : Propagation (S.staged C a).tapes (atA s + 1) :=
  Frozen.atLeft s ((S.beforeA a s).map (rejected a)) 1

def rejectedTape : CMatrix (Private C (S.campaign a)) :=
  (S.staged C a).conditioned (fun n =>
    atSite s (rejected a ((S.beforeA a s).live (Fin.last q) n)))

def reject := attach C (S.campaign a) (S.rejectedTape C a s) 1

theorem realize_reject :
    S.reject C a s = (S.staged C a).realize (S.refuse C a s) := by
  rw [reject,rejectedTape,conditioned_shown]
  exact congrArg (S.staged C a).showControl (funext fun n =>
    (focusA_last s (rejected a ((S.beforeA a s).live (Fin.last q) n)) 1).symm)

def rejectedEffect :=
  Iso.back ((S.staged C a).tapes.A s) (fresh ((S.staged C a).tapes.mid s)
    (fun n => rejected a ((S.beforeA a s).mid s n)))

theorem rejectedEffect_zero : S.rejectedEffect C a s = 0 := by
  let W := S.opened (select q a) s.castSucc
  let V := W.first S s.isLt.le s.isLt.le (some a)
  let T := S.beforeA a s
  have h (n j : (S.staged C a).tapes.live s.castSucc) :
      part (S.rejectedEffect C a s) n j = 0 := by
    have hp := fresh_back ((S.staged C a).tapes.A s) (fun u => rejected a (T.live s.castSucc u))
      (fun u => rejected a (T.mid s u))
      (fun r x f y he => congrArg (rejected a) (T.first s le_rfl r x f y he)) n j
    refine hp.trans ?_
    have hz : (V n.1).pull (rejected a (T.live s.castSucc n)) (fun _ => 1) = 0 := by
      unfold T beforeA
      erw [S.saved_A]
      exact S.pull_rejected _ _ a _
    have ht : Matrix.fromBlocks (0 : CMatrix (Record k)) 0 0
        (0 : CMatrix Unit) = 0 := by ext (x|x) (y|y) <;> rfl
    have hg := W.epoch.step_fresh V (rejected a (T.live s.castSucc n)) 0 n j
      (by rw [ht,Matrix.zero_kronecker]; exact hz)
    refine hg.trans ?_
    have he : effective (K := K) (0 : CMatrix (Record k)) = 0 := by
      ext ⟨_,x|x⟩ ⟨_,y|y⟩ <;> simp [effective]
    simp [he]
  ext ⟨x,n⟩ ⟨y,j⟩
  exact congrArg (fun A : CMatrix (Env k K) => A x y) (h n j)

theorem refuse_zero (A D : Box k K) :
    ((S.staged C a).first A s)ᴴ *
      (S.staged C a).midControl (S.refuse C a s) s * (S.staged C a).first D s = 0 := by
  let L := S.staged C a
  have hh := rollout_cross (Y := (L.deck.gate s).firstWire) (snocA k s.val s.val)
    (L.tapes.A s) ((L.deck.gate s).firstCall A) ((L.deck.gate s).firstCall D)
    (referee 1 s.val s.val) (fun n => rejected a ((S.beforeA a s).mid s n))
  simp only [← focusA_origin] at hh
  refine hh.trans ?_
  change _ ⊗ₖ Live.cross (Y := (L.deck.gate s).firstWire) ((L.deck.gate s).firstCall A)
    ((L.deck.gate s).firstCall D) (S.rejectedEffect C a s) = _
  rw [S.rejectedEffect_zero C a s]
  simp only [Live.cross,Matrix.kronecker_zero,Matrix.mul_zero,Matrix.zero_mul]

theorem reject_mark :
    (S.law C a F).filtration.Mark (atA s) (S.reject C a s) := by
  rw [realize_reject]
  exact (S.staged C a).realize_markA S.G S.O F s _ (S.refuse_zero C a s _ _)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
