import Accuracy.Optimal.Shared.BPrice.Fee

/-! # Pulling a test of the released B record through the ordinary suffix -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript PhysicalPlan

theorem carried {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    [DecidableEq Y] {M : Matrix X Y ℂ} {A : CMatrix X} {D : CMatrix Y}
    (hi : Mᴴ * M = 1) (h : A*M = M*D) (W : Matrix Y T ℂ) :
    Iso.back (M*W) A = Iso.back W D := by
  rw [Iso.back_comp]
  have he : Iso.back M A = D := by
    rw [Iso.back,Matrix.mul_assoc,h,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [he]

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

def runner (W : CMatrix (Release k)) :=
  Frozen.atRight s (Frozen.constant (S.staged C a).tapes (atB s) W) 1

def response (A D : Box k K) (W : CMatrix (Release k)) :=
  let L := S.staged C a
  Live.cross (X := (L.deck.gate s).firstWire)
    ((L.deck.gate s).secondCall A)
    ((L.deck.gate s).secondCall D)
    (Iso.back (L.tapes.B s) (W ⊗ₖ (1 : CMatrix (L.tapes.live s.succ))))

variable (W : CMatrix (Release k))

theorem signal_end : S.tile C a false s W 1 = (S.staged C a).realize (runner S C a s W) := by
  rw [Setting.tile,Setting.boardB,(S.staged C a).right_shown,PhysicalPlan.realize]
  exact congrArg (S.staged C a).showControl (funext fun _ => (focusB_last s W 1).symm)

theorem signal_origin (A D : Box k K) :
    ((S.staged C a).second A s)ᴴ *
      (S.staged C a).liveControl (runner S C a s W) s.succ *
      (S.staged C a).second D s =
      (1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ response S C a s A D W := by
  let L := S.staged C a
  have he := rollout_cross (X := (L.deck.gate s).firstWire) (snocB k (s.val+1) s.val)
    (L.tapes.B s) ((L.deck.gate s).secondCall A) ((L.deck.gate s).secondCall D) (referee (1 : CMatrix (Fin k)) (s.val+1) s.val) (fun _ => W)
  simp only [← focusB_origin,fresh_const] at he
  simp only [referee,Matrix.one_kronecker_one] at he
  exact he

theorem retained :
    Iso.back (S.retainB C a F s) (S.tile C a false s W 1) =
      (1 : CMatrix (Transcript k (s.val+1) s.val)) ⊗ₖ response S C a s (boxB F) (boxB F) W := by
  let L := S.staged C a
  have hc := (L.spectator (runner S C a s W) S.G S.O F).through s.succ
    (by rw [Fin.val_succ]; unfold atB; omega)
  rw [signal_end,Setting.retainB,TwoStage.between]
  erw [carried
    ((S.law C a F).suffix_iso s.succ) hc.direct]
  exact signal_origin S C a s W (boxB F) (boxB F)

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
