import Accuracy.Optimal.Precision.UnfoldWindow

/-!
# A private protocol with both release tapes available

The paired round index places the A operation before the B operation.
The display data identifies this explicit version with a protocol whose
B tape is part of its internal spectator register.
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

open Moments

structure DoubleTape (k K q : ℕ) where
  live : Fin (q+1) → Register
  mid : Fin q → Register
  start : live 0
  A : (s : Fin q) → ADevice k K (live s.castSucc) (mid s)
  B : (s : Fin q) → ADevice k K (mid s) (live s.succ)
  isoA : ∀ s, (A s)ᴴ * A s = 1
  isoB : ∀ s, (B s)ᴴ * B s = 1

namespace DoubleTape

variable {q : ℕ}

abbrev End (D : DoubleTape k K q) := D.live (Fin.last q)

structure Identifies (D : DoubleTape k K q) (P : Recording k K q) (d : P.live 0) where
  live : ∀ s, Tape k s.val × D.live s ≃ P.live s
  mid : ∀ s, Tape k s.val × D.mid s ≃ P.mid s
  start : live 0 ((fun _ => none),D.start) = d
  readA : ∀ s r u v e y z, P.A s (r,mid s (y,u)) (e,live s.castSucc (z,v)) =
    if y = z then D.A s (r,u) (e,v) else 0
  readB : ∀ s r u v e y z,
    P.B s (live s.succ (Path.snoc _ s.val (r,y),u)) (e,mid s (z,v)) =
      if y = z then D.B s (r,u) (e,v) else 0

end DoubleTape

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K]
    (S : Setting k K q R) (a : Fin q → Option (Tag K))

def opened : (s : Fin (q+1)) → Window k K R s.val s.val :=
  Fin.induction (motive := fun s => Window k K R s.val s.val)
    (Window.empty _ _ _) (fun s P => (P.advanceA S s.isLt.le s.isLt.le (a s)).openB)

abbrev openedMid (s : Fin q) :=
  (S.opened a s.castSucc).advanceA S s.isLt.le s.isLt.le (a s)

def double : DoubleTape k K q where
  live s := (S.opened a s).space
  mid s := (S.openedMid a s).space
  start := ⟨(),Classical.choice (Bank.start k K R)⟩
  A s := (S.opened a s.castSucc).runA S s.isLt.le s.isLt.le (a s)
  B s := (S.openedMid a s).releaseB
  isoA s := (S.opened a s.castSucc).runA_iso S s.isLt.le s.isLt.le (a s)
  isoB s := (S.openedMid a s).releaseB_iso S s.isLt s.isLt.le

def view : (s : Fin (q+1)) →
    Epoch.Display (Tape k s.val) (S.opened a s).epoch (S.timeline a s).epoch :=
  Fin.induction (motive := fun s =>
    Epoch.Display (Tape k s.val) (S.opened a s).epoch (S.timeline a s).epoch)
    ⟨{ toFun := fun p => p.2
       invFun := fun i => ((fun _ => none),i)
       left_inv := fun p => Prod.ext (by funext i; exact Fin.elim0 i) rfl
       right_inv := fun _ => rfl },fun _ _ => rfl⟩
    (fun s d => Window.showB (Window.showA S d s.isLt.le s.isLt.le (a s)))

abbrev viewMid (s : Fin q) : Epoch.Display (Tape k s.val)
    (S.openedMid a s).epoch (S.middle a s).epoch :=
  Window.showA S (S.view a s.castSucc) s.isLt.le s.isLt.le (a s)

def identify : (S.double a).Identifies (S.protocol a) (S.init a) where
  live s := (S.view a s).showState R
  mid s := (S.viewMid a s).showState R
  start := rfl
  readA s := Window.readA S (S.view a s.castSucc) s.isLt.le s.isLt.le (a s)
  readB s := Window.readB (P := S.openedMid a s) (Q := S.middle a s) (S.viewMid a s)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
