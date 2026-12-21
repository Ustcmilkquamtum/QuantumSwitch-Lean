import Accuracy.Optimal.Precision.UnfoldB

/-!
# The same private instrument with both release tapes explicit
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

variable {q R m n : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)

namespace Setting

theorem sameA {D E : Bank k K} (hd : D.charge R q q) (he : E.charge R q q)
    (pick : Tag K → Bool) (h : D = E) :
    Routing.Same (S.routeA D hd pick) (S.routeA E he pick) := by
  subst E
  exact ⟨rfl,HEq.rfl⟩

omit [NeZero K] in
theorem sameB {D E : Bank k K} (R : ℕ) (h : D = E) :
    Routing.Same (routeB D R) (routeB E R) := by
  subst E
  exact ⟨rfl,HEq.rfl⟩

end Setting

namespace Window

variable (P : Window k K R m n)

abbrev openB : Window k K R m (n+1) where
  epoch := P.epoch.advance P.second
  charged j := Setting.nextB_charge _ (P.charged j.1.2) j.2.1

def releaseB : ADevice k K P.space P.openB.space := P.epoch.step P.second

include S in
theorem releaseB_iso (hm : m ≤ q) (hn : n ≤ q) :
    P.releaseBᴴ * P.releaseB = 1 :=
  P.epoch.step_iso _ (fun i => S.valid_B _ (P.allowed hm hn i))

variable {P} {Q : Window k K R m n} (d : Epoch.Display (Tape k n) P.epoch Q.epoch)

def showA (hm : m ≤ q) (hn : n ≤ q) (a : Option (Tag K)) :
    Epoch.Display (Tape k n) (P.advanceA S hm hn a).epoch (Q.advanceA S hm hn a).epoch :=
  d.advance (G := P.first S hm hn a) (H := Q.first S hm hn a)
    (fun y i => S.sameA _ _ _ (d.bank y i))

def showB : Epoch.Display (Tape k (n+1)) P.openB.epoch Q.advanceB.epoch :=
  (d.advance (G := P.second) (H := Q.second)
    (fun y i => Setting.sameB R (d.bank y i))).release

theorem readA (hm : m ≤ q) (hn : n ≤ q) (a : Option (Tag K))
    (r : Release k) (u : (P.advanceA S hm hn a).space) (v : P.space)
    (e : Env k K) (y z : Tape k n) :
    Q.runA S hm hn a (r,(showA S d hm hn a).showState R (y,u))
        (e,d.showState R (z,v)) =
      if y = z then P.runA S hm hn a (r,u) (e,v) else 0 :=
  d.step (G := P.first S hm hn a) (H := Q.first S hm hn a)
    (fun y i => S.sameA _ _ _ (d.bank y i)) r u v e y z

omit [NeZero K] in
theorem readB (r : Release k) (u : P.openB.space) (v : P.space)
    (e : Env k K) (y z : Tape k n) :
    Q.runB ((showB d).showState R (Path.snoc _ n (r,y),u)) (e,d.showState R (z,v)) =
      if y = z then P.releaseB (r,u) (e,v) else 0 :=
  d.close (G := P.second) (H := Q.second)
    (fun y i => Setting.sameB R (d.bank y i)) r u v e y z

end Window

end QuantumSwitch.Accuracy.Optimal.Precision
