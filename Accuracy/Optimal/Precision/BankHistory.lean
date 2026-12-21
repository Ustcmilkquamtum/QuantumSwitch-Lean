import Accuracy.Optimal.Precision.Frozen

/-!
# The bank visible before any A or B release

The history label records the predecessor of each outcome.  An old
control can therefore be recovered exactly, even on a superposition of
distinct helper basis vectors.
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

variable {q R : ℕ}

theorem Epoch.step_parent (E : Epoch k K) (G : E.Flow R)
    (r : Release k) (n : (E.advance G).state R) (e : Env k K) (m : E.state R)
    (h : E.step G (r,n) (e,m) ≠ 0) : n.1.1.2 = m.1 := by
  have ht : n.1.1 = (e.1,m.1) := by
    by_contra hn
    exact h (E.step_off G r n.1.1 (e.1,m.1) n.1.2 n.2 e.2 m.2 hn)
  exact congrArg Prod.snd ht

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R)
    (a : Fin q → Option (Tag K)) (t : ℕ)

def earlierMid (i : Fin q)
    (previous : (S.opened a i.castSucc).epoch.hist → Bank k K)
    (j : (S.openedMid a i).epoch.hist) : Bank k K :=
  if t ≤ atA i then previous j.1.2 else (S.openedMid a i).epoch.bank j

def earlier : (i : Fin (q+1)) → (S.opened a i).epoch.hist → Bank k K :=
  Fin.induction (motive := fun i => (S.opened a i).epoch.hist → Bank k K)
    (S.opened a 0).epoch.bank
    (fun i previous j =>
      if t ≤ atB i then S.earlierMid a t i previous j.1.2 else (S.opened a i.succ).epoch.bank j)

def saved : Frozen (S.double a) t (Bank k K) where
  live i m := S.earlier a t i m.1
  mid i m := S.earlierMid a t i (S.earlier a t i.castSucc) m.1
  first i h r n e m he := by
    have hh := (S.opened a i.castSucc).epoch.step_parent
      ((S.opened a i.castSucc).first S i.isLt.le i.isLt.le (a i)) r n e m he
    exact (ite_eq_left h : S.earlierMid a t i (S.earlier a t i.castSucc) n.1 = _).trans
      (congrArg (S.earlier a t i.castSucc) hh)
  second i h r n e m he := by
    have hh := (S.openedMid a i).epoch.step_parent (S.openedMid a i).second r n e m he
    exact (ite_eq_left h : S.earlier a t i.succ n.1 =
      S.earlierMid a t i (S.earlier a t i.castSucc) n.1.1.2).trans
      (congrArg (S.earlierMid a t i (S.earlier a t i.castSucc)) hh)

theorem earlier_now (i : Fin (q+1)) (j : (S.opened a i).epoch.hist) :
    S.earlier a (2*i.val) i j = (S.opened a i).epoch.bank j := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    unfold earlier
    rw [Fin.induction_succ]
    exact ite_eq_right (by rw [Fin.val_succ]; unfold atB; omega)

theorem saved_A (i : Fin q) (m : (S.double a).live i.castSucc) :
    (S.saved a (atA i)).live i.castSucc m = (S.opened a i.castSucc).epoch.bank m.1 :=
  S.earlier_now a i.castSucc m.1

theorem saved_B (i : Fin q) (m : (S.double a).mid i) :
    (S.saved a (atB i)).mid i m = (S.openedMid a i).epoch.bank m.1 := by
  exact ite_eq_right (show ¬atB i ≤ atA i by unfold atA atB; omega)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
