import Accuracy.Optimal.Precision.Control

/-!
# Restricting a one-record matrix to a chronological prefix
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

open Moments Shared

namespace Transcript

variable {q : ℕ} (s : Fin q) (M : CMatrix (Release k))

def held (t : Fin (q+1)) : CMatrix (Tape k t.val) :=
  kernel (cut (lone s M) t)

theorem held_last : held s M (Fin.last q) = atSite s M := by
  exact atSite_lone s M

theorem held_before (i : Fin (q+1)) (h : i.val ≤ s.val) : held s M i = 1 := by
  rw [held,cut_lone_before s M i h,kernel_one]

theorem held_step (i : Fin q) (x y : Tape k (i.val+1)) :
    held s M i.succ x y =
      held s M i.castSucc (Path.drop x) (Path.drop y) *
        lone s M i (x (Fin.last _)) (y (Fin.last _)) := by
  change (∏ j : Fin (i.val+1), cut (lone s M) i.succ j (x j) (y j)) = _
  rw [Fin.prod_univ_castSucc]
  rfl

theorem held_next (x y : Tape k (s.val+1)) :
    held s M s.succ x y =
      (1 : CMatrix (Tape k s.val)) (Path.drop x) (Path.drop y) *
        M (x (Fin.last _)) (y (Fin.last _)) := by
  rw [held_step,held_before _ _ _ le_rfl,lone,update_self]

theorem held_after (i : Fin q) (h : s ≠ i) (x y : Tape k (i.val+1)) :
    held s M i.succ x y =
      held s M i.castSucc (Path.drop x) (Path.drop y) *
        (1 : CMatrix (Release k)) (x (Fin.last _)) (y (Fin.last _)) := by
  rw [held_step,lone,update_of_ne h.symm]

theorem tape_one {n : ℕ} (x y : Tape k (n+1)) :
    (1 : CMatrix (Tape k (n+1))) x y =
      (1 : CMatrix (Tape k n)) (Path.drop x) (Path.drop y) *
        (1 : CMatrix (Release k)) (x (Fin.last _)) (y (Fin.last _)) := by
  have h (j : ℕ) : kernel (fun _ : Fin j => (1 : CMatrix (Release k))) =
      (1 : CMatrix (Tape k j)) := kernel_one
  rw [← h (n+1),← h n]
  change (∏ i, (1 : CMatrix (Release k)) (x i) (y i)) = _
  rw [Fin.prod_univ_castSucc]
  rfl

end Transcript

end QuantumSwitch.Accuracy.Optimal.Precision
