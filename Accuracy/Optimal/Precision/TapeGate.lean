import Accuracy.Optimal.Precision.TapePrefix

/-!
# A one-site matrix on a two-tape transcript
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

variable {q : ℕ} (s : Fin q) (M : CMatrix (Release k)) (Z : CMatrix (Fin k))

def focusA (i j : Fin (q+1)) : CMatrix (Transcript k i.val j.val) :=
  held s M i ⊗ₖ ((1 : CMatrix (Tape k j.val)) ⊗ₖ Z)

def focusB (i j : Fin (q+1)) : CMatrix (Transcript k i.val j.val) :=
  (1 : CMatrix (Tape k i.val)) ⊗ₖ (held s M j ⊗ₖ Z)

theorem focusA_A (i : Fin q) (j : Fin (q+1)) (h : s ≠ i) :
    focusA s M Z i.succ j =
      grow (snocA k i.val j.val) (focusA s M Z i.castSucc j) := by
  ext x y
  simp only [focusA,grow_entry,snocA,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
    held_after s M i h]
  ring!

theorem focusA_B (i : Fin (q+1)) (j : Fin q) :
    focusA s M Z i j.succ =
      grow (snocB k i.val j.val) (focusA s M Z i j.castSucc) := by
  ext x y
  simp only [focusA,grow_entry,snocB,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
    Fin.val_succ,tape_one]
  ring!

theorem focusB_A (i : Fin q) (j : Fin (q+1)) :
    focusB s M Z i.succ j =
      grow (snocA k i.val j.val) (focusB s M Z i.castSucc j) := by
  ext x y
  simp only [focusB,grow_entry,snocA,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
    Fin.val_succ,tape_one]
  ring!

theorem focusB_B (i : Fin (q+1)) (j : Fin q) (h : s ≠ j) :
    focusB s M Z i j.succ =
      grow (snocB k i.val j.val) (focusB s M Z i j.castSucc) := by
  ext x y
  simp only [focusB,grow_entry,snocB,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
    held_after s M j h]
  ring!

theorem focusA_last :
    focusA s M Z (Fin.last q) (Fin.last q) =
      atSite s M ⊗ₖ ((1 : CMatrix (Tape k q)) ⊗ₖ Z) := by
  rw [focusA,held_last]

theorem focusB_last :
    focusB s M Z (Fin.last q) (Fin.last q) =
      (1 : CMatrix (Tape k q)) ⊗ₖ (atSite s M ⊗ₖ Z) := by
  rw [focusB,held_last]

end Transcript

end QuantumSwitch.Accuracy.Optimal.Precision
