import Accuracy.Optimal.Precision.TapeEffects
import Accuracy.Optimal.Precision.DirectionMark
import Accuracy.Optimal.Shared.ColumnSite

/-!
# The physical pair of mark arrays

The A mark is the one paid for by calibration.  The B mark reads the
Y projection in force just before its own release.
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

open Moments Shared Transcript

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d)

abbrev Memory := ∀ s : Fin q, Frozen L.tapes (atB s) (Bank k K)

variable (T : L.Memory) (B : ℝ) (c e : Bit)

def marks : Marks k q (Private C P) where
  left s l m := leftTape C P (atSite s (aUnit K B c e l m))
  right s l m := L.rightTape fun n =>
    atSite s (bProbe ((T s).live (Fin.last q) n).By c e l m)

theorem marks_left : (L.marks T B 0 1).left = P.aMark B C.env := rfl

theorem marks_independent : (L.marks T B c e).Independent :=
  fun _ _ _ _ _ => L.split_commute _ _

theorem marks_flip : (L.marks T B c e).flip = L.marks T B e c := by
  unfold Marks.flip marks
  simp only [leftTape_star,rightTape_star,ColumnSite.site_adjoint,aUnit_star,
    bProbe_star,Prod.swap_swap]

def leftOp (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k)) :
    Propagation L.tapes (atA s + 1) :=
  Frozen.atLeft s (Frozen.constant _ _ (aUnit K B c e l m)) Z

def rightOp (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k)) :
    Propagation L.tapes (atB s + 1) :=
  Frozen.atRight s ((T s).map (fun D => bProbe D.By c e l m)) Z

theorem show_left (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k)) :
    attach C P ((L.marks T B c e).left s l m) Z =
      L.realize (L.leftOp B c e s l m Z) := by
  dsimp only [marks]
  rw [L.left_shown,realize]
  exact congrArg L.showControl (funext fun _ => (focusA_last s (aUnit K B c e l m) Z).symm)

theorem show_right (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k)) :
    attach C P ((L.marks T B c e).right s l m) Z =
      L.realize (L.rightOp T c e s l m Z) := by
  dsimp only [marks]
  rw [L.right_shown,realize]
  exact congrArg L.showControl (funext fun n =>
    (focusB_last s (bProbe ((T s).live (Fin.last q) n).By c e l m) Z).symm)

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
