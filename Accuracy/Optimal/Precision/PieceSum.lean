import Accuracy.Optimal.Precision.Pieces

/-! # Summing matrix units in one of the two directions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared

theorem strip_sumX {I : Type} (D : Finset I)
    (c e : Bit) (X : I → CMatrix (Fin k)) (Y : CMatrix (Fin k)) :
    (∑ i ∈ D, stripCell c e (X i) Y) = stripCell c e (∑ i ∈ D, X i) Y := by
  ext (x|x) (y|y) <;>
    simp only [Matrix.sum_apply,stripCell,expose,move,Matrix.of_apply,Matrix.kroneckerMap_apply,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_mul]

theorem strip_sumY {I : Type} (D : Finset I)
    (c e : Bit) (X : CMatrix (Fin k)) (Y : I → CMatrix (Fin k)) :
    (∑ i ∈ D, stripCell c e X (Y i)) = stripCell c e X (∑ i ∈ D, Y i) := by
  ext (x|x) (y|y) <;>
    simp only [Matrix.sum_apply,stripCell,expose,move,Matrix.of_apply,Matrix.kroneckerMap_apply,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.mul_sum]

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (onA : Bool) (X Y : CMatrix (Fin k))

theorem sumX :
    (∑ x : Fin k, S.piece C a onA s c e (columnUnit (x,x)) Y Z) =
      S.piece C a onA s c e 1 Y Z := by
  simp only [piece,tile,board_sum,SiteOp.sum,strip_sumX,col_diag]

theorem sumY :
    (∑ y : Fin k, S.piece C a onA s c e X (columnUnit (y,y)) Z) =
      S.piece C a onA s c e X 1 Z := by
  simp only [piece,tile,board_sum,SiteOp.sum,strip_sumY,col_diag]

def grpREF (onA : Bool) (s : Fin q) (e : Bit) (X : CMatrix (Fin k)) :=
  ∑ y, ∑ z, S.piece C a onA s e e X (columnUnit (y,z)) (columnUnit (y,z))

def grpLine (onA : Bool) (s : Fin q) (e b : Bit) (y z : Fin k) :=
  if b = 0 then S.piece C a onA s e e (columnUnit (y,z)) 1 1
  else S.piece C a onA s e e 1 (columnUnit (y,z)) 1

theorem grpREF_sum :
    (∑ x : Fin k, S.grpREF C a onA s e (columnUnit (x,x))) =
      S.grpREF C a onA s e 1 := by
  unfold grpREF
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp only [sumX]

theorem grpLine_sum (b : Bit) (y z : Fin k) :
    S.panel C a onA b s y z = ∑ g, S.grpLine C a onA s g b y z := by
  by_cases hb : b = 0
  · subst b
    simp only [grpLine,ite_true,panel_left]
  · have hb' : b = 1 := (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ hb
    subst b
    simp only [grpLine,ite_eq_right hb,panel_right]

theorem grpLine_adj (b : Bit) (y z : Fin k) :
    (S.grpLine C a onA s e b y z)ᴴ = S.grpLine C a onA s e b z y := by
  by_cases h : b = 0 <;>
    simp only [grpLine,h,ite_true,ite_false,piece_adj,col_adj,Matrix.conjTranspose_one]

theorem grpLine_cross (b : Bit) (x y z : Fin k) :
    (S.grpLine C a onA s e b x y)ᴴ * S.grpLine C a onA s e b x z =
      S.grpLine C a onA s e b y z := by
  rw [grpLine_adj]
  by_cases h : b = 0 <;> simp only [grpLine,h,ite_true,ite_false,piece_mul,Matrix.one_mul,col_mul]

theorem grpRef_cross (x y z : Fin k) :
    (S.piece C a onA s e e 1 (columnUnit (x,y)) (columnUnit (x,y)))ᴴ *
      S.piece C a onA s e e 1 (columnUnit (x,z)) (columnUnit (x,z)) =
      S.piece C a onA s e e 1 (columnUnit (y,z)) (columnUnit (y,z)) := by
  simp only [piece_adj,piece_mul,col_adj,Matrix.conjTranspose_one,Matrix.one_mul,col_mul,ite_true]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
