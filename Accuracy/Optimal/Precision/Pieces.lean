import Accuracy.Optimal.Precision.Boards

/-! # Matrix units on one released group and the reference -/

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

def stripCell (c e : Bit) (X Y : CMatrix (Fin k)) :=
  expose (move c e (X ⊗ₖ Y))

theorem transfer_mul (c d e : Bit) (X Y : CMatrix (Pair k)) :
    move c d X * move d e Y = move c e (X*Y) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [move,Matrix.mul_apply,Fintype.sum_prod_type,ite_and,ite_mul,mul_ite,
    Finset.sum_ite_irrel]
  split_ifs <;> simp_all

theorem strip_mul (c d e : Bit) (X Y U V : CMatrix (Fin k)) :
    stripCell c d X Y * stripCell d e U V = stripCell c e (X*U) (Y*V) := by
  rw [stripCell,stripCell,expose_mul,transfer_mul,← Matrix.mul_kronecker_mul]
  rfl

theorem strip_adj (c e : Bit) (X Y : CMatrix (Fin k)) :
    (stripCell c e X Y)ᴴ = stripCell e c Xᴴ Yᴴ := by
  rw [stripCell,expose_star,move_adjoint,Matrix.conjTranspose_kronecker]
  rfl

theorem strip_sum (X Y : CMatrix (Fin k)) :
    (∑ c, stripCell c c X Y) = expose (groups (fun _ => X ⊗ₖ Y)) := by
  ext (_|⟨c,i⟩) (_|⟨d,j⟩) <;> simp [stripCell,expose,move,groups,ite_and]
  fin_cases c <;> fin_cases d <;> simp

theorem col_mul (x y z w : Fin k) :
    columnUnit (x,y) * columnUnit (z,w) =
      if y = z then columnUnit (x,w) else 0 := by
  ext i j
  simp [columnUnit,unitEntry,Matrix.mul_apply,ite_and,mul_ite]
  split_ifs <;> simp_all

theorem col_diag (k : ℕ) :
    (∑ x : Fin k, columnUnit (x,x)) = 1 := by
  ext i j
  simp [Matrix.sum_apply,columnUnit,unitEntry,Matrix.one_apply,ite_and]

theorem col_adj (x y : Fin k) :
    (columnUnit (x,y))ᴴ = columnUnit (y,x) :=
  unit_adjoint _

theorem strip_a (K : ℕ) (B : ℝ) (c e : Bit) (l m : Pair k) :
    aUnit K B c e l m = fee K B • stripCell c e (columnUnit l) (columnUnit m) := by
  rw [aUnit,aProbe,twin_unit,stripCell]
  ext (x|x) (y|y) <;> simp [expose]

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (onA : Bool) (d : Bit) (X Y T U V W : CMatrix (Fin k))

def piece (onA : Bool) (s : Fin q) (c e : Bit) (X Y Z : CMatrix (Fin k)) :=
  S.tile C a onA s (stripCell c e X Y) Z

theorem piece_mul :
    S.piece C a onA s c d X Y Z * S.piece C a onA s d e U V W =
      S.piece C a onA s c e (X*U) (Y*V) (Z*W) := by
  rw [piece,piece,tile,tile,board_mul,SiteOp.mul,strip_mul]
  rfl

theorem piece_adj :
    (S.piece C a onA s c e X Y Z)ᴴ = S.piece C a onA s e c Xᴴ Yᴴ Zᴴ := by
  rw [piece,tile,board_adj,ColumnSite.site_adjoint,strip_adj]
  rfl

theorem piece_zero₁ : S.piece C a onA s c e 0 Y Z = 0 := by
  have he : stripCell c e 0 Y = 0 := by
    ext (x|x) (y|y) <;> simp [stripCell,expose,move]
  rw [piece,tile,he,ColumnSite.site_zero,board_zero]

theorem piece_zero₂ : S.piece C a onA s c e X 0 Z = 0 := by
  have he : stripCell c e X 0 = 0 := by
    ext (x|x) (y|y) <;> simp [stripCell,expose,move]
  rw [piece,tile,he,ColumnSite.site_zero,board_zero]

theorem piece_zero₃ : S.piece C a onA s c e X Y 0 = 0 :=
  S.board_zero_right C a onA _

theorem markA_piece :
    S.markA C a c e s l m Z =
      fee K S.B • S.piece C a true s c e (columnUnit l) (columnUnit m) Z := by
  change attach C (S.campaign a) (leftTape C (S.campaign a)
    (atSite s (aUnit K S.B c e l m))) Z = _
  rw [← S.boardA C a Z,strip_a,SiteOp.scalar,board_scale]
  rfl

theorem panel_left (y z : Fin k) :
    S.panel C a onA 0 s y z = ∑ g, S.piece C a onA s g g (columnUnit (y,z)) 1 1 := by
  simp only [panel,piece,tile,board_sum,SiteOp.sum,strip_sum,EX,ite_true]

theorem panel_right (y z : Fin k) :
    S.panel C a onA 1 s y z = ∑ g, S.piece C a onA s g g 1 (columnUnit (y,z)) 1 := by
  simp only [panel,piece,tile,board_sum,SiteOp.sum,strip_sum,EX,
    ite_eq_right (show (1:Bit) ≠ 0 by decide)]

theorem rPanel_groups :
    S.rPanel C a onA s = ∑ g, ∑ y, ∑ z,
      S.piece C a onA s g g 1 (columnUnit (y,z)) (columnUnit (y,z)) := by
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  simp only [piece,tile,board_sum,SiteOp.sum,strip_sum,EX,
    ite_eq_right (show (1:Bit) ≠ 0 by decide)]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
