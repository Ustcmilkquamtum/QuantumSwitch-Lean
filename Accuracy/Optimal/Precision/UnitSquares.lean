import Accuracy.Optimal.Precision.PieceSum

/-! # The matrix-unit squares of the two coordinates of an A record -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def transfer (s : Fin q) (c e : Bit) (l m : Pair k) (Z : CMatrix (Fin k)) :=
  S.piece C a true s c e (columnUnit l) (columnUnit m) Z

theorem transfer_full :
    S.markA C a c e s l m Z = fee K S.B • S.transfer C a s c e l m Z :=
  S.markA_piece C a c e s l m Z

theorem transfer_double (x y i j b n : Fin k) (U V : CMatrix (Fin k)) :
    (S.transfer C a s c e (x,y) (i,j) U)ᴴ * S.transfer C a s c e (x,y) (b,n) V =
      if i = b then S.piece C a true s e e (columnUnit (y,y)) (columnUnit (j,n)) (Uᴴ*V)
      else 0 := by
  simp only [transfer,piece_adj,piece_mul,col_adj,col_mul,ite_true]
  split <;> simp [piece_zero₂]

theorem transfer_Y (x y i j b n : Fin k) :
    (S.transfer C a s c e (x,y) (i,j) 1)ᴴ * S.transfer C a s c e (x,y) (b,n) 1 =
      if i = b then S.piece C a true s e e (columnUnit (y,y)) (columnUnit (j,n)) 1
      else 0 := by
  rw [transfer_double,Matrix.conjTranspose_one,Matrix.one_mul]

theorem transfer_ref (x y i j b n : Fin k) :
    (S.transfer C a s c e (x,y) (i,j) (columnUnit (i,j)))ᴴ *
      S.transfer C a s c e (x,y) (b,n) (columnUnit (b,n)) =
      if i = b then S.piece C a true s e e (columnUnit (y,y)) (columnUnit (j,n))
        (columnUnit (j,n)) else 0 := by
  rw [transfer_double,col_adj,col_mul]
  split <;> simp

theorem transfer_YY (x y i j : Fin k) :
    (S.transfer C a s c e (x,y) (i,j) 1)ᴴ * S.transfer C a s c e (x,y) (i,j) 1 =
      S.piece C a true s e e (columnUnit (y,y)) (columnUnit (j,j)) 1 := by
  rw [transfer_Y,ite_eq_left rfl]

theorem transfer_fully :
    (∑ l, ∑ m, (S.transfer C a s c e l m 1)ᴴ * S.transfer C a s c e l m 1) =
      (k:ℂ)^2 • S.piece C a true s e e 1 1 1 := by
  simp only [Fintype.sum_prod_type,transfer_YY,sumY,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,← Finset.smul_sum,sumX,
    smul_smul,pow_two]

theorem transfer_YY_total (i j b n : Fin k) :
    (∑ l, (S.transfer C a s c e l (i,j) 1)ᴴ * S.transfer C a s c e l (b,n) 1) =
      if i = b then (k:ℂ) • S.grpLine C a true s e 1 j n else 0 := by
  simp only [Fintype.sum_prod_type,transfer_Y,Finset.sum_ite_irrel,Finset.sum_const_zero,sumX,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,grpLine,
    ite_eq_right (show (1:Bit) ≠ 0 by decide),Nat.cast_smul_eq_nsmul]

theorem transfer_ref_total (i j b n : Fin k) :
    (∑ l, (S.transfer C a s c e l (i,j) (columnUnit (i,j)))ᴴ *
      S.transfer C a s c e l (b,n) (columnUnit (b,n))) =
      if i = b then (k:ℂ) • S.piece C a true s e e 1 (columnUnit (j,n)) (columnUnit (j,n))
      else 0 := by
  simp only [Fintype.sum_prod_type,transfer_ref,Finset.sum_ite_irrel,Finset.sum_const_zero,sumX,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
