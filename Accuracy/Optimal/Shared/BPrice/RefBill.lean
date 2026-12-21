import Accuracy.Optimal.Shared.BPrice.Ref

/-! # Converting a test on a block index to a test on the reference -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem ref_cross (b : Bit) (y z i j n : Fin k) :
    (refOp S C a (i,j))ᴴ * S.Bline C a b s y z * refOp S C a (i,n) =
      S.tile C a false s (EX b y z) (columnUnit (j,n)) := by
  simp only [Setting.panel_B,Setting.panel,Setting.tile,refOp,Setting.board_adj,
    Setting.board_mul,col_adj,col_mul,Matrix.conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one,ite_true]

theorem ref_cross_total (b : Bit) (y z : Fin k) :
    (∑ m, (refOp S C a m)ᴴ * S.Bline C a b s y z * refOp S C a m) =
      (k:ℂ) • S.Bline C a b s y z := by
  have he (m : Pair k) : (refOp S C a m)ᴴ * S.Bline C a b s y z * refOp S C a m =
      S.Bline C a b s y z * ((refOp S C a m)ᴴ * refOp S C a m) := by
    simp only [Setting.panel_B,Setting.panel,Setting.tile,refOp,Setting.board_adj,
      Setting.board_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  simp only [he,← Matrix.mul_sum,ref_total,Matrix.mul_smul,Matrix.mul_one]

theorem ref_x (u : Fin k → S.Evidence C a → ℂ) :
    (∑ m, testLine (S.Bline C a 0 s) (fun y => refOp S C a m *ᵥ u y)) =
      k * testLine (S.Bline C a 0 s) u := by
  unfold testLine
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [overlap_apply,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
    ← Complex.re_sum,← overlap_sum_right,← Matrix.sum_mulVec,ref_cross_total,
    Matrix.smul_mulVec,overlap_smul_right]
  simp

theorem ref_y (u : S.Evidence C a → ℂ) :
    testPair (S.Bline C a 1 s) (fun m => refOp S C a m *ᵥ u) =
      k * testReal (S.refB C a s) u := by
  simp only [testPair,testLine,overlap_apply,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
    ref_cross,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Setting.rPanel_B,Setting.rPanel,testReal,Matrix.sum_mulVec,overlap_sum_right,
    Complex.re_sum]

theorem ref_bill (v : Pair k → S.Evidence C a → ℂ) :
    S.columnBill C a s (refLift S C a v) = k * S.sideBill C a s v := by
  rw [Setting.columnBill,Setting.sideBill,Setting.atX,Setting.atRef,mul_add]
  congr 1
  · simp only [Setting.atX,testPair,refLift]
    rw [Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => ref_x S C a s _
  rw [testRef,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => ref_y S C a s (v l)

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
