import Accuracy.Optimal.Shared.BPrice.Fee

/-! # Acting on the reference index commutes with every suffix -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript PhysicalPlan

def unchanged (T : DoubleTape k K q) (Z : CMatrix (Fin k)) : Propagation T 0 where
  live i _ := referee Z i.val i.val
  mid i _ := referee Z (i.val+1) i.val
  first i _ _ _ _ _ _ := by
    ext x y
    simp only [referee,grow_entry,snocA,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,tape_one]
    ring!
  second i _ _ _ _ _ _ := by
    ext x y
    simp only [referee,grow_entry,snocB,Equiv.coe_fn_mk,Matrix.kroneckerMap_apply,
      Fin.val_succ,tape_one]
    ring!

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def refOp (m : Pair k) := S.board C a false 1 (columnUnit m)

theorem ref_local (F : Frames k K) :
    (S.law C a F).filtration.Local 0 (refOp S C a m) := by
  let L := S.staged C a
  have hr : refOp S C a m = L.realize (unchanged L.tapes (columnUnit m)) := by
    rw [refOp,Setting.boardB,L.right_shown]
    rfl
  rw [hr]
  exact L.realize_local _ S.G S.O F (Nat.zero_le _)

theorem ref_mul :
    S.atomB C a c e s l m * refOp S C a m = S.markB C a c e s l m (columnUnit m) := by
  rw [refOp,Setting.boardB,Setting.atomB,Setting.markB,Setting.markB,attach_mul,Matrix.one_mul]
  have he : (S.staged C a).rightTape (fun _ => 1) = 1 := by
    rw [rightTape,control_id]
    have hh : Iso.perm (1 : CMatrix (Tape k q × C.env × (S.staged C a).tapes.End))
        (S.staged C a).unroll (S.staged C a).unroll = 1 :=
      Matrix.submatrix_one_equiv _
    rw [hh,Matrix.one_kronecker_one]
  rw [he,Matrix.mul_one]

theorem ref_total :
    (∑ m : Pair k, (refOp S C a m)ᴴ * refOp S C a m) = (k:ℂ) • 1 := by
  have hh : (∑ j : Fin k, refOp S C a (j,j)) = 1 := by
    unfold refOp
    rw [← S.board_id C a false]
    simp only [Setting.board,← map_sum]
    congr 1
    ext x y
    simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,← Finset.mul_sum]
    simpa only [Matrix.sum_apply] using congrArg (fun X : CMatrix (Fin k) => (1 : CMatrix (Tape k q)) x.1 y.1 *
      X x.2 y.2) (col_diag k)
  simp only [Fintype.sum_prod_type,refOp,Setting.board_adj,Setting.board_mul,
    Matrix.conjTranspose_one,Matrix.one_mul,col_adj,col_mul,ite_true]
  change (∑ _ : Fin k, ∑ j, refOp S C a (j,j)) = _
  simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]

variable (v : Pair k → S.Evidence C a → ℂ)

def refLift (l m : Pair k) := refOp S C a m *ᵥ v l

theorem refLift_past (F : Frames k K)
    (hv : ∀ l, (S.law C a F).filtration.Past (atB s) (v l)) (l m : Pair k) :
    (S.law C a F).filtration.Past (atB s) (refLift S C a v l m) :=
  (ref_local S C a m F).past (Nat.zero_le _) (hv l)

theorem refLift_weight :
    (∑ l, ∑ m, weight (refLift S C a v l m)) = k * ∑ l, weight (v l) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [refLift,weight_form,← testReal_sum,ref_total]
  rw [testReal,Matrix.smul_mulVec,
    Matrix.one_mulVec,overlap_smul_right,overlap_self]
  simp

theorem refLift_sum :
    (∑ l, S.rowB C a c e s l *ᵥ v l) =
      (k:ℂ)⁻¹ • ∑ l, ∑ m, S.atomB C a c e s l m *ᵥ refLift S C a v l m := by
  simp only [Setting.rowB,Matrix.smul_mulVec,Matrix.sum_mulVec,← Finset.smul_sum,
    refLift,Matrix.mulVec_mulVec,ref_mul]

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
