import Accuracy.Optimal.Precision.PadMeasure

/-! # Lifting the memory bound to the two physical tapes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

abbrev Side := WireOut k K × (C.env × (S.staged C a).tapes.End) × Fin k

def showB : S.Rest C a ≃ Tape k q × S.Side C a where
  toFun u :=
    let x := (S.staged C a).unroll (u.2.1,u.2.2.1)
    (x.1,u.1,x.2,u.2.2.2)
  invFun u :=
    let x := (S.staged C a).unroll.symm (u.1,u.2.2.1)
    (u.2.1,x.1,x.2,u.2.2.2)
  left_inv u := by simp
  right_inv u := by simp

def arrange (x : Fin k × S.Evidence C a) : Fin k × S.Rest C a × Tape k q :=
  (x.1,(S.dropTape C a x.2).2,(S.dropTape C a x.2).1)

def addTape (M : CMatrix (Fin k × S.Rest C a)) : CMatrix (Fin k × S.Evidence C a) :=
  (join3 M (1 : CMatrix (Tape k q))).submatrix (S.arrange C a) (S.arrange C a)

theorem addTape_mono {M N : CMatrix (Fin k × S.Rest C a)} (h : M ≤ N) :
    S.addTape C a M ≤ S.addTape C a N :=
  Matrix.le_iff.mpr ((Matrix.le_iff.mp (join3_mono h
    (zero_le_one : (0:CMatrix (Tape k q)) ≤ 1))).submatrix _)

theorem addTape_B (b : Bit) (t : Fin q) (y z : Fin k) (u v : S.Evidence C a) :
    S.addTape C a (Blank.test (S.showB C a) b t) (y,u) (z,v) = S.Bline C a b t y z u v := by
  simp only [addTape,Matrix.submatrix_apply,join3_entry,Blank.test,arrange,dropTape,
    Equiv.coe_fn_mk,Prod.map,id_eq,showB,Blank.slot,Matrix.of_apply,Bline,
    PhysicalPlan.attach,PhysicalPlan.rightTape,Iso.perm,Transcript.control_entry,
    Matrix.kroneckerMap_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> first | simp_all only [mul_one,one_mul,zero_mul,mul_zero] <;> grind

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
