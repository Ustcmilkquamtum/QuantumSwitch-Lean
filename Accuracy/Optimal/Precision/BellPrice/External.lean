import Accuracy.Optimal.Precision.BellPrice.Spread

/-!
# The B readout excludes the outside reference

The direction may depend on the entire B tape and its decoder.
The reference remains available to the common price on the A tape.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

variable [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

abbrev Outside := Register.of (WireOut k K × (S.campaign a).End × C.env)

def refSplit : S.Rest C a ≃ S.Outside C a × Fin k where
  toFun u := ((u.1,u.2.1,u.2.2.1),u.2.2.2)
  invFun u := (u.1.1,u.1.2.1,u.1.2.2,u.2)
  left_inv _ := rfl
  right_inv _ := rfl

def splitPrice : S.Evidence C a ≃ S.Outside C a × Tape k q × Fin k where
  toFun u := ((u.1,u.2.1.2.1,u.2.1.2.2),u.2.1.1,u.2.2)
  invFun u := (u.1.1,(u.2.1,u.1.2.1,u.1.2.2),u.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Away := WireOut k K × C.env × (S.staged C a).tapes.End

def outsideB : S.Outside C a ≃ Tape k q × S.Away C a where
  toFun u :=
    let x := (S.staged C a).unroll u.2
    (x.1,u.1,x.2)
  invFun u := (u.2.1,(S.staged C a).unroll.symm (u.1,u.2.2))
  left_inv u := by simp
  right_inv u := by simp

theorem outside_test (b : Bit) (t : Fin q) :
    Blank.test (S.showB C a) b t =
      (join3 (Blank.test (S.outsideB C a) b t) (1 : CMatrix (Fin k))).submatrix
        (Readout.withRef (S.refSplit C a)) (Readout.withRef (S.refSplit C a)) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Blank.test,Matrix.submatrix_apply,join3_entry,Readout.withRef,
    showB,outsideB,refSplit,Equiv.coe_fn_mk,Prod.map,id_eq,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> first | simp_all only [mul_one,mul_zero] <;> grind

theorem outside_measure (b : Bit) (T : Finset (Fin q)) :
    ∃ J : Readout k (S.Outside C a),
      ∑ t ∈ T, Blank.test (S.showB C a) b t ≤
        ((k:ℝ)^2 + T.card) • (J.spread (S.refSplit C a)).rays := by
  obtain ⟨J,hJ⟩ := Blank.measure (S.outsideB C a) b T
  have hh := join3_mono hJ (zero_le_one : (0:CMatrix (Fin k)) ≤ 1)
  have h := Matrix.le_iff.mpr ((Matrix.le_iff.mp hh).submatrix
    (Readout.withRef (S.refSplit C a)))
  refine ⟨J,le_trans (le_of_eq ?_) (h.trans_eq ?_)⟩
  · ext u v
    simp only [outside_test,Matrix.sum_apply,Matrix.submatrix_apply,join3_entry,Finset.sum_mul]
  · ext u v
    simp only [Readout.spread_rays,Matrix.smul_apply,Matrix.submatrix_apply,join3_entry,
      smul_mul_assoc]


end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
