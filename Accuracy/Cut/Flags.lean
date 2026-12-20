import Accuracy.Cut.Ideal
import Accuracy.Cut.Effect

/-!
# Binary flag channels and their single-outcome suboperations
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T R : Type} [Fintype T] [DecidableEq T] [Fintype R] [DecidableEq R]

def flag (u : T) : CMatrix T := Matrix.single u u 1

theorem flag_trace (u : T) : (flag u).trace = 1 := Matrix.trace_single_eq_same _ _

theorem flag_good (u : T) : Good (flag u) :=
  good_projection (by simp [flag,Matrix.conjTranspose_single]) (by simp [flag])

theorem flag_off {u v : T} (h : u ≠ v) : flag v * flag u = 0 := by
  ext x y
  simp [flag,Matrix.single_apply, Matrix.mul_apply,mul_ite,ite_and,h.symm]

theorem flag_same (u : T) : flag u * flag u = flag u := by simp [flag]

def outcome (u : T) (E : CMatrix T) : MatrixMap T T where
  toFun X := (E * X).trace • flag u
  map_add' X Y := by rw [Matrix.mul_add,Matrix.trace_add,add_smul]
  map_smul' z X := by simp [smul_smul]

theorem outcome_apply (u : T) (E X : CMatrix T) :
    outcome u E X = (E * X).trace • flag u := rfl

theorem outcome_choi (u : T) (E : CMatrix T) :
    MatrixMap.choi (outcome u E) = Eᵀ ⊗ₖ flag u := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [MatrixMap.choi,outcome_apply,Matrix.trace_mul_single]

theorem outcome_cp (u : T) {E : CMatrix T} (h : 0 ≤ E) :
    MatrixMap.IsCompletelyPositive (outcome u E) := by
  rw [MatrixMap.IsCompletelyPositive,outcome_choi]
  exact h.posSemidef.transpose.kronecker (flag_good _).1.posSemidef

theorem outcome_add (u : T) (E F : CMatrix T) :
    outcome u (E+F) = outcome u E + outcome u F := by
  apply LinearMap.ext
  intro X
  simp [outcome_apply,Matrix.add_mul,add_smul]

theorem outcome_trace (u : T) (E X : CMatrix T) :
    (outcome u E X).trace = (E * X).trace := by simp [outcome_apply,flag_trace]

theorem cp_add {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {F G : MatrixMap X Y} (h : MatrixMap.IsCompletelyPositive F)
    (g : MatrixMap.IsCompletelyPositive G) : MatrixMap.IsCompletelyPositive (F+G) := by
  have he : MatrixMap.choi (F+G) = MatrixMap.choi F + MatrixMap.choi G := by ext; rfl
  rw [MatrixMap.IsCompletelyPositive,he]
  exact Matrix.PosSemidef.add h g

def binary (u v : T) (E : CMatrix T) (h : Good E) : Channel T T where
  map := outcome v E + outcome u (1-E)
  completelyPositive := cp_add (outcome_cp _ h.1) (outcome_cp _ h.compl.1)
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (cp_add (outcome_cp _ h.1) (outcome_cp _ h.compl.1))
  tracePreserving := by
    intro X
    rw [LinearMap.add_apply, Matrix.trace_add,outcome_trace,outcome_trace,
      ← Matrix.trace_add, ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]

def certain (u : T) : Channel T T where
  map := outcome u 1
  completelyPositive := outcome_cp _ zero_le_one
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _ (outcome_cp _ zero_le_one)
  tracePreserving := by intro X; rw [outcome_trace, Matrix.one_mul]

theorem certain_eq (u : T) (E : CMatrix T) (h : Good E) :
    (certain u).map = (binary u u E h).map := by
  change outcome u 1 = outcome u E + outcome u (1-E)
  rw [← outcome_add,add_sub_cancel]

theorem binary_hit {u v : T} (hne : u ≠ v) (E : CMatrix T) (h : Good E) (X : CMatrix T) :
    (flag v * (binary u v E h).map X).trace = (E * X).trace := by
  change (flag v * (outcome v E X + outcome u (1-E) X)).trace = _
  rw [outcome_apply,outcome_apply,Matrix.mul_add, Matrix.mul_smul,Matrix.mul_smul,
    flag_same,flag_off hne,smul_zero,add_zero,Matrix.trace_smul,flag_trace,smul_eq_mul,mul_one]

theorem certain_hit (u : T) (F X : CMatrix T) (h : F * flag u = 0) :
    (F * (certain u).map X).trace = 0 := by
  change (F * outcome u 1 X).trace = _
  rw [outcome_apply,Matrix.mul_smul,h,smul_zero,Matrix.trace_zero]

end QuantumSwitch.Accuracy.Cut
