import QuantumSwitch.Stinespring.Applications.Learning.Rank
import QuantumSwitch.Stinespring.Applications.Petz.Adjoint

/-!
# The reference input of the recovery example

One factor is reset to a known basis state. The other is maximally mixed
and is therefore fixed by the unknown auxiliary unitary. We keep its
dimension arbitrary until the two-qubit-label witness at the end.
-/

namespace QuantumSwitch.Petz

open QIT Matrix Wires Learning
open scoped MatrixOrder ComplexOrder Kronecker

noncomputable section

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

def basis (x : T) : State T where
  matrix := Matrix.single x x 1
  pos := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.single x x (1 : ℂ))
    simpa using h
  trace_eq_one := Matrix.trace_single_eq_same _ _

theorem basis_matrix (x : T) : (basis x).matrix = Matrix.single x x 1 := rfl

theorem basis_sandwich (x : T) (F : CMatrix T) :
    (basis x).matrix * F * (basis x).matrix = F x x • (basis x).matrix := by
  rw [basis_matrix]
  ext i j
  by_cases hi : x = i <;> by_cases hj : x = j <;>
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, hi, hj, eq_comm]

theorem basis_root (x : T) : psdSqrt (basis x).matrix = (basis x).matrix := by
  apply CFC.sqrt_unique
  · simp [basis_matrix]
  exact (basis x).pos.nonneg

def conjugate (U : ReferenceIsometry H H) (Y : CMatrix H) := U.matrix * Y * U.matrixᴴ

theorem unitary_map (U : ReferenceIsometry H H) (Y : CMatrix H) :
    (Learning.unitary U).map Y = conjugate U Y :=
  MatrixMap.ofReferenceIsometry_apply U Y

theorem unitary_left (U : ReferenceIsometry H H) : U.matrix * U.matrixᴴ = 1 :=
  mul_eq_one_comm.mp U.isometry

variable [Nonempty H]

def reference (x : T) (H : Type) [Fintype H] [DecidableEq H] [Nonempty H] :=
  (basis x).prod (State.maximallyMixed H)

def output (x : T) (N : Channel T T) (U : ReferenceIsometry H H) :=
  (N.prod (Learning.unitary U)).applyState (reference x H)

theorem unitary_uniform (U : ReferenceIsometry H H) :
    (Learning.unitary U).map (State.maximallyMixed H).matrix = (State.maximallyMixed H).matrix := by
  rw [unitary_map, conjugate, State.maximallyMixed_matrix, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, unitary_left]

theorem output_matrix (x : T) (N : Channel T T) (U : ReferenceIsometry H H) :
    (output x N U).matrix =
      (N.applyState (basis x)).matrix ⊗ₖ (State.maximallyMixed H).matrix := by
  change (N.prod (Learning.unitary U)).map
    (Matrix.kronecker (basis x).matrix (State.maximallyMixed H).matrix) = _
  rw [prod_map, unitary_uniform]
  rfl

theorem reference_root (x : T) :
    (reference x H).sqrtMatrix =
      (basis x).matrix ⊗ₖ (State.maximallyMixed H).sqrtMatrix := by
  change psdSqrt ((basis x).matrix ⊗ₖ (State.maximallyMixed H).matrix) = _
  have he : psdSqrt ((basis x).matrix ⊗ₖ (State.maximallyMixed H).matrix) =
      psdSqrt (basis x).matrix ⊗ₖ psdSqrt (State.maximallyMixed H).matrix := by
    simp only [psdSqrt, CFC.sqrt_eq_rpow]
    exact cMatrix_rpow_kronecker_nonneg (basis x).pos (State.maximallyMixed H).pos
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [he, basis_root]
  rfl

theorem uniform_sandwich (Y : CMatrix H) :
    (State.maximallyMixed H).sqrtMatrix * Y * (State.maximallyMixed H).sqrtMatrix =
      (State.maximallyMixed H).matrix * Y := by
  have he : (State.maximallyMixed H).sqrtMatrix * Y =
      Y * (State.maximallyMixed H).sqrtMatrix := by
    rw [State.maximallyMixed_sqrtMatrix, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc]
  exact congrArg (· * Y) (psdSqrt_mul_self_of_posSemidef (State.maximallyMixed H).pos)

theorem weighted_input (x : T) (F : CMatrix T) (Y : CMatrix H) :
    (reference x H).sqrtMatrix * (F ⊗ₖ Y) * (reference x H).sqrtMatrix =
      F x x • ((basis x).matrix ⊗ₖ ((State.maximallyMixed H).matrix * Y)) := by
  rw [reference_root, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    uniform_sandwich, basis_sandwich, Matrix.smul_kronecker]

theorem weighted_output (x : T) (N : Channel T T) (U : ReferenceIsometry H H)
    (F : CMatrix T) (Y : CMatrix H) :
    (N.prod (Learning.unitary U)).map
      ((reference x H).sqrtMatrix * (F ⊗ₖ Y) * (reference x H).sqrtMatrix) =
        F x x • ((output x N U).matrix * ((1 : CMatrix T) ⊗ₖ conjugate U Y)) := by
  rw [weighted_input, map_smul, output_matrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have he : (Learning.unitary U).map ((State.maximallyMixed H).matrix * Y) =
      (State.maximallyMixed H).matrix * conjugate U Y := by
    rw [State.maximallyMixed_matrix, Matrix.smul_mul, Matrix.one_mul, map_smul,
      unitary_map, Matrix.smul_mul, Matrix.one_mul]
  exact congrArg (F x x • ·) ((prod_map N (Learning.unitary U) _ _).trans
    (congrArg (Matrix.kronecker (N.map (basis x).matrix)) he))

end

end QuantumSwitch.Petz
