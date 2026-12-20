import QuantumSwitch.Stinespring.Applications.Petz.Support

/-!
# Explicit Petz recovery on the specified support

Trace duality evaluates the Petz formula on every product matrix unit.
The unknown unitary appears reversed. When it is self-adjoint, this is
precisely its available forward action on the retained subsystem.
-/

namespace QuantumSwitch.Petz

open QIT Matrix
open scoped Kronecker

noncomputable section

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

def recovery (σ : State T) (A : Channel T T) (X : CMatrix T) : CMatrix T :=
  σ.sqrtMatrix *
    adjoint A (inverse (A.applyState σ) * X * inverse (A.applyState σ)) * σ.sqrtMatrix

theorem recovery_test (σ : State T) (A : Channel T T) (X F : CMatrix T) :
    (F * recovery σ A X).trace =
      (A.map (σ.sqrtMatrix * F * σ.sqrtMatrix) *
        (inverse (A.applyState σ) * X * inverse (A.applyState σ))).trace := by
  rw [recovery, trace_sandwich, ← duality]

omit [DecidableEq T] [DecidableEq H] in
theorem tensor_ext {X Y : CMatrix (T × H)}
    (h : ∀ (F : CMatrix T) (G : CMatrix H),
      ((F ⊗ₖ G) * X).trace = ((F ⊗ₖ G) * Y).trace) : X = Y := by
  classical
  ext ⟨x,i⟩ ⟨y,j⟩
  have he := h (Matrix.single y x 1) (Matrix.single j i 1)
  change (Matrix.kronecker _ _ * X).trace = (Matrix.kronecker _ _ * Y).trace at he
  rw [← single_prod_eq_kronecker_single, Matrix.trace_single_mul,
    Matrix.trace_single_mul, one_smul, one_smul] at he
  exact he

omit [DecidableEq H] in
theorem reset_test (x : T) (F : CMatrix T) (Y Z : CMatrix H) :
    ((F ⊗ₖ Y) * ((basis x).matrix ⊗ₖ Z)).trace = F x x * (Y * Z).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_mul_comm F,
    basis_matrix, Matrix.trace_single_mul, one_smul]

theorem reverse_test (x : T) (U : ReferenceIsometry H H) (F : CMatrix T)
    (Y : CMatrix H) (X : CMatrix (T × H)) :
    ((F ⊗ₖ Y) * ((basis x).matrix ⊗ₖ (U.matrixᴴ * partialTraceA X * U.matrix))).trace =
      F x x * (conjugate U Y * partialTraceA X).trace := by
  rw [reset_test, ← Matrix.mul_assoc Y, Matrix.trace_mul_cycle]
  simp only [conjugate, Matrix.mul_assoc]

variable [Nonempty H]

theorem recovery_eq (x : T) (N : Channel T T) (U : ReferenceIsometry H H)
    {X : CMatrix (T × H)} (hX : supported (N.applyState (basis x)) X) :
    recovery (reference x H) (N.prod (Learning.unitary U)) X =
      (basis x).matrix ⊗ₖ (U.matrixᴴ * partialTraceA X * U.matrix) := by
  apply tensor_ext
  intro F Y
  rw [reverse_test, recovery_test, weighted_output, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  have hs := support_output x N U hX
  have hc := commute_output x N U (conjugate U Y)
  exact congrArg (F x x * ·) ((cancel _ _ _ hs hc).trans
    (trace_kronecker_one_mul_eq_trace_mul_partialTraceA X (conjugate U Y)))

theorem recovery_self_adjoint (x : T) (N : Channel T T) (U : ReferenceIsometry H H)
    (hU : U.matrix.IsHermitian) {X : CMatrix (T × H)}
    (hX : supported (N.applyState (basis x)) X) :
    recovery (reference x H) (N.prod (Learning.unitary U)) X =
      (basis x).matrix ⊗ₖ conjugate U (partialTraceA X) := by
  rw [recovery_eq x N U hX, conjugate, hU.eq]

end

end QuantumSwitch.Petz
