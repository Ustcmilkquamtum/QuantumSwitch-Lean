import QuantumSwitch.Stinespring.JointTest
import QuantumSwitch.Channels.Append
import QuantumSwitch.Channels.WireMaps

/-!
# Predicate measurement followed by a reversed change of basis

The measured predicate is diagonal on the answer register and acts as
the identity on the private register. The selected state retains every
matrix element inside the selected subspace. Undoing the unitary transports
this projection back to the original basis.
-/

namespace QuantumSwitch.Projection

open QIT Matrix Wires
open scoped Kronecker

noncomputable section

variable {Z H : Type} [Fintype Z] [DecidableEq Z] [Fintype H] [DecidableEq H]
  (f : Z → Prop) [DecidablePred f]

def test (H : Type) [DecidableEq H] : CMatrix (Z × H) :=
  Matrix.diagonal fun p => if f p.1 then 1 else 0

omit [Fintype H] in
theorem test_eq :
    test f H =
      (∑ z ∈ Finset.univ.filter f, Matrix.single z z (1 : ℂ)) ⊗ₖ (1 : CMatrix H) := by
  ext ⟨z,h⟩ ⟨w,k⟩
  by_cases e : z = w <;> by_cases a : h = k <;>
    simp [test, Matrix.single_apply, ite_and,
      Matrix.sum_apply, e, a, eq_comm]

omit [Fintype Z] [Fintype H] in
theorem test_adjoint : (test f H)ᴴ = test f H := by
  rw [test, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  by_cases hp : f p.1 <;> simp [hp]

theorem select_entry (X : CMatrix (Z × H)) (p q : Z × H) :
    (test f H * X * test f H) p q =
      if f p.1 ∧ f q.1 then X p q else 0 := by
  rw [test, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hp : f p.1 <;> by_cases hq : f q.1 <;> simp [hp,hq]

theorem test_square : test f H * test f H = test f H := by
  rw [test, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  by_cases hp : f p.1 <;> simp [hp]

variable (U : Matrix.unitaryGroup (Z × H) ℂ)

def selected := U.valᴴ * test f H * U.val

theorem selected_adjoint : (selected f U)ᴴ = selected f U := by
  rw [selected, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, test_adjoint,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem selected_square : selected f U * selected f U = selected f U := by
  have he : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  rw [selected, Matrix.mul_assoc, ← Matrix.mul_assoc U.val, ← Matrix.mul_assoc U.val, he,
    Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U.valᴴ, test_square]

/-- Conditional state before normalization. -/
theorem reverse (X : CMatrix (Z × H)) :
    U.valᴴ * (test f H * (U.val * X * U.valᴴ) * test f H) * U.val =
      selected f U * X * selected f U := by
  simp only [selected, Matrix.mul_assoc]

end

end QuantumSwitch.Projection
