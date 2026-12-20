import QuantumSwitch.Gaussian.Linear
import Mathlib.Analysis.Matrix.Order

/-! # Standard rectangular matrices under left and right unitary rotations -/

open MeasureTheory Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I J : Type}

def entries (A : Matrix I J ℂ) : I × J → ℂ := fun z => A z.1 z.2

theorem array_entries (A : Matrix I J ℂ) : array (entries A) = A := rfl
theorem entries_array (x : I × J → ℂ) : entries (array x) = x := rfl

@[fun_prop] theorem array_continuous : Continuous (array (I := I) (J := J)) :=
  continuous_matrix fun i j => continuous_apply (i,j)

@[fun_prop] theorem entries_continuous : Continuous (entries (I := I) (J := J)) :=
  continuous_pi fun z => continuous_id.matrix_elem z.1 z.2

variable [Fintype I] [Fintype J]

theorem lengthSq_entries (A : Matrix I J ℂ) :
    (lengthSq (entries A) : ℂ) = (Aᴴ * A).trace := by
  rw [lengthSq_inner,dotProduct,Fintype.sum_prod_type,sum_comm]
  simp [entries,trace,Matrix.mul_apply]

theorem left_length [DecidableEq I] (U : Matrix I I ℂ) (hu : Uᴴ * U = 1)
    (A : Matrix I J ℂ) : lengthSq (entries (U * A)) = lengthSq (entries A) := by
  apply Complex.ofReal_injective
  rw [lengthSq_entries,lengthSq_entries,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]

theorem right_length [DecidableEq J] (U : Matrix J J ℂ) (hu : U * Uᴴ = 1)
    (A : Matrix I J ℂ) : lengthSq (entries (A * U)) = lengthSq (entries A) := by
  apply Complex.ofReal_injective
  rw [lengthSq_entries,lengthSq_entries,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm,
    Matrix.mul_assoc,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem left_rotate [DecidableEq I] (U : Matrix.unitaryGroup I ℂ) :
    MeasurePreserving (fun x : I × J → ℂ => entries (U.val * array x))
      (standard (I × J)) (standard (I × J)) := by
  have h₁ : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have h₂ : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  let e : (I × J → ℂ) ≃ₗ[ℝ] (I × J → ℂ) := {
    toFun := fun x => entries (U.val * array x)
    invFun := fun x => entries (U.valᴴ * array x)
    left_inv := fun x => by simp only [array_entries,← Matrix.mul_assoc,h₁,Matrix.one_mul,entries_array]
    right_inv := fun x => by simp only [array_entries,← Matrix.mul_assoc,h₂,Matrix.one_mul,entries_array]
    map_add' := fun x y => by
      change entries (U.val * (array x + array y)) = _
      rw [Matrix.mul_add]
      rfl
    map_smul' := fun c x => by
      change entries (U.val * (c • array x)) = _
      rw [Matrix.mul_smul]
      rfl }
  exact preserve e fun x => left_length U.val h₁ (array x)

theorem right_rotate [DecidableEq J] (U : Matrix.unitaryGroup J ℂ) :
    MeasurePreserving (fun x : I × J → ℂ => entries (array x * U.val))
      (standard (I × J)) (standard (I × J)) := by
  have h₁ : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have h₂ : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  let e : (I × J → ℂ) ≃ₗ[ℝ] (I × J → ℂ) := {
    toFun := fun x => entries (array x * U.val)
    invFun := fun x => entries (array x * U.valᴴ)
    left_inv := fun x => by simp only [array_entries,Matrix.mul_assoc,h₂,Matrix.mul_one,entries_array]
    right_inv := fun x => by simp only [array_entries,Matrix.mul_assoc,h₁,Matrix.mul_one,entries_array]
    map_add' := fun x y => by
      change entries ((array x + array y) * U.val) = _
      rw [Matrix.add_mul]
      rfl
    map_smul' := fun c x => by
      change entries ((c • array x) * U.val) = _
      rw [Matrix.smul_mul]
      rfl }
  exact preserve e fun x => right_length U.val h₂ (array x)

theorem conjugate_preserving (I : Type) [Fintype I] :
    MeasurePreserving (fun x : I → ℂ => star x) (standard I) (standard I) :=
  preserve (starLinearEquiv ℝ) star_length

theorem adjoint_preserving (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (fun x : I × J → ℂ => entries (array x)ᴴ)
      (standard (I × J)) (standard (J × I)) :=
  (conjugate_preserving _).comp (reindex (Equiv.prodComm I J))

end QuantumSwitch.Gaussian
