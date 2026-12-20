import QIT.Core.Map
import QIT.Core.Pure

/-!
# Linear transformations of a Kraus family

In the input-first Choi convention, a Kraus matrix is identified with a vector
whose coordinates have the input index first. Acting on each Kraus matrix by
the same linear transformation conjugates the Choi matrix. This proves independence
of the Kraus representation without any minimality or equal-cardinality hypothesis.
-/

namespace QuantumSwitch

open QIT Matrix
open scoped BigOperators

noncomputable section

universe u v w x

variable {T : Type u} {U : Type v} {I : Type w} {J : Type x}

/-- Input-first vectorization, as in Supplemental Material S1.A. -/
def inputFirstVec (K : CMatrix T) : T × T → ℂ :=
  fun x => K x.2 x.1

variable [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

/-- Matrix of a transformation on the vectorized Kraus operators. -/
def krausTransformMatrix (F : MatrixMap T U) : Matrix (U × U) (T × T) ℂ :=
  Matrix.of fun x y => F (Matrix.single y.2 y.1 1) x.2 x.1

theorem krausTransformMatrix_mulVec (F : MatrixMap T U) (K : CMatrix T) :
    (krausTransformMatrix F).mulVec (inputFirstVec K) = inputFirstVec (F K) := by
  funext x
  rw [MatrixMap.map_eq_sum_single F K]
  simp only [inputFirstVec, krausTransformMatrix, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype I] [Fintype J]

theorem choi_kraus_transform (F : MatrixMap T U) (K : I → CMatrix T) :
    MatrixMap.choi (MatrixMap.ofKraus fun i => F (K i)) =
      krausTransformMatrix F * MatrixMap.choi (MatrixMap.ofKraus K) *
        (krausTransformMatrix F)ᴴ := by
  rw [MatrixMap.choi_ofKraus, MatrixMap.choi_ofKraus, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  change rankOneMatrix (inputFirstVec (F (K i))) =
    krausTransformMatrix F * rankOneMatrix (inputFirstVec (K i)) *
      (krausTransformMatrix F)ᴴ
  rw [← krausTransformMatrix_mulVec,
    rankOneMatrix_mulVec_eq_mul_rankOneMatrix_mul_conjTranspose]

/-- Two representations of the same CP map remain equivalent after a common
linear transformation of their Kraus operators. -/
theorem ofKraus_linear_congr (F : MatrixMap T U) {K : I → CMatrix T} {L : J → CMatrix T}
    (h : MatrixMap.ofKraus K = MatrixMap.ofKraus L) :
    MatrixMap.ofKraus (fun i => F (K i)) = MatrixMap.ofKraus (fun j => F (L j)) := by
  apply MatrixMap.choi_inj
  rw [choi_kraus_transform, choi_kraus_transform, h]

end

end QuantumSwitch
