import Accuracy.Erasure.Direct.Pair

/-!
# Tests on the reference and the first returned system

A lift acts trivially on the early environment and the entire late
return. Reduction is its trace dual.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure.Direct
open Circuit Cut

open Score Wires

variable {I X Y U : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

omit [Fintype Y] in
theorem good_lift (e : X × U ≃ Y) {F : CMatrix X} (h : Good F) :
    Good ((F ⊗ₖ (1 : CMatrix U)).submatrix e.symm e.symm) := by
  have hh := h.tensor (good_one (I := U))
  refine ⟨((Matrix.nonneg_iff_posSemidef.mp hh.1).submatrix _).nonneg, ?_⟩
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh.2)).submatrix e.symm
  apply sub_nonneg.mp
  simpa only [Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_one_equiv] using hp.nonneg

omit [DecidableEq X] [DecidableEq Y] in
theorem trace_lift (e : X × U ≃ Y) (F : CMatrix X) (N : CMatrix Y) :
    (((F ⊗ₖ (1 : CMatrix U)).submatrix e.symm e.symm) * N).trace =
      (F * partialTraceB (N.submatrix e e)).trace := by
  let M := N.submatrix e e
  have h : M.submatrix e.symm e.symm = N := by ext; simp [M]
  change _ = (F * partialTraceB M).trace
  rw [← h, Matrix.submatrix_mul_equiv]
  have hu (A : CMatrix (X × U)) :
      (A.submatrix e.symm e.symm).trace = A.trace :=
    Equiv.sum_comp e.symm (fun z => A z z)
  rw [hu, Matrix.trace_mul_comm, ← Matrix.kronecker, trace_mul_kronecker_one_right_eq_partialTraceB,
    Matrix.trace_mul_comm]

variable {T E : Register}

def reveal (I : Type) (T E : Register) :
    (I × T) × (E × (T × E)) ≃ I × ((T × E) × (T × E)) where
  toFun x := (x.1.1, x.2.2, x.1.2, x.2.1)
  invFun y := ((y.1,y.2.2.1), y.2.2.2, y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def publicPart (N : CMatrix (I × ((T × E) × (T × E)))) : CMatrix (I × T) :=
  partialTraceB (N.submatrix (reveal I T E) (reveal I T E))

omit [Fintype I] [DecidableEq I] in
theorem public_apply (N : CMatrix (I × ((T × E) × (T × E)))) (i j : I) (x y : T) :
    publicPart (T := T) (E := E) N (i,x) (j,y) =
      ∑ a : E, ∑ w : T × E, N (i,w,x,a) (j,w,y,a) := by
  rw [publicPart, partialTraceB, Fintype.sum_prod_type]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem public_sum {J : Type} [Fintype J] (M : J → CMatrix (I × ((T × E) × (T × E)))) :
    publicPart (T := T) (E := E) (∑ j, M j) =
      ∑ j, publicPart (T := T) (E := E) (M j) := by
  ext ⟨i,x⟩ ⟨k,y⟩
  simp only [publicPart, partialTraceB, Matrix.submatrix_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem public_ideal (V : ReferenceIsometry T (T × E)) (P : Matrix T I ℂ) (t : T) :
    publicPart (T := T) (E := E)
      (reference (commonUse V (wait (T.tensor E) T)).map (send P t)) =
        reference V.outputChannel.map P := by
  rw [paired_map, reference_kraus, Fintype.sum_unique, outputChannel_slices, reference_kraus]
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [public_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hv : ∑ w, star (V.matrix w t) * V.matrix w t = 1 := by
    change (V.matrixᴴ * V.matrix) t t = 1
    rw [V.isometry, Matrix.one_apply_eq]
  have he (x : T) (i : I) : (slice V.matrix a * P) x i = (V.matrix * P) (x,a) i := rfl
  simp only [Cut.pure, Matrix.of_apply, paired_send, he, star_mul]
  calc
    _ = (∑ w, star (V.matrix w t) * V.matrix w t) *
        ((V.matrix * P) (x,a) i * star ((V.matrix * P) (y,a) j)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hv, one_mul]

end QuantumSwitch.Accuracy.Erasure.Direct
