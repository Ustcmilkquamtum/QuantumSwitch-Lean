import Accuracy.Score.Polar.Space
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real Jacobians of matrix multiplication and Hermitian congruence

The two Hermitian summands in the complex matrix space carry identical
congruence actions. Their product determinant gives the squared Jacobian
without choosing singular vectors.
-/

open Matrix QIT
open scoped Matrix.Norms.L2Operator ComplexStarModule
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

def right (A : CMatrix I) := (LinearMap.mulRight ℂ A).restrictScalars ℝ
def left (A : CMatrix I) := (LinearMap.mulLeft ℂ A).restrictScalars ℝ

def congruence (A : CMatrix I) : Herm I →ₗ[ℝ] Herm I where
  toFun H := ⟨Aᴴ * H.val * A, by
    change (Aᴴ * H.val * A)ᴴ = _
    have h : H.valᴴ = H.val := H.property
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]⟩
  map_add' H G := by
    apply Subtype.ext
    change Aᴴ * (H.val + G.val) * A = _ + _
    rw [mul_add, add_mul]
  map_smul' c H := by
    apply Subtype.ext
    change Aᴴ * (c • H.val) * A = c • (Aᴴ * H.val * A)
    rw [mul_smul_comm, smul_mul_assoc]

def jac (A : CMatrix I) : ℝ := ‖A.det‖ ^ (2 * Fintype.card I)

theorem det_right_complex (A : CMatrix I) :
    (LinearMap.mulRight ℂ A).det = A.det ^ Fintype.card I := by
  let f : I → Module.End ℂ (I → ℂ) := fun _ => Aᵀ.toLin'
  let e : (I → I → ℂ) ≃ₗ[ℂ] CMatrix I := Matrix.ofLinearEquiv ℂ
  have he : LinearMap.mulRight ℂ A =
      e.toLinearMap ∘ₗ (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) ∘ₗ
        e.symm.toLinearMap := by
    ext X i j
    change (X * A) i j = (Aᵀ *ᵥ X i) j
    simp [mul_apply, mulVec, dotProduct, mul_comm]
  rw [he, LinearMap.det_conj, LinearMap.det_pi f]
  simp [f, LinearMap.det_toLin']

theorem det_left_complex (A : CMatrix I) :
    (LinearMap.mulLeft ℂ A).det = A.det ^ Fintype.card I := by
  let e : CMatrix I ≃ₗ[ℂ] CMatrix I := Matrix.transposeLinearEquiv I I ℂ ℂ
  have he : LinearMap.mulLeft ℂ A = e.toLinearMap ∘ₗ
      LinearMap.mulRight ℂ Aᵀ ∘ₗ e.symm.toLinearMap := by
    ext X i j
    change (A * X) i j = (Xᵀ * Aᵀ)ᵀ i j
    rw [transpose_mul, transpose_transpose, transpose_transpose]
  rw [he, LinearMap.det_conj, det_right_complex, det_transpose]

theorem det_right (A : CMatrix I) : (right A).det = jac A := by
  rw [right, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_right_complex,
    map_pow, Complex.normSq_eq_norm_sq, jac, pow_mul]

theorem det_left (A : CMatrix I) : (left A).det = jac A := by
  rw [left, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, det_left_complex,
    map_pow, Complex.normSq_eq_norm_sq, jac, pow_mul]

theorem det_congruence (A : CMatrix I) : |(congruence A).det| = jac A := by
  let e := (matrixSplit I).symm
  have he : right A ∘ₗ left Aᴴ =
      e.toLinearMap ∘ₗ (congruence A).prodMap (congruence A) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro X
    let H := (matrixSplit I) X
    change Aᴴ * X * A = Aᴴ * H.1.val * A + Complex.I • (Aᴴ * H.2.val * A)
    have h : H.1.val + Complex.I • H.2.val = X := (matrixSplit I).symm_apply_apply X
    rw [← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add, h]
  have hy := congrArg LinearMap.det he
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_comp, det_right, det_left,
    show jac Aᴴ = jac A by simp [jac, Matrix.det_conjTranspose]] at hy
  rw [← sq_eq_sq₀ (abs_nonneg _) (show 0 ≤ jac A by unfold jac; positivity),
    sq_abs, sq, sq, hy]

end QuantumSwitch.Accuracy.Score.Polar
