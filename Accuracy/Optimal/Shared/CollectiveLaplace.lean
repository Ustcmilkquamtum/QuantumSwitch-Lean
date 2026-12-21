import Accuracy.Optimal.Shared.Collective
import Accuracy.Optimal.Shared.GaussianChange

/-!
# Exact Laplace transform of the collective matrix

Here D is the positive inverse covariance, equal to I-H in the exponential
test. The formula applies to every positive definite D.
-/

open Matrix QIT MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T] [DecidableEq T]

def rightArray (A : CMatrix T) : CMatrix (T × T) := 1 ⊗ₖ Aᵀ

theorem rightArray_apply (A : CMatrix T) (x : T × T → ℂ) :
    rightArray A *ᵥ x = entries (array x * A) := by
  funext ⟨i,j⟩
  simp [rightArray,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.mul_apply,entries,array,mul_comm]

theorem rightArray_det (A : CMatrix T) : (rightArray A).det = A.det ^ Fintype.card T := by
  rw [rightArray,Matrix.det_kronecker,Matrix.det_one,Matrix.det_transpose,one_pow,one_mul]

theorem invRoot_det {D : CMatrix T} (hd : D.PosDef) : ‖(invRoot D).det‖^2 = ‖D.det‖⁻¹ := by
  have he := congrArg (fun M => ‖Matrix.det M‖) (invRoot_normalize hd)
  simp only [Matrix.det_mul,norm_mul,Matrix.det_one,norm_one] at he
  have hp := norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det D).mp hd.isUnit).ne_zero
  rw [← one_div,eq_div_iff hp.ne',sq,mul_assoc,mul_comm ‖(invRoot D).det‖ ‖D.det‖,
    ← mul_assoc]
  exact he

theorem rightArray_root_unit {D : CMatrix T} (hd : D.PosDef) :
    IsUnit (rightArray (invRoot D)).det := by
  rw [rightArray_det]
  exact (Matrix.isUnit_det_of_right_inverse (A := invRoot D)
      (B := D * invRoot D) (by rw [← Matrix.mul_assoc,invRoot_normalize hd])).pow _

omit [DecidableEq T] in
theorem collectiveK_trace (x : T × T → ℂ) :
    (collectiveK x).trace = (lengthSq x : ℂ) :=
  (lengthSq_entries (array x)).symm

theorem rightArray_K (A : CMatrix T) (x : T × T → ℂ) :
    collectiveK (rightArray A *ᵥ x) = Aᴴ * collectiveK x * A := by
  rw [rightArray_apply,collectiveK,collectiveK,array_entries,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def tiltScore (D : CMatrix T) (x : T × T → ℂ) : ℝ :=
  ((1-D) * collectiveK x).trace.re

theorem tiltScore_apply {D : CMatrix T} (hd : D.PosDef) (x : T × T → ℂ) :
    tiltScore D (rightArray (invRoot D) *ᵥ x) =
      lengthSq (rightArray (invRoot D) *ᵥ x) - lengthSq x := by
  have he : (D * collectiveK (rightArray (invRoot D) *ᵥ x)).trace = (collectiveK x).trace := by
    rw [rightArray_K,invRoot_adjoint,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,invRoot_normalize hd,Matrix.one_mul]
  rw [tiltScore,Matrix.sub_mul,Matrix.one_mul,trace_sub,he,collectiveK_trace,
    collectiveK_trace,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]

theorem tilted_integral {D : CMatrix T} (hd : D.PosDef) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : (T × T → ℂ) → V) :
    (Integrable (fun x => Real.exp (tiltScore D x) • f x) (standard (T × T)) ↔
      Integrable (fun x => f (entries (array x * invRoot D))) (standard (T × T))) ∧
    (∫ x, Real.exp (tiltScore D x) • f x ∂standard (T × T)) =
      (‖D.det‖⁻¹)^Fintype.card T •
        ∫ x, f (entries (array x * invRoot D)) ∂standard (T × T) := by
  have he := gaussian_change (rightArray_root_unit hd) (tiltScore_apply hd) f
  simp_rw [rightArray_apply,rightArray_det,norm_pow,← pow_mul,mul_comm (Fintype.card T) 2,
    pow_mul,invRoot_det hd] at he
  exact he

def collectiveEffect (n : ℕ) (x : T × T → ℂ) : CMatrix (Words n T) :=
  (collectiveIso n x)ᴴ * collectiveIso n x

theorem collectiveEffect_intertwine (n : ℕ) (A : CMatrix T) (x : T × T → ℂ) :
    collectiveEffect n (entries (array x * A)) =
      (wordPower n A)ᴴ * collectiveEffect n x * wordPower n A := by
  rw [collectiveEffect,collectiveEffect,collectiveIso_intertwine,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem collectiveTilt_int {D : CMatrix T} (hd : D.PosDef) (n : ℕ) :
    intMat (standard (T × T)) (fun x => Real.exp (tiltScore D x) • collectiveEffect n x) := by
  intro i j
  simp only [Matrix.smul_apply]
  apply (tilted_integral hd (fun x => collectiveEffect n x i j)).1.mpr
  simp_rw [collectiveEffect_intertwine]
  exact (((collectiveIso_int n).left _).right _) i j

theorem collectiveLaplace {D : CMatrix T} (hd : D.PosDef) (n : ℕ) :
    meanMat (standard (T × T)) (fun x => Real.exp (tiltScore D x) • collectiveEffect n x) =
      (‖D.det‖⁻¹)^Fintype.card T • wordPower n D⁻¹ := by
  have hm : meanMat (standard (T × T))
      (fun x => collectiveEffect n (entries (array x * invRoot D))) = wordPower n D⁻¹ := by
    simp_rw [collectiveEffect_intertwine,collectiveEffect]
    rw [meanMat_right ((collectiveIso_int n).left _),meanMat_left (collectiveIso_int n),
      collectiveIso_isometry,Matrix.mul_one,wordPower_adjoint,invRoot_adjoint,
      ← wordPower_mul,invRoot,CFC.sqrt_mul_sqrt_self _ hd.inv.posSemidef.nonneg]
  rw [← hm]
  ext i j
  simp only [meanMat_apply,Matrix.smul_apply]
  exact (tilted_integral hd (fun x => collectiveEffect n x i j)).2

end QuantumSwitch.Accuracy.Optimal.Shared
