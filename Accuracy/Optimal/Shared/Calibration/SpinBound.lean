import Accuracy.Optimal.Shared.Calibration.PartialRotation
import Accuracy.Optimal.Shared.Calibration.PolarMoment

/-! # A uniform derivative moment on an off-diagonal block -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar Precision

variable {T : Type} [Fintype T] [DecidableEq T] {P X : CMatrix T}

theorem projection_norm (hp : IsStarProjection P) : ‖P‖ ≤ 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [show Pᴴ = P from hp.isSelfAdjoint,hp.isIdempotentElem.eq] at he
  nlinarith [norm_nonneg P]

theorem hs_block (A X B : CMatrix T) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    hs (A * X * B) ≤ hs X := by
  refine (hs_mul_right _ _).trans ?_
  refine (mul_le_of_le_one_right (hs_nonneg _) hb).trans ?_
  exact (hs_mul_left _ _).trans (mul_le_of_le_one_left (hs_nonneg _) ha)

theorem Part.put_hs (V : Carrier P) (Y : CMatrix V.space) : hs (Part.put V Y) ≤ hs Y := by
  have h : ‖V.put‖ ≤ 1 := by
    have he := Matrix.l2_opNorm_conjTranspose_mul_self V.put
    rw [V.iso] at he
    have hi : ‖(1 : CMatrix V.space)‖ ≤ 1 := projection_norm (IsStarProjection.one _)
    nlinarith
  rw [put]
  refine (hs_mul_right _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  refine (mul_le_of_le_one_right (hs_nonneg _) h).trans ?_
  exact (hs_mul_left _ _).trans (mul_le_of_le_one_left (hs_nonneg _) h)

theorem Part.spin_hs (V : Carrier P) (hp : IsStarProjection P) (X : CMatrix T)
    (Y : CMatrix V.space) :
    hs (Part.spin V X Y) ≤ 2 * ‖X‖ * hs Y := by
  have ht := projection_norm hp.one_sub
  have h₁ := hs_mul_right (put V Y * X) (1-P)
  have h₂ := hs_mul_left ((1-P) * X) (put V Yᴴ)
  refine (hs_triangle _ _).trans ?_
  rw [mul_assoc (2:ℝ),two_mul]
  refine add_le_add ?_ ?_
  · refine (h₁.trans (mul_le_of_le_one_right (hs_nonneg _) ht)).trans
      ((hs_mul_right _ _).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (put_hs V _) (norm_nonneg _)
  · refine h₂.trans (mul_le_mul ?_ ?_ (hs_nonneg _) (norm_nonneg _))
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)
    · exact (put_hs V _).trans_eq (hs_adjoint _)

theorem unitary_hs [Nonempty T] (U W : Frame T) (X : CMatrix T) :
    hs (U.val * X * W.valᴴ) ≤ hs X := by
  apply hs_block
  · exact (CStarRing.norm_of_mem_unitary U.property).le
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact (CStarRing.norm_of_mem_unitary W.property).le

def orbit (U : Frame T) : CMatrix T →ₗ[ℝ] CMatrix T where
  toFun A := U.val * A * U.valᴴ
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem orbit_apply (U : Frame T) (A : CMatrix T) :
    orbit U A = U.val * A * U.valᴴ := rfl

theorem orbit_mul (U W : Frame T) (A : CMatrix T) :
    orbit (U*W) A = orbit U (orbit W A) := by
  change (U.val*W.val) * A * (U.val*W.val)ᴴ = _
  simp only [orbit_apply,conjTranspose_mul,Matrix.mul_assoc]

@[fun_prop] theorem orbit_continuous (X : CMatrix T) :
    Continuous (fun U : Frame T => orbit U X) := by
  simp only [orbit_apply]
  fun_prop

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
