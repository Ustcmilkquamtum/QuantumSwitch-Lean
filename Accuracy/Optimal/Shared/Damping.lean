import Accuracy.Optimal.Shared.SphereMoment
import Accuracy.Optimal.Shared.Collective
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # One-direction contractions and negative Gaussian tilts -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
theorem ray_apply (w u : T → ℂ) : ray w *ᵥ u = (star w ⬝ᵥ u) • w := by
  rw [ray,vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

omit [DecidableEq T] in
theorem ray_square (w : T → ℂ) : ray w * ray w = lengthSq w • ray w := by
  rw [ray,Matrix.mul_vecMulVec,vecMulVec_mulVec]
  ext i j
  simp only [vecMulVec,Matrix.smul_apply,Complex.real_smul,lengthSq_inner]
  change (w i * (star w ⬝ᵥ w)) * star w j = (star w ⬝ᵥ w) * (w i * star w j)
  ring

omit [DecidableEq T] in
theorem ray_form (w u : T → ℂ) :
    star u ⬝ᵥ (ray w *ᵥ u) = ((‖star w ⬝ᵥ u‖^2 : ℝ) : ℂ) := by
  rw [ray_apply,dotProduct_smul,smul_eq_mul,Complex.sq_norm,← Complex.mul_conj]
  simp [dotProduct,Finset.mul_sum,mul_comm]

omit [DecidableEq T] in
theorem ray_nonneg (w : T → ℂ) : 0 ≤ ray w :=
  (Matrix.posSemidef_vecMulVec_self_star _).nonneg

theorem ray_upper (w : T → ℂ) : ray w ≤ lengthSq w • (1 : CMatrix T) := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,
      conjTranspose_one,ray_adjoint]
  intro u
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    ← lengthSq_inner,ray_form,Complex.real_smul,← Complex.ofReal_mul,sub_nonneg]
  have hh := lengthSq_dot (star w) u
  rw [star_length] at hh
  exact_mod_cast hh

theorem ray_le_one {w : T → ℂ} (hw : lengthSq w ≤ 1) : ray w ≤ 1 := by
  refine (ray_upper _).trans ?_
  simpa only [one_smul] using smul_le_smul_of_nonneg_right hw
    (show (0 : CMatrix T) ≤ 1 from zero_le_one)

def damp (w : T → ℂ) (η : ℝ) : CMatrix T := 1 - η • ray w

theorem damp_lower {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) :
    (1-η) • (1 : CMatrix T) ≤ damp w η := by
  rw [sub_smul,one_smul,damp]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left (ray_le_one hw) ha) _

theorem damp_upper (w : T → ℂ) {η : ℝ} (ha : 0 ≤ η) : damp w η ≤ 1 :=
  sub_le_self _ (smul_nonneg ha (ray_nonneg w))

theorem damp_posDef {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η < 1) :
    (damp w η).PosDef := by
  have h₁ := Matrix.le_iff.mp (damp_lower hw ha)
  have h₂ := (Matrix.PosDef.one (n := T) (R := ℂ)).smul (sub_pos.mpr hb)
  have hh := h₂.add_posSemidef h₁
  rwa [add_sub_cancel] at hh

theorem damp_det (w : T → ℂ) (η : ℝ) :
    (damp w η).det = ((1 - η * lengthSq w : ℝ) : ℂ) := by
  rw [damp,ray,vecMulVec_eq Unit,← Matrix.smul_mul,Matrix.det_one_sub_mul_comm,
    Matrix.det_unique,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_smul,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,lengthSq_inner]
  rfl

theorem damp_ray (w : T → ℂ) (η : ℝ) :
    damp w η * ray w = (1 - η * lengthSq w) • ray w := by
  rw [damp,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,ray_square,smul_smul,sub_smul,one_smul]

theorem damp_ray_commute (w : T → ℂ) (η : ℝ) : Commute (damp w η) (ray w) := by
  unfold Commute SemiconjBy damp
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul]

theorem damp_inverse {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η < 1) :
    (damp w η)⁻¹ = 1 + (η / (1 - η * lengthSq w)) • ray w := by
  have h : 0 < 1 - η * lengthSq w := sub_pos.mpr
    ((mul_le_of_le_one_right ha hw).trans_lt hb)
  have he : damp w η * (1 + (η / (1 - η * lengthSq w)) • ray w) = 1 := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,damp_ray,smul_smul,
      div_mul_cancel₀ _ h.ne',damp,sub_add_cancel]
  exact Matrix.inv_eq_right_inv he

end QuantumSwitch.Accuracy.Optimal.Shared
