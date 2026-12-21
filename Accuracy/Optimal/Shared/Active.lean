import Accuracy.Optimal.Shared.DampChange

/-!
# The active single-site projection

On retiring v from a subspace with projection Q, the lost direction is
the span of Qv. A zero projected vector gives zero lost projection, so
the formulas also cover every null outcome of the instrument.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T}

def axis (v : T → ℂ) : CMatrix T := (lengthSq v)⁻¹ • ray v

def shrink (Q : CMatrix T) (v : T → ℂ) : CMatrix T :=
  Q - axis (Q *ᵥ v)

omit [DecidableEq T] in
theorem ray_eq_axis (v : T → ℂ) : ray v = lengthSq v • axis v := by
  by_cases h : lengthSq v = 0
  · rw [h,zero_smul, (lengthSq_eq_zero _).mp h]; simp [ray]
  rw [axis,smul_smul,mul_inv_cancel₀ h,one_smul]

omit [DecidableEq T] in
theorem axis_proj (v : T → ℂ) : IsStarProjection (axis v) := by
  refine ⟨?_,?_⟩
  · change axis v * axis v = axis v
    by_cases hv : lengthSq v = 0
    · simp [axis,hv]
    rw [axis,Matrix.smul_mul,Matrix.mul_smul,ray_square,smul_smul,smul_smul,
      mul_assoc,inv_mul_cancel₀ hv,mul_one]
  · change (axis v)ᴴ = axis v
    rw [axis,conjTranspose_smul,star_trivial,ray_adjoint]

omit [DecidableEq T] in
theorem ray_le_axis {v : T → ℂ} (hv : lengthSq v ≤ 1) : ray v ≤ axis v := by
  rw [ray_eq_axis]
  exact smul_le_of_le_one_left (axis_proj v).nonneg hv

omit [DecidableEq T] in
theorem trace_axis (v : T → ℂ) : (axis v).trace.re ≤ 1 := by
  rw [axis,Matrix.trace_smul,ray,Matrix.trace_vecMulVec,dotProduct_comm,
    ← lengthSq_inner,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_re]
  by_cases h : lengthSq v = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

omit [DecidableEq T] in
theorem projected_length (hq : IsStarProjection Q) (w : T → ℂ) :
    (lengthSq (Q *ᵥ w) : ℂ) = star w ⬝ᵥ (Q *ᵥ w) := by
  rw [lengthSq_inner,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    show Qᴴ = Q from hq.isSelfAdjoint,hq.isIdempotentElem.eq]

theorem projection_le (hq : IsStarProjection Q) (w : T → ℂ) :
    lengthSq (Q *ᵥ w) ≤ lengthSq w := by
  have h := (Matrix.le_iff.mp hq.le_one).dotProduct_mulVec_nonneg w
  rw [sub_mulVec,one_mulVec,dotProduct_sub,← projected_length hq,← lengthSq_inner,
    sub_nonneg] at h
  exact_mod_cast h

omit [DecidableEq T] in
theorem axis_projected_mul (hq : IsStarProjection Q) (v : T → ℂ) :
    Q * axis (Q *ᵥ v) = axis (Q *ᵥ v) := by
  rw [axis,Matrix.mul_smul,ray,Matrix.mul_vecMulVec,mulVec_mulVec,hq.isIdempotentElem.eq]

omit [DecidableEq T] in
theorem axis_mul_projected (hq : IsStarProjection Q) (v : T → ℂ) :
    axis (Q *ᵥ v) * Q = axis (Q *ᵥ v) := by
  have h := congrArg Matrix.conjTranspose (axis_projected_mul hq v)
  rw [conjTranspose_mul,show Qᴴ = Q from hq.isSelfAdjoint,
    show (axis (Q *ᵥ v))ᴴ = axis (Q *ᵥ v) from (axis_proj _).isSelfAdjoint] at h
  exact h

omit [DecidableEq T] in
theorem shrink_proj (hq : IsStarProjection Q) (v : T → ℂ) :
    IsStarProjection (shrink Q v) :=
  (axis_proj _).sub_of_mul_eq_right hq (axis_projected_mul hq _)

omit [DecidableEq T] in
theorem shrink_mul (hq : IsStarProjection Q) (v : T → ℂ) : shrink Q v * Q = shrink Q v := by
  rw [shrink,Matrix.sub_mul,hq.isIdempotentElem.eq,axis_mul_projected hq]

theorem shrink_factor (hq : IsStarProjection Q) (v : T → ℂ) :
    shrink Q v = Q * (1 - axis (Q *ᵥ v)) := by
  rw [Matrix.mul_sub,Matrix.mul_one,axis_projected_mul hq,shrink]

theorem shrink_cost (hq : IsStarProjection Q) (w : T → ℂ)
    {v : T → ℂ} (hv : lengthSq v ≤ 1) :
    lengthSq (shrink Q v *ᵥ w) + ‖star (Q *ᵥ w) ⬝ᵥ v‖^2 ≤ lengthSq (Q *ᵥ w) := by
  have h := (Matrix.le_iff.mp (ray_le_axis ((projection_le hq v).trans hv))).dotProduct_mulVec_nonneg w
  have he : ‖star (Q *ᵥ v) ⬝ᵥ w‖ = ‖star (Q *ᵥ w) ⬝ᵥ v‖ := by
    rw [star_mulVec,← dotProduct_mulVec,show Qᴴ = Q from hq.isSelfAdjoint,
      ← norm_star (star v ⬝ᵥ _),star_dotProduct,star_star,dotProduct_comm]
  rw [sub_mulVec,dotProduct_sub,ray_form,he,sub_nonneg] at h
  suffices ((lengthSq (shrink Q v *ᵥ w) + ‖star (Q *ᵥ w) ⬝ᵥ v‖^2 : ℝ) : ℂ) ≤
      (lengthSq (Q *ᵥ w) : ℂ) by exact_mod_cast this
  rw [Complex.ofReal_add,projected_length (shrink_proj hq v),projected_length hq,shrink,
    sub_mulVec,dotProduct_sub]
  exact (add_le_add le_rfl h).trans_eq (sub_add_cancel _ _)

end QuantumSwitch.Accuracy.Optimal.Shared
