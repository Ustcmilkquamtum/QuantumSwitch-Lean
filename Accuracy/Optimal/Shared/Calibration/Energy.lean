import Accuracy.Optimal.Shared.Calibration.Base

/-! # The Hilbert--Schmidt mass captured by a one-factor projection -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Lower.Frame

variable {k : ℕ} {P Q : CMatrix (Fin k)}

theorem leg_projection (hp : IsStarProjection P) : IsStarProjection (flank false P) :=
  proj_tensor hp (IsStarProjection.one _)

theorem offset_projection (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P*Q = Q) : IsStarProjection (P-Q) :=
  hq.sub_of_mul_eq_right hp h

theorem reverse_fix (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P*Q = Q) : Q*P = Q := by
  have hi := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul,show Pᴴ = P from hp.isSelfAdjoint,
    show Qᴴ = Q from hq.isSelfAdjoint] at hi

theorem independent_leg (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : P*Q = Q) (v : Fin k → ℂ) :
    let D := axis ((P-Q) *ᵥ v)
    P*D = D ∧ Q*D = 0 ∧ D*Q = 0 ∧ IsStarProjection (Q+D) := by
  let D := axis ((P-Q) *ᵥ v)
  have hd := axis_proj ((P-Q) *ᵥ v)
  have he : (P-Q)*D = D := axis_projected_mul (offset_projection hp hq h) v
  have hi : P*D = D := by
    rw [← he,← Matrix.mul_assoc,Matrix.mul_sub,h,hp.isIdempotentElem.eq]
  have hj : Q*D = 0 := by
    rw [← he,← Matrix.mul_assoc,Matrix.mul_sub,reverse_fix hp hq h,
      hq.isIdempotentElem.eq,sub_self,Matrix.zero_mul]
  have hl : D*Q = 0 := by
    have hh := congrArg Matrix.conjTranspose hj
    rwa [conjTranspose_mul,show Qᴴ = Q from hq.isSelfAdjoint,show Dᴴ = D from hd.isSelfAdjoint,
      conjTranspose_zero] at hh
  refine ⟨hi,hj,hl,?_,?_⟩
  · change (Q+D)*(Q+D) = _
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hq.isIdempotentElem.eq,
      hd.isIdempotentElem.eq,hj,hl,add_zero,zero_add]
  · change (Q+D)ᴴ = _
    rw [conjTranspose_add,show Qᴴ = Q from hq.isSelfAdjoint,show Dᴴ = D from hd.isSelfAdjoint]

def energy (A : CMatrix (Pair k)) (P : CMatrix (Fin k)) :=
  hs (A * flank false P) ^ 2

theorem energy_form (A : CMatrix (Pair k)) (hp : IsStarProjection P) :
    (energy A P:ℂ) = (Aᴴ * A * flank false P).trace := by
  have h := leg_projection hp
  rw [energy,hs_sq,lengthSq_entries,conjTranspose_mul,
    show (flank false P)ᴴ = _ from h.isSelfAdjoint,Matrix.mul_assoc,
    Matrix.trace_mul_comm,← Matrix.mul_assoc Aᴴ A,Matrix.mul_assoc _ (flank false P),h.isIdempotentElem.eq]

theorem energy_add (A : CMatrix (Pair k)) (hp : IsStarProjection P)
    (hq : IsStarProjection Q) (h : IsStarProjection (P+Q)) :
    energy A (P+Q) = energy A P + energy A Q := by
  have he : flank false (P+Q) = flank false P + flank false Q := by
    ext
    simp [flank,add_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,energy_form _ hp,energy_form _ hq,energy_form _ h,
    he,Matrix.mul_add,Matrix.trace_add]

theorem energy_le (A : CMatrix (Pair k)) (hp : IsStarProjection P) :
    energy A P ≤ hs A^2 :=
  pow_le_pow_left₀ (hs_nonneg _) ((hs_mul_right _ _).trans
    (mul_le_of_le_one_right (hs_nonneg _) (projection_norm (leg_projection hp)))) _

theorem axis_fixed (x : Fin k → ℂ) : axis x *ᵥ x = x := by
  by_cases hx : lengthSq x = 0
  · rw [(lengthSq_eq_zero _).mp hx,Matrix.mulVec_zero]
  rw [axis,Matrix.smul_mulVec,ray_apply,← lengthSq_inner,Complex.coe_smul,inv_smul_smul₀ hx]

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
