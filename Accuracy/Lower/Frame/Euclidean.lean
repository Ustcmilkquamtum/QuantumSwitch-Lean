import Accuracy.Lower.Frame.Orthogonal

/-!
# Euclidean estimates for private-coordinate arrays

A bound C below is on the squared norm of a linear map. This convention
lets contraction estimates be applied before summing orthogonal terms.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem weight_prod (v : X × Y → ℂ) :
    weight v = ∑ x, weight (fun y => v (x,y)) := by
  simp only [weight, Fintype.sum_prod_type]

theorem weight_scale (a : ℂ) (v : X → ℂ) :
    weight (a • v) = ‖a‖ ^ 2 * weight v := by
  simp [weight, Finset.mul_sum, mul_pow]

theorem weight_l2 (v : X → ℂ) :
    ‖(EuclideanSpace.equiv X ℂ).symm v‖ ^ 2 = weight v := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem weight_triangle (u v : X → ℂ) :
    Real.sqrt (weight (u+v)) ≤ Real.sqrt (weight u) + Real.sqrt (weight v) := by
  simpa only [← weight_l2, map_add, Real.sqrt_sq (norm_nonneg _)] using
    norm_add_le ((EuclideanSpace.equiv X ℂ).symm u) ((EuclideanSpace.equiv X ℂ).symm v)

theorem weight_add_le (u v : X → ℂ) : weight (u+v) ≤ 2 * (weight u + weight v) := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (weight_triangle u v) 2
  rw [Real.sq_sqrt (weight_nonneg _)] at h
  nlinarith only [h, Real.sq_sqrt (weight_nonneg u), Real.sq_sqrt (weight_nonneg v),
    sq_nonneg (Real.sqrt (weight u) - Real.sqrt (weight v))]

theorem weight_sum_le (s : Finset I) (u : I → X → ℂ) :
    weight (∑ i ∈ s, u i) ≤ s.card * ∑ i ∈ s, weight (u i) := by
  let f i := (EuclideanSpace.equiv X ℂ).symm (u i)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  simpa only [f, ← map_sum, weight_l2] using h.trans hc

theorem overlap_sq (u v : X → ℂ) : ‖overlap u v‖ ^ 2 ≤ weight u * weight v := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (overlap_bound u v) 2
  simpa only [mul_pow, Real.sq_sqrt (weight_nonneg _)] using h

theorem overlap_re_le (u v : X → ℂ) :
    (overlap u v).re ≤ (weight u + weight v) / 2 := by
  have h := (Complex.re_le_norm _).trans (overlap_bound u v)
  nlinarith only [h, Real.sq_sqrt (weight_nonneg u), Real.sq_sqrt (weight_nonneg v),
    sq_nonneg (Real.sqrt (weight u) - Real.sqrt (weight v))]

theorem adjoint_pair (M : Matrix Y X ℂ) (u : Y → ℂ) (v : X → ℂ) :
    overlap u (M *ᵥ v) = overlap (Mᴴ *ᵥ u) v := by
  simp only [overlap, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [mul_left_comm]

/-- A uniform estimate on squared output norm. -/
def Bound (a : ℝ) (M : Matrix Y X ℂ) : Prop :=
  ∀ v, weight (M *ᵥ v) ≤ a * weight v

namespace Bound

variable {a b : ℝ} {M : Matrix Y X ℂ} {N : Matrix Z Y ℂ}

theorem mono (h : Bound a M) (he : a ≤ b) : Bound b M :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right he (weight_nonneg _))

theorem of_norm [DecidableEq X] (M : Matrix Y X ℂ) : Bound (‖M‖ ^ 2) M := by
  intro v
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Matrix.l2_opNorm_mulVec M ((EuclideanSpace.equiv X ℂ).symm v)) 2
  rw [mul_pow, weight_l2, weight_l2] at h
  exact h

theorem adjoint (h : Bound a M) (ha : 0 ≤ a) : Bound a Mᴴ := by
  intro u
  have he := overlap_sq u (M *ᵥ (Mᴴ *ᵥ u))
  rw [adjoint_pair, overlap_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg _)] at he
  have hb := he.trans (mul_le_mul_of_nonneg_left (h _) (weight_nonneg _))
  rcases (weight_nonneg (Mᴴ *ᵥ u)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg ha (weight_nonneg _)
  · exact (mul_le_mul_iff_left₀ h0).mp (by nlinarith only [hb])

theorem comp (hM : Bound a M) (hN : Bound b N) (hb : 0 ≤ b) : Bound (b*a) (N * M) := by
  intro v
  rw [← Matrix.mulVec_mulVec, mul_assoc]
  exact (hN _).trans (mul_le_mul_of_nonneg_left (hM _) hb)

end Bound
end QuantumSwitch.Accuracy.Lower.Frame
