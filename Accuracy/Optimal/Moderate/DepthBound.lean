import Accuracy.Optimal.Moderate.FreeRows

/-! # Uniform bounds at arbitrary depth, including both discarded tails -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} [NeZero k] {X Y : Finset (Fin n)}
  {C : Protocol k n} {R : Thresholds k} {p ε : ℝ} {A B : Location k n}
  {hp : 0 ≤ p} {hu : p ≤ 1} {M : CMatrix (Pair k)} {y : ℝ}

theorem overlap_split_norm {E : Type} [Fintype E] (u v u' v' : E → ℂ)
    (F : Module.End ℂ (E → ℂ)) :
    ‖overlap u (F v)‖ ≤ ‖overlap u' (F v')‖ + ‖overlap u' (F (v-v'))‖ +
      ‖overlap (u-u') (F v)‖ := by
  have he : overlap u (F v) = overlap u' (F v') + overlap u' (F (v-v')) +
      overlap (u-u') (F v) := by
    rw [← overlap_add_right,← map_add,add_sub_cancel,← overlap_add_left,add_sub_cancel]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

omit [NeZero k] in
theorem lost_product {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ k * (2*p)) (hy : b ≤ 4 * k * Real.exp (-(k:ℝ))) (hu : p ≤ 1) :
    a*b ≤ (3*k*Real.exp (-(k:ℝ)/2))^2 := by
  have h1 : a ≤ 2*k := hx.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  refine (mul_le_mul h1 hy hb (by positivity)).trans ?_
  rw [mul_pow,← Real.exp_nat_mul,show (2:ℕ) * (-(k:ℝ)/2) = -(k:ℝ) by norm_num; ring]
  nlinarith only [mul_nonneg (sq_nonneg (k:ℝ)) (Real.exp_pos (-(k:ℝ))).le]

namespace Limits

variable (H : Limits R n p)

def depth (j : ℕ) := 2*p * letterRate k H.rows ^ (j+1) +
  6 * Real.exp (-(k:ℝ)/2) * letterRate k (freeRows n) ^ (j+1)

omit [NeZero k] in
theorem depth_nonneg (j : ℕ) : 0 ≤ H.depth j := by
  have hp := H.hp
  have h1 := letterRate_nonneg k H.rows
  have h2 := letterRate_nonneg k (freeRows n)
  unfold depth
  positivity

theorem physical_depth (w : List Bool) (hc : Correct C hp hu A B ε) (he : ε ≤ p)
    (hy : 0 ≤ y) (hm : Bound (y^2) M) :
    ‖overlap (endState C p A B 0) (travel X Y w M (endState C p A B 1))‖ ≤
      (k:ℝ)^(2*w.length+2) * k * y * H.depth w.length := by
  let u := endState C p A B 0
  let v := endState C p A B 1
  let u' := screened 1 H.rows u
  let v' := screened 0 H.rows v
  have h1 : weight u' ≤ k * (2*p) :=
    ((screened_projector _ _).bound u).trans (hc.endpoint_mass he 0)
  have h2 : weight v' ≤ k * (2*p) :=
    ((screened_projector _ _).bound v).trans (hc.endpoint_mass he 1)
  have h3 : weight u' * weight v' ≤ (k * (2*p))^2 := by
    rw [sq]
    exact mul_le_mul h1 h2 (weight_nonneg _) (by positivity)
  have h4 := lost_product (weight_nonneg u') (weight_nonneg (v-v')) h1
    (H.screened_endpoint C A B 0 1) hu
  have h5 := lost_product (weight_nonneg v) (weight_nonneg (u-u')) (hc.endpoint_mass he 1)
    (H.screened_endpoint C A B 1 0) hu
  rw [mul_comm (weight v)] at h5
  refine (overlap_split_norm u v u' v' (travel X Y w M)).trans ?_
  refine (add_le_add (add_le_add
    (travel_bound (X := X) (Y := Y) w H.rows_pos (stable_screened _ _ u) (stable_screened _ _ v)
      (by positivity) h3 hy hm)
    (travel_uncapped (X := X) (Y := Y) w (by positivity) h4 hy hm))
    (travel_uncapped (X := X) (Y := Y) w (by positivity) h5 hy hm)).trans_eq ?_
  unfold depth
  ring

theorem close_depth (w : List Bool) (hc : Correct C hp hu A B ε) (he : ε ≤ p) :
    ‖closeForm X Y w (readings C p A B)‖ ≤ H.depth w.length := by
  have h1 : Bound ((1:ℝ)^2) (1 : CMatrix (Pair k)) := by intro v; simp
  rw [travel_close,norm_mul]
  refine (mul_le_mul_of_nonneg_left (H.physical_depth w hc he (by norm_num) h1)
    (norm_nonneg _)).trans_eq ?_
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  rw [closeScale,norm_pow,norm_inv,Complex.norm_natCast,inv_pow,
    show 2*w.length+3 = 2*w.length+2+1 by omega,pow_succ,mul_one,← mul_assoc,
    inv_mul_cancel₀ (by positivity),one_mul]

theorem open_depth (w : List Bool) (U : Pair k → ℂ)
    (hc : Correct C hp hu A B ε) (he : ε ≤ p) :
    ‖openForm X Y w U (readings C p A B)‖ ≤ k * weight U * H.depth w.length := by
  rw [travel_open,norm_mul]
  refine (mul_le_mul_of_nonneg_left (H.physical_depth w hc he (weight_nonneg _) (window_bound U))
    (norm_nonneg _)).trans_eq ?_
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  rw [openScale,norm_pow,norm_inv,Complex.norm_natCast,inv_pow,← mul_assoc,← mul_assoc,
    ← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end Limits

end QuantumSwitch.Accuracy.Optimal.Moderate
