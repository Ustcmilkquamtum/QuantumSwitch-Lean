import Accuracy.Optimal.Moderate.DepthBound
import Accuracy.Optimal.Ranges

/-! # A uniform parameter range for the moderate-budget upper estimate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Upper
open Thresholds

set_option maxHeartbeats 1200000

structure Band (k n : ℕ) (L p ε : ℝ) : Prop where
  large : (10 : ℝ)^150 ≤ k
  slots : (n : ℝ) = 2*k^2*L
  lower : 1 ≤ L
  upper : L ≤ 1/10^44 * k
  prob : L*p = 1
  pos : 0 < ε
  small : L^3 * ε ≤ 1/10^200

namespace Band

variable {k n : ℕ} {L p ε : ℝ} (E : Band k n L p ε)

include E

theorem dim : 1 ≤ (k : ℝ) := (by norm_num : (1:ℝ) ≤ 10^150).trans E.large

theorem dim_pos : 0 < (k : ℝ) := zero_lt_one.trans_le E.dim

theorem budget : L ≤ k := E.upper.trans
  (mul_le_of_le_one_left (by positivity) (by norm_num))

theorem inv : p = L⁻¹ := (eq_inv_of_mul_eq_one_right E.prob)

theorem positive : 0 < p := by
  rw [E.inv]
  exact inv_pos.mpr (zero_lt_one.trans_le E.lower)

theorem unit : p ≤ 1 := by rw [E.inv]; exact inv_le_one_of_one_le₀ E.lower

theorem floor : (k : ℝ)⁻¹ ≤ p := by
  rw [E.inv]
  exact inv_anti₀ (zero_lt_one.trans_le E.lower) E.budget

theorem price : ε ≤ 1/10^200 * p := by
  rw [E.inv,← div_eq_mul_inv,le_div_iff₀ (zero_lt_one.trans_le E.lower),mul_comm ε]
  exact (mul_le_mul_of_nonneg_right
    (le_self_pow₀ E.lower (by decide : 3 ≠ 0)) E.pos.le).trans E.small

theorem slots_pos : 1 ≤ (n : ℝ) := by
  rw [E.slots]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ E.dim)) E.lower

theorem paid : (n : ℝ)*p = 2*k^2 := by rw [E.slots,mul_assoc,E.prob,mul_one]

theorem slots_le : (n : ℝ) ≤ (k : ℝ)^4 := by
  rw [E.slots]
  calc
    _ ≤ (k : ℝ) * k^2 * k := by
      have hk : (2:ℝ) ≤ k := (by norm_num : (2:ℝ) ≤ 10^150).trans E.large
      have hL := zero_le_one.trans E.lower
      gcongr
      exact E.budget
    _ = _ := by ring

theorem decay : (k : ℝ)^40 * Real.exp (-(k:ℝ)) ≤ 1 := by
  have hf : (Nat.factorial 41 : ℝ) ≤ (k : ℝ) := by
    apply le_trans _ E.large
    norm_num [Nat.factorial]
  have hg := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg _) 41
  rw [div_le_iff₀ (by positivity),pow_succ] at hg
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  exact le_of_mul_le_mul_right (hg.trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le))
    E.dim_pos

theorem error (a b : ℕ) (h : 4*a+b ≤ 40) :
    (n : ℝ)^a * k^b * Real.exp (-(k:ℝ)) ≤ 1 := by
  apply le_trans _ E.decay
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ ((k : ℝ)^4)^a * k^b := by gcongr; exact E.slots_le
    _ ≤ (k : ℝ)^40 := by rw [← pow_mul,← pow_add]; exact pow_le_pow_right₀ E.dim h

theorem error_sq : (n : ℝ)^2 * Real.exp (-(k:ℝ)) ≤ 1/10^150 * p := by
  apply le_trans _ (mul_le_mul_of_nonneg_left E.floor (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ E.dim_pos,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (n : ℝ)^2 * Real.exp (-(k:ℝ)) * k * k :=
      mul_le_mul_of_nonneg_left E.large (by positivity)
    _ = (n : ℝ)^2 * k^2 * Real.exp (-(k:ℝ)) := by ring
    _ ≤ 1 := E.error 2 2 (by decide)

theorem error_one : (n : ℝ) * Real.exp (-(k:ℝ)) ≤ 1/10^150 * p :=
  (mul_le_mul_of_nonneg_right (le_self_pow₀ E.slots_pos (by decide : 2 ≠ 0))
    (Real.exp_pos _).le).trans E.error_sq

end Band

end QuantumSwitch.Accuracy.Optimal.Moderate.Upper
