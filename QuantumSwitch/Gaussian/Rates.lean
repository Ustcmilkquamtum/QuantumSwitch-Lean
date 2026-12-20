import QuantumSwitch.Gaussian.Transfer

/-! # Uniform exponential rates for the three finite-net estimates -/

open Real
noncomputable section
namespace QuantumSwitch.Gaussian

theorem nine_le : 9 ≤ exp 4 := by
  have h := add_one_le_exp (2:ℝ)
  rw [show (4:ℝ) = 2+2 from by norm_num,exp_add]
  nlinarith

theorem base_le : 33 ≤ exp 8 := by
  rw [show (8:ℝ) = 4+4 from by norm_num,exp_add]
  nlinarith [nine_le]

theorem rate_nets {n : ℕ} {t : ℝ} (h : (n:ℝ) ≤ 6*t) :
    9^n * exp (-(25*t)) ≤ exp (-t) := by
  calc
    _ ≤ (exp 4)^n * exp (-(25*t)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) nine_le n) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul,← exp_add,exp_le_exp]
      linarith

theorem rate_radius {k r : ℕ} (hr : 1000 ≤ r) :
    radiusTail (k*r) k ≤ 2 * exp (-(k:ℝ)) := by
  have hh : (1000:ℝ) ≤ r := by exact_mod_cast hr
  unfold radiusTail
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) base_le _) (by positivity)).trans ?_)
      (by norm_num)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem small_tail (k : ℝ) : k * exp (-k) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos k)]
  linarith [add_one_le_exp k]

theorem small_tail_sq {k : ℝ} (h : 0 ≤ k) : k^2 * exp (-k) ≤ 4 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos k),
    show exp k = exp (k/2) * exp (k/2) by rw [← exp_add,add_halves]]
  nlinarith [add_one_le_exp (k/2)]

end QuantumSwitch.Gaussian
