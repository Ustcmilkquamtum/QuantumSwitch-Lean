import QuantumSwitch.Gaussian.Rates

/-! # Exponential tail after paying for the exterior algebra dimension -/

open Real
noncomputable section
namespace QuantumSwitch.Gaussian

theorem exp_neg_one_lower : 1/4 ≤ exp (-1) := by
  rw [show (-1:ℝ) = -1/2 + -1/2 by norm_num,exp_add]
  have h : 1/2 ≤ exp (-1/2) := by linarith [add_one_le_exp (-1/2)]
  nlinarith

theorem column_rate {k r l : ℕ} (hr : r ≤ k) (hl : l ≤ 2^r) :
    (l:ℝ) * k * (648 * k * r)^(2*k) ≤
      (16384 * (k:ℝ) * r)^(2*k) * exp (-(k:ℝ)) := by
  have h₁ : (l:ℝ) ≤ 2^k := by
    exact_mod_cast hl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have h₂ : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self : k < 2^k).le
  have h₃ : (2:ℝ) * 2 * (648 * k * r)^2 ≤ (16384 * k * r)^2 * exp (-1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left exp_neg_one_lower (sq_nonneg _))
    nlinarith only [sq_nonneg ((k:ℝ)*r)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow,show -(k:ℝ) = k * (-1:ℝ) by ring,exp_nat_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₃ k

end QuantumSwitch.Gaussian
