import Accuracy.Optimal.Moments.CountMoment

/-! # A threshold common to all outcomes of a directional measurement -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

def threshold : ℝ := 16 * (9^6 * Real.exp 1)
theorem threshold_pos : 0 < threshold := by unfold threshold; positivity

variable {k : ℕ} [NeZero k] {T : ℝ}

theorem tail_scale (k : ℕ) :
    9^(2*k) * (Real.exp (-(101*(k:ℝ))) * Real.exp k) ≤ 1 := by
  have h : (9:ℝ)^2 ≤ Real.exp 100 := by linarith [Real.add_one_le_exp 100]
  rw [← Real.exp_add,show -(101*(k:ℝ)) + k = -(k*100) by ring,Real.exp_neg,pow_mul,
    Real.exp_nat_mul,← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by positivity) h k)

omit [NeZero k] in
theorem threshold_cost (ht : 1 ≤ T) :
    threshold * (T*k^2) + k*(2*k+4*T*(101*k)) ≤
      (threshold+406)*(T*k^2) := by
  have h := mul_le_mul_of_nonneg_right ht (sq_nonneg (k:ℝ))
  linarith

theorem high_cost (ht : 1 ≤ T) :
    9^(2*k) * ((4*((k+1:ℕ):ℝ)^2 * T)^(k+1) * (9^(4*k) * Real.exp k) /
      (threshold * (T*k^2))^k) ≤ 16 * (T*k^2) := by
  have hp : 0 < T := by linarith
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hb : 4*((k+1:ℕ):ℝ)^2 * T ≤ 16*(T*k^2) := by
    push_cast
    have he : ((k:ℝ)+1)^2 ≤ (2*k)^2 := by gcongr; linarith
    nlinarith only [mul_le_mul_of_nonneg_right he hp.le]
  have hth := threshold_pos
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hb _) (by positivity)) (by positivity)).trans_eq ?_
  rw [threshold,pow_succ,pow_mul,pow_mul,show Real.exp k = Real.exp 1 ^ k by
    rw [← Real.exp_nat_mul,mul_one]]
  simp only [mul_pow,← pow_mul]
  ring

theorem residual_cost (ht : 1 ≤ T) :
    9^(2*k) * (4*k*T*Real.exp (-(101*k))*Real.exp k +
      (4*((k+1:ℕ):ℝ)^2 * T)^(k+1) * (9^(4*k) * Real.exp k) /
      (threshold * (T*k^2))^k) ≤ 20*(T*k^2) := by
  have hp : 0 < T := by linarith
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have ha := mul_le_mul_of_nonneg_left (tail_scale k) (show 0 ≤ 4*k*T by positivity)
  have hb := mul_le_mul_of_nonneg_right hk (show 0 ≤ 4*k*T by positivity)
  rw [mul_add]
  linarith only [ha,hb,high_cost (k := k) ht]

end QuantumSwitch.Accuracy.Optimal.Moments
