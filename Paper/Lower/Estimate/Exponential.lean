import Paper.Lower.Estimate.Scaling

/-! # Both exceptional probabilities absorb the polynomial losses -/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Estimate

variable {d q r j : ℕ → ℕ} {t : ℝ}

theorem tail_scaled (C : ℝ) (ht : 0 < t) (hd : Tendsto d atTop atTop)
    (hj : Tendsto j atTop atTop)
    (hjd : Tendsto (fun n => (j n:ℝ) / d n) atTop (𝓝 (t^2))) :
    Tendsto (fun n => (d n:ℝ)^6 * tailCost C (d n) (j n)) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 6
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hj
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one 6
    (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num))).comp hd
  have h₃ := (h₁.div (hjd.pow 6) (by positivity)).add (h₂.const_mul (2*C))
  rw [zero_div,mul_zero,add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with n hn
  change (j n:ℝ)^6 * (1/2:ℝ)^(j n) / ((j n:ℝ) / d n)^6 +
    2*C * ((d n:ℝ)^6 * Real.exp (-1)^(d n)) = _
  rw [tailCost,← Real.exp_nat_mul,mul_neg_one,div_pow (j n:ℝ) (d n:ℝ),div_div_eq_mul_div]
  have hnj : (j n:ℝ) ≠ 0 := by positivity
  field_simp

theorem Subquadratic.tail_zero (h : Subquadratic d q) (C : ℝ) (ht : 0 < t)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 t))
    (hj : Tendsto j atTop atTop)
    (hjd : Tendsto (fun n => (j n:ℝ) / d n) atTop (𝓝 (t^2))) :
    Tendsto (fun n => 32 * (1 + (q n:ℝ)/r n)^2 * (q n:ℝ)^2 * tailCost C (d n) (j n))
      atTop (𝓝 0) := by
  have hd := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h.dim
  have hs := (hd.add (h.scaled ht hrd)).pow 2
  have he := ((hs.const_mul 32).mul (h.ratio.pow 2)).mul (tail_scaled C ht h.dim hj hjd)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [h.dim.eventually (eventually_gt_atTop 0)] with n hn
  change 32 * (1/(d n:ℝ) + (q n:ℝ)/r n/d n)^2 * ((q n:ℝ)/(d n:ℝ)^2)^2 *
    ((d n:ℝ)^6 * tailCost C (d n) (j n)) = _
  rw [← add_div,div_pow,div_pow]
  have hnd : (d n:ℝ) ≠ 0 := by positivity
  field_simp

end QuantumSwitch.Paper.Lower.Estimate
