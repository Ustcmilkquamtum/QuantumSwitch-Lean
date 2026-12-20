import Paper.Lower.Sharp.Window

/-! # Removing the logarithmic window tail after the polynomial losses -/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Estimate

variable {d q r : ℕ → ℕ} {C δ : ℝ}

theorem doubled_window (hc : 0 ≤ C) {k : ℕ} (r q : ℕ) (hk : 0 < k)
    (hl : 7 / Real.log 2 ≤ Real.log k) :
    (k:ℝ)^7 ≤ (2:ℝ)^(window C k r q + 1) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : 0 ≤ Real.log k := le_trans (by positivity) hl
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have hg := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hl) hn
  have hx := mul_le_mul_of_nonneg_right (window_log hc k r q) hp.le
  push_cast at hx
  linarith only [hx,hg]

theorem window_tail (hd : Tendsto d atTop atTop) (hc : 0 ≤ C) :
    Tendsto (fun n => (d n:ℝ)^6 * (1/2:ℝ)^(window C (d n) (r n) (q n))) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hu := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hd).const_mul 2
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_ge_atTop (7 / Real.log 2))] with n hn hlog
  have he := doubled_window hc (r n) (q n) hn hlog
  rw [pow_succ] at he
  change _ ≤ 2 * (1 / (d n:ℝ))
  rw [one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),← pow_succ,mul_comm (2:ℝ)]
  exact he

theorem scaled_tail (hd : Tendsto d atTop atTop) (hc : 0 ≤ C) :
    Tendsto (fun n => (d n:ℝ)^6 * tailCost C (d n) (window C (d n) (r n) (q n)))
      atTop (𝓝 0) := by
  have he := (tendsto_pow_const_mul_const_pow_of_lt_one 6
    (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num))).comp hd
  have hu := (window_tail (r := r) (q := q) hd hc).add (he.const_mul (2*C))
  rw [mul_zero,add_zero] at hu
  refine hu.congr ?_
  intro n
  change _ + 2*C * ((d n:ℝ)^6 * Real.exp (-1)^(d n)) = _
  rw [tailCost,← Real.exp_nat_mul,mul_neg_one]
  ring

theorem tail_zero (h : Subquadratic d q) (hc : 0 ≤ C) (ht : 0 < δ)
    (hr : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 δ)) :
    Tendsto (fun n => 32 * (1 + (q n:ℝ)/r n)^2 * (q n:ℝ)^2 *
      tailCost C (d n) (window C (d n) (r n) (q n))) atTop (𝓝 0) := by
  have hd := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h.dim
  have hs := (hd.add (h.scaled ht hr)).pow 2
  have he := ((hs.const_mul 32).mul (h.ratio.pow 2)).mul
    (scaled_tail (r := r) (q := q) h.dim hc)
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [h.dim.eventually (eventually_gt_atTop 0)] with n hn
  change 32 * (1/(d n:ℝ) + (q n:ℝ)/r n/d n)^2 * ((q n:ℝ)/(d n:ℝ)^2)^2 *
    ((d n:ℝ)^6 * tailCost C _ _) = _
  rw [← add_div,div_pow,div_pow]
  have hnd : (d n:ℝ) ≠ 0 := by positivity
  field_simp

end QuantumSwitch.Paper.Lower.Sharp
