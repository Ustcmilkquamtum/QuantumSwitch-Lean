import Accuracy.Lower.Rare.Small

/-! # A single exponential bound for the three truncation errors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Filter Topology

def decay (θ : ℝ) (k : ℕ) := Real.exp (-(θ * k))

theorem decay_pos (θ : ℝ) (k : ℕ) : 0 < decay θ k := Real.exp_pos _

theorem decay_geometric {θ : ℝ} {k j : ℕ} (h : 2*θ*k ≤ j) :
    (1/2:ℝ)^j ≤ decay θ k := by
  have hp : 1/2 ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  refine (pow_le_pow_left₀ (by norm_num) hp j).trans ?_
  rw [← Real.exp_nat_mul,decay,Real.exp_le_exp]
  linarith only [h]

theorem decay_eventually {γ θ : ℝ} (hg : 0 < γ) (ht : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, 10^10 * (k:ℝ)^20 * decay θ k ≤ slack * γ^2 := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one 20
    (Real.exp_pos (-θ)).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hz := hh.const_mul ((10:ℝ)^10)
  rw [mul_zero] at hz
  have hp : 0 < slack * γ^2 := mul_pos slack_pos (sq_pos_of_pos hg)
  filter_upwards [hz.eventually (gt_mem_nhds hp)] with k hk
  change 10^10 * ((k:ℝ)^20 * Real.exp (-θ)^k) < slack * γ^2 at hk
  rw [← Real.exp_nat_mul,mul_neg,mul_comm (k:ℝ) θ,← mul_assoc] at hk
  exact hk.le

end QuantumSwitch.Accuracy.Lower.Rare
