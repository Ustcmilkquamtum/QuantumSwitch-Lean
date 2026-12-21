import Accuracy.Optimal.Moderate.Deep.Costs

/-! # Quantitative margins for the testing angle and simulation error -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open Prior Prior.Experiment Upper
variable {k n j : ℕ} {L p ε : ℝ} {R : Thresholds k}
namespace Deep

def angle (p : ℝ) := p / 10^20

def cap (L : ℝ) := 10^8 * L

def slack (p : ℝ) := p * angle p ^ 2 / 1000

end Deep

open Deep
namespace Upper.Band
variable (E : Band k n L p ε)

include E

theorem angle_pos : 0 < angle p := by
  have := E.positive
  unfold angle
  positivity

theorem angle_small : angle p * Prior.C^2 ≤ 1/2 := by
  unfold angle Prior.C
  linarith only [E.unit]

theorem cap_one : 1 ≤ cap L := by
  unfold cap
  linarith only [E.lower]

theorem angle_cap : angle p ^ 2 * cap L ^ 2 ≤ 1/1000 := by
  rw [← mul_pow]
  unfold angle cap
  rw [show p / 10^20 * (10^8*L) = L*p/10^12 by ring,E.prob]
  norm_num

theorem angle_sq : angle p ^ 2 ≤ 1 := by
  refine (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ E.cap_one (n:=2))).trans ?_
  exact E.angle_cap.trans (by norm_num)

theorem angle_cap_once : 2 * angle p ^ 2 * cap L ≤ 1/2 := by
  have hc : cap L ≤ cap L ^ 2 := le_self_pow₀ E.cap_one (by decide)
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (angle p)),E.angle_cap]

theorem slack_upper : slack p ≤ p/1000 := by
  unfold slack
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right E.positive.le E.angle_sq) (by norm_num)

theorem slack_floor : ((k:ℝ)^4)⁻¹ ≤ slack p := by
  have hk := E.dim_pos
  have hu : (10:ℝ)^43 ≤ k := le_trans (by norm_num) E.large
  unfold slack angle
  calc
    _ ≤ (k:ℝ)⁻¹ * ((k:ℝ)⁻¹/10^20)^2 / 1000 := by
      field_simp
      linarith
    _ ≤ _ := by
      have := E.positive
      gcongr <;> exact E.floor

theorem simulator : Prior.C^2 * (4*ε) ≤ slack p := by
  have hl := zero_lt_one.trans_le E.lower
  unfold slack angle Prior.C
  rw [E.inv]
  field_simp
  linarith only [E.small]

theorem simulator_unit : ε ≤ p := by
  exact E.price.trans (mul_le_of_le_one_left E.positive.le (by norm_num))


end Upper.Band
end QuantumSwitch.Accuracy.Optimal.Moderate
