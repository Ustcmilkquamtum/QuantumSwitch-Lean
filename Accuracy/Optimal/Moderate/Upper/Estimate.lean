import Accuracy.Optimal.Moderate.Upper.Center
import Accuracy.Optimal.Moderate.Upper.Price

/-! # Absorbing the timing, rank and centering errors -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Upper
open Thresholds

set_option maxHeartbeats 1200000

variable {k n : ℕ} {L p ε : ℝ} (E : Band k n L p ε)
variable {R : Thresholds k} {H : Limits R n p} (D : Design H L)

namespace Design

include E D

theorem backwards : H.backwards ε ≤ 1/10^28 * p := by
  have hr := E.root_le (E.timing_le (Flow.factor_pos _ _) D.one D.two)
  change debit k * (2 * Real.sqrt (2*ε) * Real.sqrt (R.price n p)) ≤ _ at hr
  unfold Limits.backwards Limits.losses Thresholds.adjustment
  linarith only [E.positive,hr,full_charge E D,debit_le E D,extra_le E D,failed_cost E D]

theorem half : H.halfPrice ε (1/10^12) ≤ 1/10^12 * p / 32 := by
  unfold Limits.halfPrice
  linarith only [E.positive,backwards E D,whole E D]

end Design

end QuantumSwitch.Accuracy.Optimal.Moderate.Upper
