import Accuracy.Optimal.Moderate.Upper.Model

/-! # Uniform full, failed and centered rectangle estimates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Upper
open Thresholds

set_option maxHeartbeats 1200000

variable {k n : ℕ} {L p ε : ℝ} (E : Band k n L p ε)
variable {R : Thresholds k} {H : Limits R n p} (D : Design H L)

namespace Design

include E D

theorem score {a w z A W Z : ℝ} (ha : a ≤ A) (hw : w ≤ W * p)
    (hz : z = Z * Real.exp (-(k:ℝ))) (ha' : 0 ≤ a) (hw' : 0 ≤ w) (hz' : 0 ≤ Z) :
    scoreCost k n H.g a w z z ≤
      4*A*(129*(W*p)+Z*(1/10^150*p)) + 2*Z*(1/10^150*p) := by
  have hp := E.positive
  have hA := ha'.trans ha
  have hW := hw'.trans hw
  have h1 := E.error_one
  have h2 := E.error_sq
  have h3 := D.small
  rw [scoreCost,hz,show (n:ℝ) * (Z * Real.exp (-(k:ℝ))) =
    Z * (n * Real.exp (-(k:ℝ))) by ring,
    show 2 * (n:ℝ) * n * (Z * Real.exp (-(k:ℝ))) =
      2 * Z * ((n:ℝ)^2 * Real.exp (-(k:ℝ))) by ring]
  gcongr

theorem whole : H.whole ≤ 10^6 * p := by
  have hp := E.positive
  have h := score E D D.width (w := 2*p) (W := 2) le_rfl
    (Z := 1) (one_mul _).symm (by positivity) (by positivity) (by norm_num)
  unfold Limits.whole cost
  linarith only [h,hp]

theorem failed_cost :
    failedCost k n H.g H.h H.rank (2*p) ≤ 1/10^32 * p := by
  have hp := E.positive
  have hr := H.rank_pos
  have h := score E D D.failed (w := 2*p) (W := 2) le_rfl
    (Z := 1) (one_mul _).symm (by unfold Thresholds.width; positivity)
    (by positivity) (by norm_num)
  unfold failedCost cost
  linarith only [h,hp,E.error_sq]

theorem full_charge :
    fullCharge k n H.g H.h (10*ε) (4 * Real.exp (-(k:ℝ))) ≤ 1/10^100 * p := by
  have hp := E.positive
  have he := E.pos
  have h := score E D D.width (w := 10*ε) (W := 1/10^190)
    (by linarith only [E.price,hp]) (Z := 4) rfl
    (by positivity) (by positivity) (by norm_num)
  unfold fullCharge
  linarith only [h,hp]

end Design

end QuantumSwitch.Accuracy.Optimal.Moderate.Upper
