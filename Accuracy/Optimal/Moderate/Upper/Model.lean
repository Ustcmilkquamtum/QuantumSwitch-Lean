import Accuracy.Optimal.Moderate.Upper.Band

/-! # Bounds required of the two retirement thresholds -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Upper
open Thresholds

set_option maxHeartbeats 1200000

variable {k n : ℕ} {L p ε : ℝ} (E : Band k n L p ε)

structure Design {k n : ℕ} {p : ℝ} {R : Thresholds k} (H : Limits R n p) (L : ℝ) : Prop where
  one : Flow.factor k (R.height 0) ≤ 10^47 * L
  two : Flow.factor k (R.height 1) ≤ 10^47
  width : ((k : ℝ)^2 + H.h) / (k : ℝ)^2 ≤ 2
  failed : Thresholds.width k H.h H.rank ≤ 1/10^37
  small : ((k : ℝ) + H.g) / k ≤ 129
  large : ((k : ℝ) + H.h) / k ≤ 130*L

namespace Design

variable {R : Thresholds k} {H : Limits R n p} (D : Design H L)
include D

theorem rate_bound : letterRate k H.rows ≤ 10^7 * L := by
  simp only [letterRate,Limits.rows,rowRate,show (1 : Lower.Bit) ≠ 0 by decide,
    ite_true,ite_false]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul D.large D.small (by positivity) ((by positivity : (0:ℝ) ≤ (k + H.h : ℝ)/k).trans
      D.large)) (by norm_num : (0:ℝ) ≤ 64)).trans
  linarith only [((by positivity : (0:ℝ) ≤ (k + H.h : ℝ)/k).trans D.large)]

end Design

end QuantumSwitch.Accuracy.Optimal.Moderate.Upper
