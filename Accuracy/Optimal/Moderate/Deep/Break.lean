import Accuracy.Optimal.Moderate.Deep.Iteration

/-! # Incompatible first coefficients -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open Prior Prior.Experiment Upper
variable {k n j : ℕ} {L p ε : ℝ} {R : Thresholds k}
open Deep
namespace Upper.Band
variable (E : Band k n L p ε)

include E

variable {D : Limits R n p} {V : ℝ} {O H : List Bool → ℝ}

theorem first_upper (hr : letterRate k D.rows ≤ 10^7*L)
    (h : Observations D ε (angle p) V O H) : O [] ≤ p/16 := by
  have hp := E.positive
  have hc := E.cap_one
  have hb (b : Bool) : O [b] ≤ p * cap L ^ 2 * 2 :=
    (E.iterate hr h k.sqrt [b] (by simp; omega)).trans
      (mul_le_mul_of_nonneg_left E.factor_end (by positivity))
  have hi := (h.step []).trans
    (add_le_add (add_le_add h.first (mul_le_mul_of_nonneg_left
      (add_le_add (hb true) (hb false)) (sq_nonneg _))) (E.running_leak (j:=0) (by omega)))
  linarith only [hi,hp,mul_le_mul_of_nonneg_left E.angle_cap hp.le]

theorem first_lower (h : Observations D ε (angle p) V O H) : p/16 < O [] := by
  have hp := E.positive
  have ha := E.angle_pos
  have hl := h.visible
  have hu := h.initial
  have he := E.initial_leak
  have hs := E.simulator
  unfold slack at he hs
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (angle p))
  linarith only [hl,hu,he,hs,mul_pos hp (sq_pos_of_pos ha)]

theorem contradiction (hr : letterRate k D.rows ≤ 10^7*L)
    (h : Observations D ε (angle p) V O H) : False :=
  (E.first_lower h).not_ge (E.first_upper hr h)


end Upper.Band
end QuantumSwitch.Accuracy.Optimal.Moderate
