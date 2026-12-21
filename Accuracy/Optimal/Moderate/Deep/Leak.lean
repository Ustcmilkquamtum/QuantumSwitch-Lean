import Accuracy.Optimal.Moderate.Deep.Small

/-! # Uniform loss for a normalized application of integration by parts -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open Prior Prior.Experiment Upper
variable {k n j : ℕ} {L p ε : ℝ} {R : Thresholds k}
open Deep
namespace Upper.Band
variable (E : Band k n L p ε)

include E

theorem guard_sum {a : ℕ} (ha : a ≤ 8) (hj : j+1 ≤ 2*k.sqrt+5) :
    (k:ℝ)^a * (leak k n j + 2*((k:ℝ)^2 * leak k n (j+1))) ≤ slack p := by
  have hu := leak_nonneg k n j
  have hv := leak_nonneg k n (j+1)
  have h1 := E.dim
  have h3 : 3 ≤ (k:ℝ) := le_trans (by norm_num) E.dim64
  have hm := (leak_mono (k := k) (n := n) (Nat.le_succ j)).trans
    (le_mul_of_one_le_left hv (one_le_pow₀ E.dim (n:=2)))
  calc
    _ ≤ (k:ℝ)^8 * (3*((k:ℝ)^2*leak k n (j+1))) := by
      exact mul_le_mul (pow_le_pow_right₀ E.dim ha) (by linarith only [hm])
        (by positivity) (by positivity)
    _ ≤ (k:ℝ)^8 * (k*((k:ℝ)^2*leak k n (j+1))) := by gcongr
    _ = (k:ℝ)^11 * leak k n (j+1) := by ring
    _ ≤ _ := (E.guard hj).trans E.slack_floor

theorem initial_leak :
    (k:ℝ)^4 * (leak k n 0 + (k:ℝ)^2 * leak k n 1) ≤ slack p := by
  apply le_trans _ (E.guard_sum (a := 4) (j := 0) (by decide) (by omega))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := mul_nonneg (sq_nonneg (k:ℝ)) (leak_nonneg k n 1)
  linarith

theorem running_leak (hj : j ≤ k.sqrt+1) :
    (k:ℝ)^8 * (leak k n (2*j+2) + 2*((k:ℝ)^2 * leak k n (2*j+3))) ≤ p/1000 :=
  (E.guard_sum (j := 2*j+2) (by decide) (by omega)).trans E.slack_upper

theorem depth_bound {D : Limits R n p} (hr : letterRate k D.rows ≤ 10^7*L)
    (hj : j ≤ k.sqrt+1) : D.depth j ≤ p * cap L ^ (j+1) / 4 := by
  have hs := (E.tail hj).trans (E.slack_floor.trans E.slack_upper)
  have hc := E.cap_one
  have hp := E.positive
  have hm := one_le_pow₀ hc (n:=j+1)
  have hu : letterRate k D.rows ^ (j+1) ≤ cap L ^ (j+1) / 10 := by
    rw [pow_succ,pow_succ,le_div_iff₀ (by norm_num),mul_assoc]
    have h := letterRate_nonneg k D.rows
    have h10 : letterRate k D.rows * 10 ≤ cap L := by
      unfold cap
      linarith
    have hl : letterRate k D.rows ≤ cap L := by linarith
    exact mul_le_mul (pow_le_pow_left₀ h hl _) h10 (by positivity) (by positivity)
  unfold Limits.depth
  linarith only [mul_le_mul_of_nonneg_left hu hp.le,hs,
    mul_le_mul_of_nonneg_left hm hp.le,hp]


end Upper.Band
end QuantumSwitch.Accuracy.Optimal.Moderate
