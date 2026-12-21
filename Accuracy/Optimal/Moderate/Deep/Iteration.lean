import Accuracy.Optimal.Moderate.Deep.Leak

/-! # Backward induction on the remaining number of expansions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open Prior Prior.Experiment Upper
variable {k n j : ℕ} {L p ε : ℝ} {R : Thresholds k}
def Deep.factor (k s : ℕ) : ℝ := 1 + (k:ℝ)^3 / 2^s

open Deep
namespace Upper.Band
variable (E : Band k n L p ε)

include E

theorem factor_end : factor k k.sqrt ≤ 2 := by
  unfold factor
  linarith only [(div_le_one (by positivity : (0:ℝ)<2^k.sqrt)).mpr E.deep_geometric]

theorem expand (s : ℕ) :
    p * cap L ^ (j+1) / 4 +
      angle p ^ 2 * (p * cap L ^ (j+2) * factor k s + p * cap L ^ (j+2) * factor k s) +
      p / 1000 ≤ p * cap L ^ (j+1) * factor k (s+1) := by
  have hp := E.positive
  have hc := E.cap_one
  have hd : p ≤ p * cap L ^ (j+1) := le_mul_of_one_le_right hp.le (one_le_pow₀ hc)
  have hf : 0 ≤ factor k s := by unfold factor; positivity
  have he := mul_le_mul_of_nonneg_right E.angle_cap_once
    (show 0 ≤ p * cap L ^ (j+1) * factor k s by positivity)
  have hx : factor k (s+1) = 1/2 + factor k s / 2 := by
    unfold factor
    rw [pow_succ]
    ring
  rw [hx,pow_succ (cap L) (j+1)]
  linarith only [he,hd,hp]

theorem iterate {D : Limits R n p} (hr : letterRate k D.rows ≤ 10^7*L)
    {V : ℝ} {O H : List Bool → ℝ} (h : Observations D ε (angle p) V O H)
    (s : ℕ) (w : List Bool) (hw : w.length+s ≤ k.sqrt+1) :
    O w ≤ p * cap L ^ (w.length+1) * factor k s := by
  induction s generalizing w with
  | zero =>
    have h1 := h.openBound w
    have h2 := E.depth_bound hr (show w.length ≤ k.sqrt+1 by omega)
    have hc := E.cap_one
    have hp := E.positive
    have h3 : (k:ℝ)^2 * Prior.C^2 / 4 ≤ factor k 0 := by
      have hx : (1024:ℝ) ≤ k := le_trans (by norm_num) E.large
      unfold Prior.C factor
      norm_num
      linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h3
      (show 0 ≤ p * cap L ^ (w.length+1) by positivity)]
  | succ s ih =>
    have hj : w.length ≤ k.sqrt+1 := by omega
    have h1 := (h.closeBound w).trans (E.depth_bound hr hj)
    have h2 (b : Bool) : O (b::w) ≤ p * cap L ^ (w.length+2) * factor k s :=
      ih (b::w) (by simp only [List.length_cons]; omega)
    exact (h.step w).trans ((add_le_add
      (add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add (h2 true) (h2 false))
        (sq_nonneg _))) (E.running_leak hj)).trans (E.expand s))


end Upper.Band
end QuantumSwitch.Accuracy.Optimal.Moderate
