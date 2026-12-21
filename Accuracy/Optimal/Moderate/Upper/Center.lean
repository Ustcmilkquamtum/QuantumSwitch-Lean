import Accuracy.Optimal.Moderate.Upper.Scores

/-! # Terms with one or two Bell centerings -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Upper
open Thresholds

set_option maxHeartbeats 1200000

variable {k n : ℕ} {L p ε : ℝ} (E : Band k n L p ε)
variable {R : Thresholds k} {H : Limits R n p} (D : Design H L)

namespace Design

include E D

theorem first_line {w A : ℝ} (hw : w ≤ A*p) (hw' : 0 ≤ w) :
    lineCost k n (R.cap 0) w (Real.exp (-(k:ℝ)) * w) ≤
      2*(10^47*A + 1/10^150 * w) := by
  have he : (n:ℝ) * Real.exp (-(k:ℝ)) ≤ 1/10^150 :=
    E.error_one.trans (mul_le_of_le_one_right (by positivity) E.unit)
  change 2 * (Flow.factor k (R.height 0) * w + n * (Real.exp (-(k:ℝ)) * w)) ≤ _
  rw [← mul_assoc (n : ℝ)]
  have hh : Flow.factor k (R.height 0) * w ≤ 10^47*A := by
    apply (mul_le_mul D.one hw hw' (mul_nonneg (by positivity) (zero_le_one.trans E.lower))).trans_eq
    rw [show (10:ℝ)^47 * L * (A*p) = 10^47*A*(L*p) by ring,E.prob,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hh
    (mul_le_mul_of_nonneg_right he hw')) (by norm_num)

theorem center_le : R.charge n H.g (2*p) (Real.exp (-(k:ℝ))) ≤ 10^100 := by
  have hp := E.positive
  have hp' := E.unit
  have h1 : lineCost k n (R.cap 0) (2*p) (Real.exp (-(k:ℝ)) * (2*p)) ≤ 10^49 :=
    (first_line E D (A:=2) le_rfl (by positivity)).trans (by linarith only [hp'])
  have h2 : (n:ℝ)^2 * Real.exp (-(k:ℝ)) ≤ 1 :=
    E.error_sq.trans ((mul_le_of_le_one_right (by positivity) hp').trans (by norm_num))
  let u := lineCost k n (R.cap 0) (2*p) (Real.exp (-(k:ℝ)) * (2*p))
  have hu : 0 ≤ u := by unfold u lineCost; positivity
  have hl : Flow.factor k (R.height 1)*u ≤ 10^47 * 10^49 :=
    mul_le_mul D.two h1 hu (by positivity)
  have hr : ((k : ℝ)+H.g)/k * u ≤ 129 * 10^49 :=
    mul_le_mul D.small h1 hu (by norm_num)
  have hs := mul_le_mul h2 (show 2*p ≤ 2 by linarith only [hp']) (by positivity) zero_le_one
  change 2 * (Flow.factor k (R.height 1)*u + n*(n*(Real.exp (-(k:ℝ))*(2*p)))) +
    2 * (((k : ℝ)+H.g)/k * u + n*(n*Real.exp (-(k:ℝ)))) ≤ _
  linarith only [hl,hr,h2,hs]

theorem debit_le : debit k * (R.charge n H.g (2*p) (Real.exp (-(k:ℝ))) +
    R.charge n H.g (2*p) (Real.exp (-(k:ℝ)))) ≤ 1/10^45 * p := by
  have hk : (k : ℝ)⁻¹ ≤ 1/10^150 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) E.large
  have h := center_le E D
  apply (mul_le_mul_of_nonneg_left (add_le_add h h) (debit_nonneg k)).trans
  rw [debit,pow_two]
  have hp := E.positive
  linarith only [hp,mul_le_mul hk E.floor (by positivity) (by positivity)]

theorem extra_le : (debit k)^2 * R.extraCharge n (10*ε) ≤ 1/10^100 * p := by
  have hp := E.positive
  have he := E.pos
  have h : 10*ε ≤ 1/10^190*p := by linarith only [hp,E.price]
  have hl : lineCost k n (R.cap 0) (10*ε) (Real.exp (-(k:ℝ)) * (10*ε)) ≤ 1/10^130 :=
    (first_line E D h (by positivity)).trans (by linarith only [h,E.unit])
  have hk := E.dim_pos
  have hn : (debit k)^2 * n ≤ 2*p := by
    rw [debit,E.slots]
    apply le_trans _ (mul_le_mul_of_nonneg_left E.floor (by norm_num))
    field_simp
    exact E.budget
  rw [extraCharge,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (debit k)^2 * n)).trans
  linarith only [hp,hn]

end Design

end QuantumSwitch.Accuracy.Optimal.Moderate.Upper
