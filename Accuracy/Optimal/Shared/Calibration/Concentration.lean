import Accuracy.Optimal.Shared.Calibration.Place
import Accuracy.Optimal.Shared.Calibration.TupleMoment

/-!
# Concentration for arbitrary separated measurable sets of rotations

Only the auxiliary cutoff is differentiated. In particular the
events and the statistic defining them need no smoothness.
-/

open Matrix QIT MeasureTheory Metric
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n m : ℕ}
  {A D : Set (Orient T n)}

theorem separated {r : ℝ} (hr : 0 < r) (hm : 0 < m)
    (ha : MeasurableSet A) (hd : MeasurableSet D)
    (hs : ∀ p ∈ A, ∀ q ∈ D, 4*r ≤ gap p q) :
    (draws T n).real A * (draws T n).real D ≤
      (tensorCost n * (r⁻¹)^2 * m / Fintype.card T)^m := by
  rcases A.eq_empty_or_nonempty with h|h
  · rw [h,measureReal_empty,zero_mul]
    unfold tensorCost
    positivity
  obtain ⟨F,hc,hl,_,he,hsupp⟩ := Lower.Frame.smooth_cutoff (point '' A) hr
  have hz (q : Orient T n) (hq : q ∈ D) : F (point q) = 0 := by
    by_contra hw
    have hi : infDist (point q) (point '' A) ≤ 3*r :=
      hsupp (subset_closure (show point q ∈ Function.support F from hw))
    have hj : 4*r ≤ infDist (point q) (point '' A) := by
      refine (le_infDist (h.image _)).mpr ?_
      rintro _ ⟨p,hp,rfl⟩
      rw [dist_comm]
      exact hs p hp q hq
    linarith
  have hF := selective_of_smooth hc hl
  refine le_trans ?_ (hF.pair_moment (by exact inv_nonneg.mpr hr.le) hm)
  let μ := (draws T n).prod (draws T n)
  have h₂ : Continuous (fun p : Orient T n × Orient T n =>
      |F (point p.2) - F (point p.1)|^(2*m)) :=
    ((hF.1.comp continuous_snd).sub (hF.1.comp continuous_fst)).abs.pow _
  have h₃ : Integrable (fun p : Orient T n × Orient T n =>
      |F (point p.2) - F (point p.1)|^(2*m)) μ :=
    h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : Integrable ((A ×ˢ D).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (ha.prod hd)
  have h₀ : (∫ p, (A ×ˢ D).indicator (fun _ => (1:ℝ)) p ∂μ) =
      (draws T n).real A * (draws T n).real D := by
    rw [integral_indicator (ha.prod hd),setIntegral_const,smul_eq_mul,mul_one]
    simp [μ,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rw [← h₀]
  apply integral_mono h₁ h₃
  intro z
  dsimp only
  by_cases hy : z ∈ A ×ˢ D
  · rw [Set.indicator_of_mem hy,he _ ⟨z.1,hy.1,rfl⟩,hz z.2 hy.2]
    simp
  · rw [Set.indicator_of_notMem hy]
    positivity

def spread (n : ℕ) := 8 * Real.sqrt (tensorCost n)

theorem spread_pos (n : ℕ) : 0 < spread n :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (tensorCost_pos n))

theorem separated_rate (hm : 0 < m) (ha : MeasurableSet A) (hd : MeasurableSet D)
    (hs : ∀ p ∈ A, ∀ q ∈ D,
      spread n * Real.sqrt (m / (Fintype.card T:ℝ)) ≤ gap p q) :
    (draws T n).real A * (draws T n).real D ≤ Real.exp (-(m:ℝ)) := by
  let r := 2 * Real.sqrt (tensorCost n) * Real.sqrt (m / (Fintype.card T:ℝ))
  have hc := tensorCost_pos n
  have hr : 0 < r := by unfold r; positivity
  have h₀ : 4*r = spread n * Real.sqrt (m / (Fintype.card T:ℝ)) := by
    unfold spread r
    ring
  refine (separated hr hm ha hd (fun p hp q hq => h₀.trans_le (hs p hp q hq))).trans ?_
  have he : tensorCost n * r⁻¹ ^ 2 * m / Fintype.card T = 1/4 := by
    unfold r
    rw [inv_pow,mul_pow,mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he,Real.exp_neg,show Real.exp m = Real.exp 1 ^ m by simp,← inv_pow,inv_eq_one_div]
  exact pow_le_pow_left₀ (by norm_num)
    (one_div_le_one_div_of_le (Real.exp_pos _) (by
      have h := Real.exp_bound_div_one_sub_of_interval (x := (1:ℝ)/2) (by norm_num) (by norm_num)
      rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,Real.exp_add]
      nlinarith [Real.exp_pos ((1:ℝ)/2)])) _

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
