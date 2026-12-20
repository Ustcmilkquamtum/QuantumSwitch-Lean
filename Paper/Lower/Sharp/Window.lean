import Paper.Lower.Estimate.Parameters
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The logarithmically enlarged Young window from P.S3.4 -/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Estimate

/-- The manuscript uses lengths strictly less than the ceiling. In the
finite inequalities the window keeps lengths at most this number. -/
def window (C : ℝ) (d r q : ℕ) : ℕ :=
  ⌈64 * (C+1) * (Real.sqrt q + (q:ℝ) / r) + Real.log d ^ 2⌉₊ - 1

theorem window_wide (C : ℝ) (d r q : ℕ) :
    Environment.Wide C q r (window C d r q + 1) := by
  unfold Environment.Wide window
  refine le_trans (le_add_of_nonneg_right (sq_nonneg (Real.log d))) ?_
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))

theorem window_log {C : ℝ} (hc : 0 ≤ C) (d r q : ℕ) :
    Real.log d ^ 2 ≤ ((window C d r q + 1 : ℕ):ℝ) := by
  unfold window
  refine (le_add_of_nonneg_left (show 0 ≤ 64 * (C+1) *
    (Real.sqrt q + (q:ℝ)/r) by positivity)).trans ?_
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))

theorem window_le {C : ℝ} (hc : 0 ≤ C) (d r q : ℕ) :
    (window C d r q:ℝ) ≤ 64 * (C+1) * (Real.sqrt q + (q:ℝ) / r) + Real.log d ^ 2 := by
  let x := 64 * (C+1) * (Real.sqrt q + (q:ℝ) / r) + Real.log d ^ 2
  have hx : 0 ≤ x := by unfold x; positivity
  change ((⌈x⌉₊-1 : ℕ):ℝ) ≤ x
  by_cases hz : ⌈x⌉₊ = 0
  · simpa [hz] using hx
  rw [Nat.cast_sub (show 1 ≤ ⌈x⌉₊ by omega),Nat.cast_one]
  exact (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hx)).le

variable {d q r : ℕ → ℕ} {δ η τ C ε : ℝ}

theorem log_square_zero (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => Real.log (d n) ^ 2 / (d n:ℝ)) atTop (𝓝 0) := by
  have he := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simp only [one_mul,add_zero] at he
  exact he.comp (tendsto_natCast_atTop_atTop.comp hd)

theorem window_ratio (h : Subquadratic d q) (hc : 0 ≤ C) (ht : 0 < δ)
    (hr : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 δ)) :
    Tendsto (fun n => (window C (d n) (r n) (q n) : ℝ) / r n) atTop (𝓝 0) := by
  have ha := ((h.sqrt_zero.add (h.scaled ht hr)).const_mul (64*(C+1))).add (log_square_zero h.dim)
  simp only [add_zero,mul_zero] at ha
  have hb := ha.div hr ht.ne'
  rw [zero_div] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Filter.Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [h.dim.eventually (eventually_gt_atTop 0)] with n hn
  change _ ≤ (64*(C+1)*(Real.sqrt (q n) / d n + (q n:ℝ) / r n / d n) +
    Real.log (d n)^2 / d n) / ((r n:ℝ) / d n)
  rw [← add_div,← mul_div_assoc,← add_div,div_div_div_cancel_right₀ (by positivity : (d n:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (window_le hc _ _ _) (by positivity)

theorem admissible (h : Subquadratic d q) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hη : 0 < η) (hη' : η ≤ 1) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (ht : 0 < δ) (ht' : δ ≤ 1) :
    ∀ᶠ n in atTop, let r := fraction d δ n
                   1000 ≤ r ∧ r ≤ d n ∧
                     Admissible ε η τ C (d n) r (q n) (window C (d n) r (q n)) := by
  have hr := fraction_large h.dim ht
  have hj := window_ratio h hc ht (fraction_ratio h.dim ht)
  filter_upwards [hr.eventually (eventually_ge_atTop 1000),
    hj.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hwidth
  exact ⟨hn,fraction_le d ht' n,he,hη,hη',hτ,hτ',by omega,h.budget n,
    window_wide _ _ _ _,hwidth.le⟩

end QuantumSwitch.Paper.Lower.Sharp
