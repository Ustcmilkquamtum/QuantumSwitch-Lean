import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The one-row profile in (86)–(88)

The sixth moment estimate is proved by first cancelling the small sine
factor against the numerator of the weighted ratio. This includes j = 1.
-/

namespace QuantumSwitch.Accuracy.TwoSided.SineProfile

open Real Finset

noncomputable section

/-- Values of the profile on the interval 0 to L. -/
def profile (L : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  c * (sin (π * j / (L + 1))) ^ 6

@[simp] theorem profile_zero (L : ℕ) (c : ℝ) : profile L c 0 = 0 := by
  simp [profile]

theorem sine_lower {X x a : ℝ} (hX : 0 < X) (ha : 0 ≤ a)
    (h : a ≤ x) (h' : a ≤ X - x) :
    2 * a / X ≤ sin (π * x / X) := by
  have side (y : ℝ) (hy : a ≤ y) (hY : 2 * y ≤ X) :
      2 * a / X ≤ sin (π * y / X) := by
    have hy0 := ha.trans hy
    have b := Real.le_sin_mul (x := 2 * y / X) (by positivity) ((div_le_one hX).mpr hY)
    rw [show π / 2 * (2 * y / X) = π * y / X by ring] at b
    exact (div_le_div_of_nonneg_right (by linarith) hX.le).trans b
  by_cases hhalf : 2 * x ≤ X
  · exact side x h hhalf
  · have b := side (X - x) h' (by linarith)
    rw [show π * (X - x) / X = π - π * x / X by field_simp, sin_pi_sub] at b
    exact b

theorem profile_pos {L j : ℕ} {c : ℝ} (hc : 0 < c) (hj : 1 ≤ j) (hjL : j ≤ L) :
    0 < profile L c j := by
  have hs : 0 < sin (π * j / (L + 1)) := by
    apply lt_of_lt_of_le _ (sine_lower (by positivity) (show (0 : ℝ) ≤ 1 by norm_num)
      (by exact_mod_cast hj) (by linarith [show (j : ℝ) ≤ L by exact_mod_cast hjL]))
    positivity
  unfold profile
  positivity

/-- At least half of the sites have sine at least one half. -/
theorem normalization_bound {L : ℕ} {c : ℝ}
    (hn : ∑ j ∈ Icc 1 L, profile L c j ^ 2 = 1) :
    (L : ℝ) * c ^ 2 ≤ 8192 := by
  let S := Icc (L / 4 + 1) (L - L / 4)
  have hcard : (L : ℝ) ≤ 2 * S.card := by
    norm_cast
    unfold S
    rw [Nat.card_Icc]
    omega
  have hS : S ⊆ Icc 1 L := by
    intro j hj
    obtain ⟨h, h'⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hlow (j : ℕ) (hj : j ∈ S) : c ^ 2 / 4096 ≤ profile L c j ^ 2 := by
    obtain ⟨h, h'⟩ := mem_Icc.mp hj
    have h1 : (L : ℝ) + 1 ≤ 4 * j := by exact_mod_cast (show L + 1 ≤ 4 * j by omega)
    have h2 : 4 * (j : ℝ) ≤ 3 * (L + 1) := by
      exact_mod_cast (show 4 * j ≤ 3 * (L + 1) by omega)
    have hX : 0 < (L : ℝ) + 1 := by positivity
    have hs := sine_lower hX (show (0 : ℝ) ≤ (L + 1) / 4 by positivity)
      (show ((L : ℝ) + 1) / 4 ≤ j by linarith) (by linarith)
    rw [show 2 * (((L : ℝ) + 1) / 4) / (L + 1) = 1 / 2 by field_simp; norm_num] at hs
    unfold profile
    rw [mul_pow, ← pow_mul]
    exact le_trans (le_of_eq (show c ^ 2 / 4096 = c ^ 2 * (1 / 2 : ℝ) ^ (6 * 2) by ring))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs _) (sq_nonneg _))
  have hsum : (S.card : ℝ) * (c ^ 2 / 4096) ≤ 1 := by
    calc
      _ = ∑ _j ∈ S, c ^ 2 / 4096 := by simp
      _ ≤ ∑ j ∈ S, profile L c j ^ 2 := sum_le_sum hlow
      _ ≤ ∑ j ∈ Icc 1 L, profile L c j ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hS (fun j _ _ => sq_nonneg _)
      _ = 1 := hn
  linarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg c), hsum]

private theorem sixth_pow_lipschitz {r : ℝ} (hr : 0 ≤ r) (hr3 : r ≤ 3) :
    |r ^ 6 - 1| ≤ 364 * |r - 1| := by
  have hm : 0 ≤ r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by positivity
  have hu : r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1 ≤ 364 := by
    linarith only [hr3, pow_le_pow_left₀ hr hr3 2, pow_le_pow_left₀ hr hr3 3,
      pow_le_pow_left₀ hr hr3 4, pow_le_pow_left₀ hr hr3 5]
  rw [show r ^ 6 - 1 = (r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) * (r - 1) by ring,
    abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

theorem weighted_step {s t c : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht3 : t ≤ 3 * s) (hc : c ≠ 0) :
    (c * s ^ 6) ^ 2 * |(c * t ^ 6) / (c * s ^ 6) - 1| ^ 6 ≤
      c ^ 2 * 364 ^ 6 * |t - s| ^ 6 := by
  have hrat := sixth_pow_lipschitz (div_nonneg ht hs.le) ((div_le_iff₀ hs).mpr ht3)
  rw [mul_div_mul_left _ _ hc, ← div_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hrat 6) (sq_nonneg _)).trans ?_
  rw [div_sub_one hs.ne', abs_div, abs_of_pos hs]
  calc
    _ = c ^ 2 * 364 ^ 6 * |t - s| ^ 6 * s ^ 6 := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hs1)

theorem sixth_moment {L : ℕ} {c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hn : ∑ j ∈ Icc 1 L, profile L c j ^ 2 = 1) :
    ∑ j ∈ Icc 1 L, profile L c j ^ 2 * |profile L c (j - 1) / profile L c j - 1| ^ 6 ≤
      8192 * (364 * π) ^ 6 * (L : ℝ)⁻¹ ^ 6 := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hX : 0 < (L : ℝ) + 1 := by positivity
  have step (j : ℕ) (hj : j ∈ Icc 1 L) :
      profile L c j ^ 2 * |profile L c (j - 1) / profile L c j - 1| ^ 6 ≤
        c ^ 2 * 364 ^ 6 * (π / L) ^ 6 := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
    have hj2 : (j : ℝ) ≤ L := by exact_mod_cast h2
    let s := sin (π * j / (L + 1))
    let t := sin (π * ((j : ℝ) - 1) / (L + 1))
    have hs : 2 * 1 / ((L : ℝ) + 1) ≤ s :=
      sine_lower hX zero_le_one hj1 (by linarith)
    have ht : 0 ≤ t := by
      have h := sine_lower hX (a := 0) le_rfl (x := (j : ℝ) - 1) (by linarith) (by linarith)
      simpa [t] using h
    have hdiff : |t - s| ≤ π / ((L : ℝ) + 1) := by
      have h := Real.abs_sin_sub_sin_le (π * ((j : ℝ) - 1) / (L + 1)) (π * j / (L + 1))
      rw [show π * ((j : ℝ) - 1) / (L + 1) - π * j / (L + 1) = -(π / (L + 1)) by ring,
        abs_neg, abs_of_pos (div_pos pi_pos hX)] at h
      exact h
    have ht3 : t ≤ 3 * s := by
      have hb := div_le_div_of_nonneg_right Real.pi_le_four hX.le
      have hs' : 4 / ((L : ℝ) + 1) ≤ 2 * s := by
        rw [show 4 / ((L : ℝ) + 1) = 2 * (2 * 1 / (L + 1)) by ring]
        exact mul_le_mul_of_nonneg_left hs zero_le_two
      linarith only [(abs_le.mp hdiff).2, hs', hb]
    have hd := hdiff.trans (div_le_div_of_nonneg_left pi_pos.le hL' (by linarith))
    unfold profile
    rw [Nat.cast_sub h1, Nat.cast_one]
    exact (weighted_step (lt_of_lt_of_le (by positivity) hs) (sin_le_one _) ht ht3 hc.ne').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd _) (by positivity))
  refine (sum_le_sum step).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ = ((L : ℝ) * c ^ 2) * ((364 * π) ^ 6 * (L : ℝ)⁻¹ ^ 6) := by ring
    _ ≤ _ := by
      rw [mul_assoc (8192 : ℝ)]
      exact mul_le_mul_of_nonneg_right (normalization_bound hn) (by positivity)

/-- The probability of an overflowing addition is of order L⁻¹³. -/
theorem endpoint {L : ℕ} {c : ℝ} (hL : 0 < L)
    (hn : ∑ j ∈ Icc 1 L, profile L c j ^ 2 = 1) :
    profile L c L ^ 2 ≤ 8192 * π ^ 12 * (L : ℝ)⁻¹ ^ 13 := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hX : 0 < (L : ℝ) + 1 := by positivity
  have hb : |sin (π * L / (L + 1))| ≤ π / L := by
    rw [show π * L / (L + 1) = π - π / (L + 1) by field_simp; ring, sin_pi_sub]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_of_pos (div_pos pi_pos hX)]
    exact div_le_div_of_nonneg_left pi_pos.le hL' (by linarith)
  have hc : c ^ 2 ≤ 8192 / L := by
    apply (le_div_iff₀ hL').mpr
    rw [mul_comm]
    exact normalization_bound hn
  unfold profile
  rw [mul_pow, ← pow_mul, show 6 * 2 = 12 by rfl, ← Even.pow_abs (by decide : Even 12)]
  exact (mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) hb 12) (by positivity)
    (by positivity)).trans (le_of_eq (by ring))

end

end QuantumSwitch.Accuracy.TwoSided.SineProfile
