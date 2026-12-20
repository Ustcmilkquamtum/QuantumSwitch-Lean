import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The dimension ratio in (87)

The signed terms are retained until the two harmonic sums have been
subtracted. All estimates apply both to an occupied tuple and to a tuple
obtained by adding one box to an occupied predecessor.
-/

namespace QuantumSwitch.Accuracy.TwoSided.WeylRatio

open Real Finset

noncomputable section

/-- The harmonic sum indexed by distances along one side of the row. -/
def harmonicSum (n : ℕ) : ℝ := ∑ j ∈ range n, ((j : ℝ) + 1)⁻¹

/-- Harmonic estimates at the two endpoints, including zero. -/
theorem harmonic_bounds (n : ℕ) :
    log ((n : ℝ) + 1) ≤ harmonicSum n ∧
    harmonicSum n ≤ 1 + log ((n : ℝ) + 1) - ((n : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp [harmonicSum]
  | succ n ih =>
    have h : 0 < (n : ℝ) + 1 := by positivity
    have h' : 0 < (n : ℝ) + 1 + 1 := by positivity
    have hu := log_le_sub_one_of_pos (div_pos h' h)
    have hl := log_le_sub_one_of_pos (div_pos h h')
    rw [log_div h'.ne' h.ne', show ((n : ℝ) + 1 + 1) / (n + 1) - 1 =
      ((n : ℝ) + 1)⁻¹ by field_simp; ring] at hu
    rw [log_div h.ne' h'.ne', show ((n : ℝ) + 1) / (n + 1 + 1) - 1 =
      -((n : ℝ) + 1 + 1)⁻¹ by field_simp; ring] at hl
    rw [Nat.cast_succ, harmonicSum, sum_range_succ, ← harmonicSum]
    constructor <;> linarith only [hu, hl, ih.1, ih.2]

/-- bᵢ for a row with l rows on the left and r on the right. -/
def rowWeight (l r : ℕ) : ℝ :=
  1 + |log (((l : ℝ) + 1) / (r + 1))|

theorem rowWeight_ge_one (l r : ℕ) : 1 ≤ rowWeight l r :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem harmonic_cancel (l r : ℕ) : |harmonicSum r - harmonicSum l| ≤ rowWeight l r := by
  obtain ⟨hr,hr'⟩ := harmonic_bounds r
  obtain ⟨hl,hl'⟩ := harmonic_bounds l
  have h₁ : 0 ≤ ((l : ℝ) + 1)⁻¹ := by positivity
  have h₂ : 0 ≤ ((r : ℝ) + 1)⁻¹ := by positivity
  rw [rowWeight, log_div (by positivity) (by positivity)]
  have h := le_abs_self (log ((l : ℝ) + 1) - log ((r : ℝ) + 1))
  have h' := neg_le_abs (log ((l : ℝ) + 1) - log ((r : ℝ) + 1))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem log_remainder {z : ℝ} (hz : |z| ≤ 1 / 2) :
    |-log (1 - z) - z| ≤ 2 * z ^ 2 := by
  have hp : 0 < 1 - z := by linarith [(abs_le.mp hz).2]
  have hl := log_le_sub_one_of_pos hp
  have hu := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hu
  have hD : (1 - z)⁻¹ - 1 - z ≤ 2 * z ^ 2 := by
    rw [show (1 - z)⁻¹ - 1 - z = z ^ 2 / (1 - z) by field_simp; ring]
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hz).2 (sq_nonneg z)]
  rw [abs_of_nonneg (by linarith only [hl] : 0 ≤ -log (1 - z) - z)]
  linarith only [hu, hD]

private theorem gap_lower {L k x y : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hxy : |x - y| ≤ L) (hy : 4 * L * k ≤ |y|) : 3 * L * k ≤ |x| := by
  have h := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h
  linarith only [h, hxy, hy, mul_le_mul_of_nonneg_left hk (show 0 ≤ L by linarith)]

private theorem reciprocal_small {L k x : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hx : 3 * L * k ≤ |x|) : |x⁻¹| ≤ 1 / 2 := by
  rw [abs_inv, ← one_div, div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

/-- The error is bounded by a telescoping sequence. Both signs of the
distance are allowed. -/
theorem term_bound {L k x y : ℝ} (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hxy : |x - y| ≤ L) (hy : 4 * L * k ≤ |y|) :
    |-log (1 - x⁻¹) - y⁻¹| ≤ L⁻¹ * (k⁻¹ - (k + 1)⁻¹) := by
  have hL' : 0 < L := by linarith
  have hk' : 0 < k := by linarith
  have hx := gap_lower hL hk hxy hy
  have hx' : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hx)
  have hy' : y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hy)
  have h1 : |-log (1 - x⁻¹) - x⁻¹| ≤ 2 / (3 * L * k) ^ 2 := by
    refine (log_remainder (reciprocal_small hL hk hx)).trans ?_
    rw [inv_pow, ← div_eq_mul_inv, ← sq_abs x]
    exact div_le_div_of_nonneg_left zero_le_two (by positivity)
      (pow_le_pow_left₀ (by positivity) hx _)
  have h2 : |x⁻¹ - y⁻¹| ≤ L / ((3 * L * k) * (4 * L * k)) := by
    rw [show x⁻¹ - y⁻¹ = (y - x) / (x * y) by field_simp, abs_div,
      abs_mul, abs_sub_comm y x]
    exact div_le_div₀ hL'.le hxy (by positivity) (by gcongr)
  have ha := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [sub_add_sub_cancel] at ha
  refine ha.trans ?_
  field_simp
  nlinarith only [hL, hk, mul_le_mul_of_nonneg_left hk hL'.le]

/-- Multiplicative Weyl factors for one side. The gap function is signed. -/
def sideRatio (x : ℕ → ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (1 - (x j)⁻¹)⁻¹

def GapBound (L sign : ℝ) (x : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ j < n, |x j - sign * (4 * L + 1) * ((j : ℝ) + 1)| ≤ L

theorem side_estimate {L sign : ℝ} (hL : 1 ≤ L) (hs : sign = 1 ∨ sign = -1)
    (x : ℕ → ℝ) (n : ℕ) (hx : GapBound L sign x n) :
    0 < sideRatio x n ∧
    |log (sideRatio x n) - sign * (4 * L + 1)⁻¹ * harmonicSum n| ≤
      L⁻¹ * (1 - ((n : ℝ) + 1)⁻¹) := by
  have hL' : 0 < L := by linarith
  induction n with
  | zero => simp [sideRatio, harmonicSum]
  | succ n ih =>
    obtain ⟨hr, he⟩ := ih (fun j hj => hx j (by omega))
    have hk : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hy : 4 * L * ((n : ℝ) + 1) ≤ |sign * (4 * L + 1) * ((n : ℝ) + 1)| := by
      rw [abs_mul, abs_mul, show |sign| = 1 by rcases hs with h | h <;> simp [h],
        abs_of_pos (show 0 < 4 * L + 1 by positivity), abs_of_pos (show 0 < (n : ℝ) + 1 by positivity),
        one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hx' := hx n (by omega)
    have hterm := term_bound hL hk hx' hy
    have hp : 0 < 1 - (x n)⁻¹ := by
      have ha := reciprocal_small hL hk (gap_lower hL hk hx' hy)
      linarith only [(abs_le.mp ha).2]
    have hsign : sign⁻¹ = sign := by rcases hs with h | h <;> simp [h]
    rw [mul_inv, mul_inv, hsign] at hterm
    rw [sideRatio, prod_range_succ, ← sideRatio]
    refine ⟨mul_pos hr (inv_pos.mpr hp), ?_⟩
    rw [log_mul hr.ne' (inv_pos.mpr hp).ne', log_inv, harmonicSum, sum_range_succ,
      ← harmonicSum, Nat.cast_succ]
    have ha := (abs_add_le _ _).trans (add_le_add he hterm)
    convert ha using 1
    · congr 1
      ring
    · ring

/-- The last bound in (87). Neither side introduces a log d loss in the
middle rows. -/
theorem ratio_bound {L : ℝ} (hL : 1 ≤ L) (x y : ℕ → ℝ) (l r : ℕ)
    (hx : GapBound L (-1) x l) (hy : GapBound L 1 y r) :
    0 < sideRatio x l * sideRatio y r ∧
    |log (sideRatio x l * sideRatio y r)| ≤ 3 * rowWeight l r / L := by
  have hL' : 0 < L := by linarith
  obtain ⟨hl,el⟩ := side_estimate hL (Or.inr rfl) x l hx
  obtain ⟨hr,er⟩ := side_estimate hL (Or.inl rfl) y r hy
  refine ⟨mul_pos hl hr, ?_⟩
  have haux (n : ℕ) : L⁻¹ * (1 - ((n : ℝ) + 1)⁻¹) ≤ L⁻¹ :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hc : |(4 * L + 1)⁻¹ * (harmonicSum r - harmonicSum l)| ≤ L⁻¹ * rowWeight l r := by
    rw [abs_mul, abs_of_pos (show 0 < (4 * L + 1)⁻¹ by positivity)]
    exact mul_le_mul (inv_anti₀ hL' (by linarith)) (harmonic_cancel l r) (abs_nonneg _)
      (by positivity)
  have ha := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (el.trans (haux l)) (er.trans (haux r)))) hc)
  rw [log_mul hl.ne' hr.ne']
  refine le_trans (le_of_eq ?_) (ha.trans ?_)
  · congr 1
    ring
  · rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left (rowWeight_ge_one l r)
      (show 0 ≤ L⁻¹ by positivity)]

end

end QuantumSwitch.Accuracy.TwoSided.WeylRatio
