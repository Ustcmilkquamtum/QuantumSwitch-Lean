import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for density matrix exponentiation

Here a = 1/d is the nonzero eigenvalue of the program state. All angular
estimates hold globally for h ≥ 0. In particular, no small-angle hypothesis
is required when the step count is rounded up.
-/

namespace QuantumSwitch.DME

open Real

noncomputable section

/-- The quadratic envelope follows from the cubic inequality up to 3 and
from the global sine lower bound afterwards. -/
theorem sin_error {x : ℝ} (hx : 0 ≤ x) : x - sin x ≤ x^2 / 2 := by
  by_cases h : x ≤ 3
  · nlinarith [sin_ge_sub_cube hx, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]
  · nlinarith [neg_one_le_sin x, sq_nonneg (x - 3)]

/-- Coefficient of the first commutator in the residual. -/
def mismatch (a h : ℝ) := sin (h * a) - sin (2 * h) * (a / 2)

theorem mismatch_bound {a h : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) :
    |mismatch a h| ≤ h^2 * a := by
  have h₁ : h * a - sin (h * a) ≤ h^2 * a := by
    refine (sin_error (mul_nonneg hh ha)).trans ?_
    have hsq : a^2 ≤ a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg h),
      mul_nonneg (sq_nonneg h) ha]
  have h₂ : h * a - sin (2*h) * (a/2) ≤ h^2 * a := by
    nlinarith [mul_le_mul_of_nonneg_right (sin_error (x := 2*h) (by positivity)) ha]
  have h₃ := Real.sin_le (mul_nonneg hh ha)
  have h₄ := mul_le_mul_of_nonneg_right (Real.sin_le (x := 2*h) (by positivity)) ha
  unfold mismatch
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sum of the trace norm bounds before the factor one half. -/
theorem residual_bound {a h : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) :
    sin h ^ 2 * 2 + |mismatch a h| + (1 - cos (h * a)) ≤ 4 * h^2 := by
  have h₁ := (mismatch_bound ha ha' hh).trans (mul_le_of_le_one_right (sq_nonneg h) ha')
  have h₂ : (h * a)^2 ≤ h^2 :=
    pow_le_pow_left₀ (mul_nonneg hh ha) (mul_le_of_le_one_right hh ha') _
  nlinarith [Real.sin_sq_le_sq (x := h), Real.one_sub_sq_div_two_le_cos (x := h * a)]

/-- Number of samples consumed by one of the two calls. -/
def batch (d ε : ℝ) : ℕ := ⌈4 * π^2 * d^2 / ε⌉₊

theorem batch_pos {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) : 0 < batch d ε :=
  Nat.ceil_pos.mpr (by positivity)

def angle (d : ℝ) (L : ℕ) : ℝ := π * d / L

theorem angle_nonneg {d : ℝ} (hd : 0 ≤ d) (L : ℕ) : 0 ≤ angle d L := by
  unfold angle
  positivity

theorem total_angle {d : ℝ} {L : ℕ} (hd : 0 < d) (hL : 0 < L) :
    (L : ℝ) * (angle d L * d⁻¹) = π := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  unfold angle
  field_simp

theorem reflection_error {d : ℝ} {L : ℕ} (hL : 0 < L) :
    (L : ℝ) * (2 * (angle d L)^2) = 2 * π^2 * d^2 / L := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  unfold angle
  field_simp

theorem two_calls_bound {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    2 * π^2 * d^2 / (batch d ε : ℝ) + 2 * π^2 * d^2 / (batch d ε : ℝ) ≤ ε := by
  have hL : 0 < (batch d ε : ℝ) := by exact_mod_cast batch_pos hd hε
  have hb : 4 * π^2 * d^2 / ε ≤ (batch d ε : ℝ) := Nat.le_ceil _
  rw [← add_div, div_le_iff₀ hL]
  linarith [(div_le_iff₀ hε).mp hb]

end

end QuantumSwitch.DME
