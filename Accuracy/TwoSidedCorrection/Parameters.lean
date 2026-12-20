import Accuracy.TwoSidedCorrection.FixedBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform parameters for the two-sided construction

The threshold controls both the port-resource profile and invertibility
of the preparation Gram. None of the constants depends on d.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Auxiliary Program

noncomputable section

def threshold : ℕ :=
  max 84 (max ⌈4 * profileScale⌉₊ ⌈2 * gramCoefficient (8192 * profileScale ^ 2)⌉₊)

def upperConstant : ℝ := max 5 errorCoefficient

theorem upperConstant_pos : 0 < upperConstant :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5) (le_max_left _ _)

theorem threshold_ge : 84 ≤ threshold := le_max_left _ _

theorem threshold_setup (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    {L : ℕ} (hL : threshold ≤ L) : ∃ k n : ℕ, Nonempty (Setup T k n L) := by
  have h₀ := threshold_ge.trans hL
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hp : 0 < (L : ℝ) := by linarith
  have h₁ : 4 * profileScale ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans ((le_max_right _ _).trans hL)))
  have h₂ : 2 * gramCoefficient (8192 * profileScale ^ 2) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  refine setup_exists T h₀ ?_ ?_
  · rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hp)]
    nlinarith only [h₂,hl]

theorem count_bound {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {k n L : ℕ} (s : Setup T k n L) :
    let d := Fintype.card T
    k + 1 + (n + (n+1)) ≤ (4 * d^2 - d) * L + 1 ∧
      ((k + 1 + (n + (n+1)) : ℕ) : ℝ) ≤ upperConstant * (d : ℝ)^2 * L := by
  intro d
  have hd : 0 < d := Fintype.card_pos
  have hsq : d ≤ d^2 := by nlinarith
  have he : 2 * d^2 - d + d^2 + d^2 = 4 * d^2 - d := by omega
  have h₁ : k + 1 + (n + (n+1)) ≤ (4 * d^2 - d) * L + 1 := by
    have hn : n = d^2 * L := s.count
    have hm : k+1 ≤ (2*d^2-d)*L := s.ports
    rw [← he, add_mul, add_mul]
    omega
  have h₂ : (4*d^2 - d)*L + 1 ≤ 5*d^2*L := by
    have hl : 0 < L := s.positive
    have h : 1 ≤ d^2 * L := Nat.succ_le_of_lt (by positivity)
    have ht := Nat.mul_le_mul_right L (Nat.sub_le (4*d^2) d)
    nlinarith only [ht,h]
  refine ⟨h₁,le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left 5 errorCoefficient) (sq_nonneg (d : ℝ)))
    (Nat.cast_nonneg L))⟩
  exact_mod_cast h₁.trans h₂

def cube (x : ℝ) := x ^ (1 / 3 : ℝ)

theorem cube_pow {x : ℝ} (h : 0 ≤ x) : cube x ^ 3 = x := by
  rw [cube, ← Real.rpow_mul_natCast h, show (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

def lengthFor (ε : ℝ) := max threshold ⌈cube (upperConstant / ε)⌉₊

def uniformConstant : ℝ := upperConstant * ((threshold : ℝ) + cube upperConstant + 1)

theorem uniformConstant_pos : 0 < uniformConstant := by
  have h := upperConstant_pos
  unfold uniformConstant cube
  positivity

theorem lengthFor_bounds {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) :
    threshold ≤ lengthFor ε ∧ upperConstant * (lengthFor ε : ℝ)⁻¹ ^ 3 ≤ ε ∧
    (lengthFor ε : ℝ) * cube ε ≤ (threshold : ℝ) + cube upperConstant + 1 := by
  have hc := upperConstant_pos
  have ht : threshold ≤ lengthFor ε := le_max_left _ _
  have hL : 0 < (lengthFor ε : ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by norm_num : 0 < 84) (threshold_ge.trans ht))
  have hx : 0 < cube (upperConstant / ε) := by unfold cube; positivity
  have hy : 0 < cube ε := by unfold cube; positivity
  have hz : 0 < cube upperConstant := by unfold cube; positivity
  have hr : cube ε ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) zero_le_one
    rw [cube_pow hε.le, one_pow]
    linarith
  refine ⟨ht,?_,?_⟩
  · have hl : cube (upperConstant / ε) ≤ (lengthFor ε : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hp := pow_le_pow_left₀ hx.le hl 3
    rw [cube_pow (div_pos hc hε).le, div_le_iff₀ hε, mul_comm _ ε] at hp
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hL 3)]
    exact hp
  have heq : cube (upperConstant / ε) * cube ε = cube upperConstant := by
    rw [cube, cube, cube, Real.div_rpow hc.le hε.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε (1/3 : ℝ)).ne']
  rw [lengthFor, Nat.cast_max, max_mul_of_nonneg _ _ hy.le]
  refine max_le ?_ ?_
  · linarith [mul_le_of_le_one_right (Nat.cast_nonneg threshold) hr]
  have hb := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx.le).le hy.le
  rw [add_mul, heq, one_mul] at hb
  linarith [Nat.cast_nonneg (α := ℝ) threshold]

end

end QuantumSwitch.Accuracy.TwoSided
