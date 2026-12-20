import Accuracy.TwoSidedCorrection.WeylRatio
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Averaging the weight bᵢ in (87)

A discrete square-root telescoping estimate proves the dimension-uniform
bound for every nonnegative integer power k and L ≥ 4A. The applications
to the sixth moment use k = 0 and k = 6.
-/

namespace QuantumSwitch.Accuracy.TwoSided.WeylRatio

open Real Finset

noncomputable section

theorem sum_inv_sqrt (d : ℕ) :
    ∑ i ∈ range d, 1 / √((i : ℝ) + 1) ≤ 2 * √(d : ℝ) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hstep : 1 / √((n : ℝ) + 1) ≤ 2 * (√((n : ℝ) + 1) - √(n : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ)),
        Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith only [ih, hstep]

private theorem exp_half_log_ratio {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (had : a ≤ d) (hbd : b ≤ d) :
    exp (|log (a / b)| / 2) ≤ √d * (1 / √a + 1 / √b) := by
  have hd := ha.trans_le had
  rw [exp_half, mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  rcases le_total 0 (log (a / b)) with h | h
  · rw [abs_of_nonneg h, exp_log (div_pos ha hb), Real.sqrt_div ha.le]
    exact le_add_of_nonneg_of_le (by positivity)
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt had) (by positivity))
  · rw [abs_of_nonpos h, exp_neg, exp_log (div_pos ha hb), inv_div, Real.sqrt_div hb.le]
    exact le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hbd) (by positivity)) (by positivity)

private theorem absorb_power {A L b : ℝ} (hL : 0 < L) (hA : 4 * A ≤ L)
    (hb : 0 ≤ b) (k : ℕ) :
    b ^ k * exp (A * b / L) ≤
      (4 ^ k * (Nat.factorial k : ℝ)) * exp (b / 2) := by
  have hp := Real.pow_div_factorial_le_exp (b / 4) (by positivity) k
  have hf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hpow : b ^ k ≤ 4 ^ k * (Nat.factorial k : ℝ) * exp (b / 4) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hp
    exact hp.trans (le_of_eq (by ring))
  have he : exp (A * b / L) ≤ exp (b / 4) := by
    rw [exp_le_exp, div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right hA hb]
  exact (mul_le_mul hpow he (exp_pos _).le (by positivity)).trans
    (le_of_eq (by rw [mul_assoc, ← exp_add, show b / 4 + b / 4 = b / 2 by ring]))

def averageConstant (k : ℕ) : ℝ := 4 ^ k * (Nat.factorial k : ℝ) * exp (1 / 2) * 4

/-- Dimension-uniform average in the paragraph following (87), without
a division by d. It includes the empty sum. -/
theorem row_average {A L : ℝ} (hL : 0 < L) (hA : 4 * A ≤ L) (d k : ℕ) :
    ∑ i ∈ range d, rowWeight i (d - 1 - i) ^ k *
      exp (A * rowWeight i (d - 1 - i) / L) ≤ averageConstant k * d := by
  let C := 4 ^ k * (Nat.factorial k : ℝ) * exp (1 / 2)
  let f : ℕ → ℝ := fun i => 1 / √((i : ℝ) + 1)
  have hc : 0 ≤ C := by unfold C; positivity
  have step (i : ℕ) (hi : i ∈ range d) :
      rowWeight i (d - 1 - i) ^ k * exp (A * rowWeight i (d - 1 - i) / L) ≤
        C * √(d : ℝ) * (f i + f (d - 1 - i)) := by
    have h := mem_range.mp hi
    have ha : (i : ℝ) + 1 ≤ d := by exact_mod_cast (show i + 1 ≤ d by omega)
    have hb : ((d - 1 - i : ℕ) : ℝ) + 1 ≤ d := by
      exact_mod_cast (show d - 1 - i + 1 ≤ d by omega)
    have hx := exp_half_log_ratio (by positivity) (by positivity) ha hb
    refine (absorb_power hL hA (zero_le_one.trans (rowWeight_ge_one i (d - 1 - i))) k).trans ?_
    rw [rowWeight, add_div, exp_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (exp_pos _).le)
      (by positivity : 0 ≤ (4 : ℝ)^k * Nat.factorial k)).trans ?_
    exact le_of_eq (by unfold C f; ring)
  refine (sum_le_sum step).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, sum_range_reflect]
  have hs : ∑ i ∈ range d, f i ≤ 2 * √(d : ℝ) := sum_inv_sqrt d
  refine (mul_le_mul_of_nonneg_left (add_le_add hs hs) (by positivity : 0 ≤ C * √(d : ℝ))).trans ?_
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  change C * _ * _ ≤ C * 4 * d
  apply le_of_eq
  calc
    _ = C * 4 * (√(d : ℝ)) ^ 2 := by ring
    _ = _ := by rw [hsq]

end

end QuantumSwitch.Accuracy.TwoSided.WeylRatio
