import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exponentially small exclusion probability in (100)

The absolute choice K = 32 gives the stated base 1/2. Taking n = d²L
makes the cutoff integral exactly. The last estimate absorbs the polynomial
d⁴ arising from two uses of the uncut Bell mean.
-/

namespace QuantumSwitch.Accuracy.TwoSided

noncomputable section

open Real

theorem choose_exp_bound (n ℓ : ℕ) (hℓ : 0 < ℓ) :
    (n.choose ℓ : ℝ) ≤ (exp 1 * n / ℓ) ^ ℓ := by
  have h : (ℓ : ℝ) ^ ℓ / ℓ.factorial ≤ exp 1 ^ ℓ := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp ℓ (by positivity) ℓ
  refine (Nat.choose_le_pow_div _ _).trans ?_
  calc
    (n : ℝ) ^ ℓ / ℓ.factorial =
        ((ℓ : ℝ) ^ ℓ / ℓ.factorial) * (n / (ℓ : ℝ)) ^ ℓ := by
      rw [div_pow]
      field_simp
    _ ≤ exp 1 ^ ℓ * (n / (ℓ : ℝ)) ^ ℓ := by gcongr
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

theorem excluded_weight_bound (n d ℓ : ℕ) (hd : 0 < d) (hℓ : 0 < ℓ) :
    (n.choose ℓ : ℝ) * ((d + ℓ - 1).choose ℓ : ℝ) / d ^ ℓ ≤
      (exp 1 ^ 2 * n * (d + (ℓ : ℝ)) / (d * (ℓ : ℝ) ^ 2)) ^ ℓ := by
  have h : ((d + ℓ - 1).choose ℓ : ℝ) ≤ (exp 1 * (d + (ℓ : ℝ)) / ℓ) ^ ℓ := by
    refine (choose_exp_bound _ _ hℓ).trans ?_
    have h' : ((d + ℓ - 1 : ℕ) : ℝ) ≤ d + (ℓ : ℝ) := by exact_mod_cast Nat.sub_le _ _
    gcongr
  calc
    _ ≤ (exp 1 * n / ℓ) ^ ℓ * (exp 1 * (d + (ℓ : ℝ)) / ℓ) ^ ℓ / d ^ ℓ := by
      gcongr
      exact choose_exp_bound _ _ hℓ
    _ = _ := by
      rw [← mul_pow, ← div_pow]
      congr 1
      field_simp

def earlyCount (d L : ℕ) := d ^ 2 * L

def rowLimit (d L : ℕ) := 32 * d * L

theorem cutoff_base (d L : ℕ) (hd : 0 < d) (hL : 0 < L) :
    let ℓ : ℝ := rowLimit d L + 1
    exp 1 ^ 2 * earlyCount d L * (d + ℓ) / (d * ℓ ^ 2) ≤ 1 / 2 := by
  intro ℓ
  have hl : 0 < ℓ := by unfold ℓ; positivity
  have hu := Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hu
  have he : exp 1 ^ 2 ≤ 9 := by nlinarith [exp_pos 1]
  have hle : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h₁ : d + ℓ ≤ (3 / 2) * ℓ := by
    unfold ℓ rowLimit
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) d)]
  have h₂ : 32 * (earlyCount d L : ℝ) ≤ d * ℓ := by
    unfold ℓ rowLimit earlyCount
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  calc
    _ ≤ 9 * (earlyCount d L : ℝ) * ((3 / 2) * ℓ) * 2 := by gcongr
    _ ≤ _ := by
      have h₃ : 32 * (earlyCount d L : ℝ) * ℓ ≤ d * ℓ * ℓ :=
        mul_le_mul_of_nonneg_right h₂ hl.le
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (earlyCount d L)) hl.le]

theorem cutoff_tail (d L : ℕ) (hd : 0 < d) (hL : 0 < L) :
    let n := earlyCount d L
    let ℓ := rowLimit d L + 1
    (n.choose ℓ : ℝ) * ((d + ℓ - 1).choose ℓ : ℝ) / d ^ ℓ ≤ (1 / 2 : ℝ) ^ ℓ := by
  intro n ℓ
  refine (excluded_weight_bound n d ℓ hd (Nat.succ_pos _)).trans
    (pow_le_pow_left₀ (by positivity) ?_ _)
  simpa only [n, ℓ, Nat.cast_add, Nat.cast_one] using cutoff_base d L hd hL

theorem cutoff_power (d L : ℕ) (hd : 0 < d) (hL : 0 < L) {x : ℝ}
    (hx : x ^ 2 ≤ (1 / 2 : ℝ) ^ (rowLimit d L + 1)) :
    (d : ℝ) ^ 4 * x ≤ (L : ℝ)⁻¹ ^ 4 := by
  have hb : ((d : ℝ) * L) ^ 8 ≤ (2 : ℝ) ^ (rowLimit d L + 1) := by
    calc
      _ ≤ ((2 : ℝ) ^ (d * L)) ^ 8 := by
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self).le) _
      _ ≤ _ := by
        rw [← pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        unfold rowLimit
        nlinarith
  have hc : ((d : ℝ) * L) ^ 8 * x ^ 2 ≤ 1 := by
    refine (mul_le_mul hb hx (sq_nonneg _) (by positivity)).trans ?_
    rw [← mul_pow]
    norm_num
  rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((d : ℝ) ^ 4 * x * L ^ 4 - 1)]

end

end QuantumSwitch.Accuracy.TwoSided
