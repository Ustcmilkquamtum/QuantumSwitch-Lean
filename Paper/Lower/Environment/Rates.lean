import Paper.Lower.Reverse.Tail
import Paper.Lower.Reverse.Projection

/-!
# Absolute constants in the environment tail estimates
-/

namespace QuantumSwitch.Paper.Lower.Environment

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open scoped ComplexConjugate

noncomputable section

variable {k s r : ℕ} {C : ℝ}

theorem choose_rate (s : ℕ) (hk : 0 < k) :
    (s.choose k : ℝ) ≤ (4 * (s : ℝ) / k) ^ k := by
  rw [div_pow, le_div_iff₀' (by positivity)]
  exact_mod_cast scaled_choose s k

theorem factorial_rate (hk : 0 < k) : (k.factorial : ℝ)⁻¹ ≤ (4 / (k : ℝ)) ^ k := by
  have hf : k ^ k ≤ 4 ^ k * k.factorial := by
    calc
      _ ≤ (2*k + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ = k.factorial * (2*k).choose k := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ k.factorial * 2 ^ (2*k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ = _ := by rw [pow_mul, mul_comm]; rfl
  rw [div_pow, le_div_iff₀' (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact_mod_cast hf

/-- A sufficient cutoff, uniform in the number and rank of the environments. -/
def Wide (C : ℝ) (s r k : ℕ) : Prop :=
  64 * (C+1) * (Real.sqrt s + (s : ℝ) / r) ≤ (k : ℝ)

theorem wide_sqrt (hc : 0 ≤ C) (hw : Wide C s r k) :
    64 * C * (s : ℝ) ≤ (k : ℝ) ^ 2 := by
  have he : 64 * (C+1) * Real.sqrt s ≤ (k : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by positivity)) hw
  have h := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) h

theorem wide_div (hc : 0 ≤ C) (hr : 0 < r) (hw : Wide C s r k) :
    64 * C * (s : ℝ) ≤ (k : ℝ) * r := by
  have h : 64 * C * ((s : ℝ) / r) ≤ (k : ℝ) :=
    le_trans (mul_le_mul (by linarith) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (by positivity) (by positivity)) hw
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  exact h

theorem row_rate (hc : 0 ≤ C) (hr : 0 < r) (hk : 0 < k) (hw : Wide C s r k) :
    (s.choose k : ℝ) * ((r+k-1).choose k : ℝ) * (C / r)^k ≤ (1 / 2 : ℝ)^k := by
  have hs := wide_sqrt hc hw
  have hd := wide_div hc hr hw
  have h₁ : ((r+k-1).choose k : ℝ) ≤ (4 * ((r : ℝ) + k) / k)^k := by
    refine (choose_rate _ hk).trans ?_
    apply pow_le_pow_left₀ (by positivity) _ _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (r+k) 1) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (choose_rate _ hk) h₁
    (by positivity) (by positivity)) (by positivity : 0 ≤ (C / (r : ℝ))^k)).trans ?_
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hr' : 0 < (r : ℝ) := by positivity
  have hk' : 0 < (k : ℝ) := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hs hr'.le,
    mul_le_mul_of_nonneg_right hd hk'.le]

theorem col_rate (hc : 0 ≤ C) (hk : 0 < k) (hw : Wide C s r k) :
    (s.choose k : ℝ) * (C^k / k.factorial) ≤ (1 / 2 : ℝ)^k := by
  rw [div_eq_mul_inv]
  refine (mul_le_mul (choose_rate _ hk)
    (mul_le_mul_of_nonneg_left (factorial_rate hk) (pow_nonneg hc k))
      (by positivity) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hk' : 0 < (k : ℝ) := by positivity
  field_simp
  nlinarith only [wide_sqrt hc hw,sq_nonneg (k : ℝ)]

end

end QuantumSwitch.Paper.Lower.Environment
