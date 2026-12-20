import Paper.Lower.Environment.Rates

/-!
# Rates with a small clean weight at each physical position
-/

namespace QuantumSwitch.Accuracy.Lower.FlagWindow

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open QuantumSwitch.Young
open scoped Kronecker Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

variable {s n k r : ℕ} {C a : ℝ}

theorem row_rate_weighted (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : a * n ≤ C * s)
    (hr : 0 < r) (hk : 0 < k) (hw : Wide C s r k) :
    (n.choose k : ℝ) * ((r+k-1).choose k : ℝ) * (a / r)^k ≤ (1 / 2 : ℝ)^k := by
  have h₁ : ((r+k-1).choose k : ℝ) ≤ (4 * ((r : ℝ) + k) / k)^k := by
    refine (choose_rate _ hk).trans ?_
    apply pow_le_pow_left₀ (by positivity) _ _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (r+k) 1) (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (choose_rate _ hk) h₁
    (by positivity) (by positivity)) (by positivity : 0 ≤ (a / (r : ℝ))^k)).trans ?_
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hr' : 0 < (r : ℝ) := by positivity
  have hk' : 0 < (k : ℝ) := by positivity
  have hh : 64*a*n ≤ (k : ℝ)^2 := by linarith only [hs,wide_sqrt hC hw]
  have hh' : 64*a*n ≤ (k : ℝ)*r := by linarith only [hs,wide_div hC hr hw]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh hr'.le,
    mul_le_mul_of_nonneg_right hh' hk'.le]

theorem col_rate_weighted (hC : 0 ≤ C) (ha : 0 ≤ a) (hs : a * n ≤ C * s)
    (hk : 0 < k) (hw : Wide C s r k) :
    (n.choose k : ℝ) * (a^k / k.factorial) ≤ (1 / 2 : ℝ)^k := by
  rw [div_eq_mul_inv]
  refine (mul_le_mul (choose_rate _ hk)
    (mul_le_mul_of_nonneg_left (factorial_rate hk) (pow_nonneg ha k))
      (by positivity) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have hk' : 0 < (k : ℝ) := by positivity
  field_simp
  nlinarith only [hs,wide_sqrt hC hw,sq_nonneg (k : ℝ)]

end

end QuantumSwitch.Accuracy.Lower.FlagWindow
