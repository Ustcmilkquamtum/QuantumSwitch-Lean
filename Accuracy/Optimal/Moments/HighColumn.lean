import Accuracy.Optimal.Moments.Threshold
import Accuracy.Optimal.Moments.GridBound

/-! # Uniform scalar estimates for the Gaussian moment remainder -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

theorem fee_le [NeZero k] : overhead k ≤ Real.exp (64*k) := by
  have hp : 1 ≤ k := NeZero.one_le
  have hc : (5:ℝ) * 9^4 * 2^2 ≤ Real.exp 64 := calc
    _ ≤ (2:ℝ)^64 := by norm_num
    _ ≤ Real.exp 1 ^ 64 := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ = Real.exp 64 := by rw [← Real.exp_nat_mul]; norm_num
  unfold overhead
  rw [mul_comm (64:ℝ),Real.exp_nat_mul]
  have ha : 1 ≤ (9:ℝ)^(4*k)*2^(2*k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc k)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  have hb : (5:ℝ) ≤ 5^k := le_self_pow₀ (by norm_num) (by omega)
  linarith only [ha,mul_le_mul_of_nonneg_right hb (show 0 ≤ (9:ℝ)^(4*k)*2^(2*k) by positivity)]

theorem fee_ge (k : ℕ) : (9:ℝ)^(4*k) ≤ overhead k := by
  unfold overhead
  have hb := le_mul_of_one_le_right (show 0 ≤ 4*(9:ℝ)^(4*k) by positivity)
    (one_le_pow₀ (n := 2*k) (by norm_num : (1:ℝ) ≤ 2))
  linarith [show 0 ≤ (9:ℝ)^(4*k) by positivity]

def columnBudget (j : ℕ) (T : ℝ) := (16*Real.exp 1)*(T*(j:ℝ)^2)

theorem columnBudget_pos (hj : 0 < n) (ht : 0 < t) : 0 < columnBudget n t := by
  unfold columnBudget
  positivity

theorem high_column (hj : 0 < n) (ht : 0 < t) (hb : 0 ≤ B) :
    (4*((n+1:ℕ):ℝ)^2*t)^(n+1)* (9^(4*k)*B) / (columnBudget n t)^n ≤
      16*(t*n^2)*Real.exp (-(n:ℝ))*(overhead k*B) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hj
  have hc : 4*((n+1:ℕ):ℝ)^2*t ≤ 16*(t*n^2) := by
    push_cast
    have he : ((n:ℝ)+1)^2 ≤ (2*n)^2 := by gcongr; linarith
    nlinarith only [mul_le_mul_of_nonneg_right he ht.le]
  rw [div_le_iff₀ (pow_pos (columnBudget_pos hj ht) _)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hc _)
    (mul_le_mul_of_nonneg_right (fee_ge k) hb) (by positivity) (by positivity)).trans_eq ?_
  rw [columnBudget,Real.exp_neg,show Real.exp n = Real.exp 1 ^ n by
    rw [← Real.exp_nat_mul,mul_one],pow_succ]
  simp only [mul_pow]
  field_simp

end QuantumSwitch.Accuracy.Optimal.Moments
