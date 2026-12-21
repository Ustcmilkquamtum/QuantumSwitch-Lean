import Accuracy.Optimal.Moments.Iterate

/-! # A uniform proportional order window for the two weights -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

def window (A : ℝ) := 128*(A+constantRate A)
def allowance (A : ℝ) := Real.exp (4*A+12)
def factor (A : ℝ) := 5 * allowance A

theorem window_ge (ha : 1 ≤ A) : 1 ≤ window A := by
  unfold window
  linarith [constantRate_ge ha]

omit [NeZero k] in
theorem order_pair (ha : 1 ≤ A) (hm : window A*m ≤ k) :
    64*constantRate A*((m+m:ℕ):ℝ) ≤ k ∧ 4*A*m ≤ k ∧ 64*constantRate A*m ≤ k := by
  unfold window at hm
  push_cast
  have hx := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg m)
  have hy := mul_le_mul_of_nonneg_right (constantRate_ge ha) (Nat.cast_nonneg m)
  have hn : 0 ≤ (m:ℝ) := by positivity
  constructor
  · linarith
  constructor <;> linarith

theorem allowance_ge (ha : 1 ≤ A) : 1 ≤ allowance A :=
  Real.one_le_exp_iff.mpr (by linarith)

theorem factor_ge (ha : 1 ≤ A) : 1 ≤ factor A := by
  unfold factor
  linarith [allowance_ge ha]

theorem factor_cost (ha : 1 ≤ A) (hm : 0 < m) :
    2 + (Real.exp (4*A*m) * (3*Real.exp (6*((m+m:ℕ):ℝ)))) ≤ factor A ^m := by
  rw [factor,mul_pow,allowance,← Real.exp_nat_mul]
  have hg : (5:ℝ) ≤ 5^m := le_self_pow₀ (by norm_num) hm.ne'
  have hl : 1 ≤ Real.exp (m*(4*A+12)) := Real.one_le_exp_iff.mpr
    (mul_nonneg (Nat.cast_nonneg m) (by linarith))
  rw [mul_left_comm _ (3:ℝ),← Real.exp_add]
  push_cast
  rw [show 4*A*m+6*((m:ℝ)+m) = m*(4*A+12) by ring]
  linarith [mul_le_mul_of_nonneg_right hg (zero_le_one.trans hl)]

end QuantumSwitch.Accuracy.Optimal.Moments
