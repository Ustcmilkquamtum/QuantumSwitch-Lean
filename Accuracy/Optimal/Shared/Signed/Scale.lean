import Accuracy.Optimal.Shared.Signed.Fee

/-! # Pricing fourth powers by a family of exponential tests -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Lower Lower.Frame Moments Precision Gaussian

theorem four_le_exp (y : ℝ) (hy : 0 ≤ y) : (y / 8)^4 ≤ Real.exp (y/2) := by
  refine (pow_le_pow_left₀ (by positivity)
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (y/8))) 4).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

def scale (r t : ℝ) := (16*r/t)^4

theorem scale_nonneg (r t : ℝ) : 0 ≤ scale r t := by unfold scale; positivity

theorem exp_majorant {k t r f : ℝ} (hk : 1 ≤ k) (ht : 0 < t) (hr : 1 ≤ r)
    (hf : 1 ≤ f) :
    (k⁻¹ * (4 * (Real.log f / (2*t))))^4 ≤ scale r t * (1 + Real.exp (-(r*k))*f) := by
  have h0 : 0 < k := by linarith
  have h1 : 0 < r := by linarith
  have h2 : 0 < f := by linarith
  have h3 := Real.log_nonneg hf
  by_cases hm : Real.log f ≤ 2*r*k
  · refine le_trans ?_ (le_mul_of_one_le_right (scale_nonneg r t)
      (le_add_of_nonneg_right (by positivity)))
    refine pow_le_pow_left₀ (by positivity) ?_ _
    field_simp
    nlinarith [show 0 < r*k by positivity]
  have he : (Real.log f/8)^4 ≤ Real.exp (-(r*k))*f := by
    refine (four_le_exp _ h3).trans ?_
    nth_rw 2 [← Real.exp_log h2]
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (he.trans (le_add_of_nonneg_left zero_le_one)) (scale_nonneg r t))
  rw [scale,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hr hk) h3]

variable {k : ℕ} {s : Finset (Vec (Fin k))} (hs : TestNet s)
  {c d : Bit} {t r : ℝ}

def majorant (c d : Bit) (t r : ℝ) (x : Sample k) :=
  scale r t * (1 + Real.exp (-(r*k))*fee hs c d t x)

theorem symbol_fourth (hk : 1 ≤ (k:ℝ)) (h : c ≠ d) (ht : 0 < t) (hr : 1 ≤ r)
    (x : Sample k) : ‖symbol c d x‖ ^4 ≤ majorant hs c d t r x :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_detect hs h ht x) 4).trans
    (exp_majorant hk ht hr (fee_ge hs _ _ _ _))

theorem majorant_continuous (c d : Bit) (t r : ℝ) :
    Continuous (majorant hs c d t r) := by
  exact continuous_const.mul (continuous_const.add
    (continuous_const.mul (fee_continuous hs c d t)))

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
