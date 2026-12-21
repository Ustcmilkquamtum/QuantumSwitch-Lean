import Accuracy.Optimal.Moments.Charge

/-! # From a panel of Laplace probes to powers of an off-diagonal symbol

For y above a threshold t ≥ d, the ratio (y/t)^d costs at most exp(y-t).
The same panel and the same threshold work through order 4k.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {k d : ℕ} {c e : Bit} {t ℓ : ℝ}

theorem high_log_bound {a : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (hd : (d:ℝ) ≤ t) :
    (Real.log a)^d ≤ t^d * (1 + Real.exp (-t)*a) := by
  have ha' := zero_lt_one.trans_le ha
  rcases le_total (Real.log a) t with h|h
  · exact (pow_le_pow_left₀ (Real.log_nonneg ha) h d).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have he : Real.log a / t ≤ Real.exp (Real.log a/t-1) := by
    linarith only [Real.add_one_le_exp (Real.log a/t-1)]
  have hg : 0 ≤ Real.log a/t-1 := sub_nonneg.mpr ((one_le_div ht).mpr h)
  have hu := pow_le_pow_left₀ (div_nonneg (Real.log_nonneg ha) ht.le) he d
  rw [div_pow,← Real.exp_nat_mul] at hu
  refine (div_le_iff₀' (pow_pos ht d)).mp (hu.trans ?_)
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  conv_rhs => arg 2; rw [← Real.exp_log ha']
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hd hg).trans_eq (by field_simp; ring)

theorem continuous_symbol (k : ℕ) (c e : Bit) (r : Bool) :
    Continuous (outcome (k := k) c e r) := by
  apply continuous_matrix
  intro i j
  simp only [outcome_entry,collectiveK_entry]
  fun_prop

theorem Panel.power_bound (p : Panel k ℓ) (hl : 1 ≤ ℓ) (x : Sample k)
    (hc : c ≠ e) (r : Bool) (ht : 0 < t) (hd : (d:ℝ) ≤ t) :
    ‖outcome c e r x‖^d ≤ (8*ℓ*t)^d * (1 + Real.exp (-t)*p.fee x) := by
  have h := (outcome_norm c e r x).trans (p.norm_bound x e c)
  rw [den,ite_eq_right hc.symm,mul_right_comm] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h d).trans ?_
  rw [mul_pow,mul_pow (8*ℓ) t,mul_assoc]
  exact mul_le_mul_of_nonneg_left (high_log_bound (p.fee_ge x) ht hd)
    (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hl)) _)

end QuantumSwitch.Accuracy.Optimal.Moments
