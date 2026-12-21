import Accuracy.Optimal.Moderate.Conditional
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponentially small exceptional weights for the two physical stages

The estimates allow a schedule with both physical labels counted.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k m r : ℕ} {v : ℝ}

theorem exp_compress {x a : ℝ} (hx : 0 ≤ x) (he : x ≤ 1 - a)
    {r k : ℕ} (hr : (k : ℝ) ≤ r * a) : x^r ≤ Real.exp (-(k : ℝ)) := by
  have h : x ≤ Real.exp (-a) := he.trans <| by
    simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-a)
  refine (pow_le_pow_left₀ hx h r).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg]
  exact neg_le_neg hr

theorem sym_tail (hv : 0 ≤ v) (hk : 0 < k) (hr : 2*k ≤ r)
    (hm : 64 * m * v ≤ (k : ℝ) * r) :
    growth (symFactors k (v / 4)) m r ≤ Real.exp (-(k : ℝ)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hh : 2 * (k : ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (k : ℝ) ≤ r := by linarith
  have hp := hk'.trans_le hr'
  have he : Real.exp 1 ^ 2 ≤ 9 := by
    nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1]
  refine (growth_sym (div_nonneg hv (by norm_num)) _ _ _ (by omega : 0 < r)).trans ?_
  refine exp_compress (a := 1/2) (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity : 0 < (r : ℝ)^2)]
    have hq : 1 + r * (k : ℝ)⁻¹ ≤ 2 * (r * (k : ℝ)⁻¹) := by
      rw [← div_eq_mul_inv]
      linarith only [(one_le_div hk').mpr hr']
    calc
      _ ≤ 9 * m * (v/4) * (2 * (r * (k : ℝ)⁻¹)) := by gcongr
      _ = (9/128) * (64 * m * v) * r / k := by ring
      _ ≤ (9/128) * (k * r : ℝ) * r / k := by gcongr
      _ = (9/128) * (r : ℝ)^2 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  · linarith

theorem count_tail (hv : 0 ≤ v) (hk : 0 < k) (hr : 4*k ≤ r)
    (hm : (m : ℝ) * v ≤ r) :
    growth (fun _ => v / 4) m r ≤ Real.exp (-(k : ℝ)) := by
  have hp : 0 < r := by omega
  have hh : 0 < (r : ℝ) := by positivity
  have he : (m.choose r : ℝ) ≤ ((m : ℝ) * (Real.exp 1 / r))^r := by
    refine (Nat.choose_le_pow_div (α := ℝ) r m).trans ?_
    rw [div_eq_mul_inv,mul_pow]
    exact mul_le_mul_of_nonneg_left (factorial_recip r hp) (by positivity)
  rw [growth,Finset.prod_const,Finset.card_range]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (v/4)^r)).trans ?_
  rw [← mul_pow]
  refine exp_compress (a := 1/4) (by positivity) ?_ ?_
  · calc
      _ = Real.exp 1 / (4 * r) * (m * v) := by ring
      _ ≤ 3 / (4 * r : ℝ) * r := by
        have := Real.exp_one_lt_three.le
        gcongr
      _ = 1 - 1/4 := by field_simp; ring
  · have h : 4 * (k : ℝ) ≤ r := by exact_mod_cast hr
    linarith


end QuantumSwitch.Accuracy.Optimal.Moderate
