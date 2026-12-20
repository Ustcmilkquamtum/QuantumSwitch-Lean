import Accuracy.Allocation.Symmetry

/-! # Elementary consequences of a product lower bound -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

variable {b C d m n ε : ℝ}

theorem min_product (m n : ℝ) :
    m * n ≤ min m n * (m+n) := by
  rcases le_total m n with h|h
  · rw [min_eq_left h]
    linarith [sq_nonneg m]
  · rw [min_eq_right h]
    linarith [sq_nonneg n]

theorem bounded_cost (hm : 0 ≤ m) (hn : 0 ≤ n) (he : 0 < ε)
    (hC : 0 < C) (h : b * d^2 ≤ m * n * Real.sqrt ε)
    (hl : min m n ≤ C) :
    b / C * d^2 / Real.sqrt ε ≤ m+n := by
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ hC]
  refine (h.trans (mul_le_mul_of_nonneg_right
    ((min_product m n).trans (mul_le_mul_of_nonneg_right hl (add_nonneg hm hn)))
    (Real.sqrt_nonneg _))).trans_eq ?_
  ring

theorem third_cost (hm : 0 ≤ m) (hn : 0 ≤ n) (he : 0 < ε) (hd : 0 < d)
    (hC : 0 < C) (h : b * d^2 ≤ m * n * Real.sqrt ε)
    (hl : m+n ≤ C*d^2 / ε^(1/3:ℝ)) :
    b / C / ε^(1/6:ℝ) ≤ min m n := by
  have hs := h.trans (mul_le_mul_of_nonneg_right
    ((min_product m n).trans (mul_le_mul_of_nonneg_left hl (le_min hm hn)))
    (Real.sqrt_nonneg _))
  refine (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hC).mpr ?_)
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hd)
  refine hs.trans_eq ?_
  rw [Real.sqrt_eq_rpow,show (1/6 : ℝ) = 1/2 - 1/3 by norm_num,Real.rpow_sub he]
  ring

end QuantumSwitch.Accuracy.Allocation
