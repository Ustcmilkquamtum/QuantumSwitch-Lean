import Accuracy.TwoSidedCorrection.ProfileGap
import Accuracy.TwoSidedCorrection.PortStatistics
import Accuracy.TwoSidedCorrection.RowAverage

/-!
# Rowwise estimates before averaging

The dimension ratio is bounded on each side of one before the row sum
is taken. Uniformity in d then follows from the signed-gap estimate.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Profile

open Real Finset Ports WeylRatio

noncomputable section

theorem exp_bounds {r B : ℝ} (hr : 0 < r) (hb : |log r| ≤ B) :
    r ≤ exp B ∧ r⁻¹ ≤ exp B ∧ |r-1| ≤ exp B * B := by
  have hp := (abs_nonneg _).trans hb
  have hu := (abs_le.mp hb).2
  have hl := (abs_le.mp hb).1
  have ha : r ≤ exp B := (log_le_iff_le_exp hr).mp hu
  have he : r⁻¹ ≤ exp B := (log_le_iff_le_exp (inv_pos.mpr hr)).mp (by rw [log_inv]; linarith)
  refine ⟨ha,he,abs_le.mpr ⟨?_,?_⟩⟩
  · have hm := le_mul_of_one_le_left hp (one_le_exp_iff.mpr hp)
    linarith [Real.log_le_sub_one_of_pos hr]
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at ht
  have hm := mul_le_mul_of_nonneg_left ht hr.le
  rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at hm
  exact (show r-1 ≤ r * log r by linarith).trans
    ((mul_le_mul_of_nonneg_left hu hr.le).trans (mul_le_mul_of_nonneg_right ha hp))

theorem exp_sixth {r B : ℝ} (hr : 0 < r) (hb : |log r| ≤ B) (x : ℝ) :
    (r*x-1) ^ 6 / r ≤ 64 * exp (7*B) * (B^6 + |x-1|^6) := by
  obtain ⟨ha,he,ht⟩ := exp_bounds hr hb
  have hx : (r * (x-1)) ^ 6 ≤ exp B ^ 6 * |x-1| ^ 6 := by
    rw [mul_pow, Even.pow_abs (by decide : Even 6)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ha _) (by positivity)
  have hy : (r-1) ^ 6 ≤ (exp B * B) ^ 6 := by
    rw [← Even.pow_abs (by decide : Even 6)]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  have hm : (r*x-1)^6 ≤ 64 * (exp B ^ 6 * |x-1| ^ 6 + (exp B * B) ^ 6) := by
    rw [show r*x-1 = r*(x-1)+(r-1) by ring]
    exact (sixth_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num))
  rw [div_eq_mul_inv]
  refine (mul_le_mul hm he (by positivity) (by positivity)).trans ?_
  have hz : exp (7*B) = exp B ^ 7 := by
    simpa using exp_nat_mul B 7
  rw [hz]
  exact le_of_eq (by ring)

def rowB (d L i : ℕ) : ℝ := 3 * rowWeight i (d-1-i) / L

theorem row_exp (d L i : ℕ) : exp (7 * rowB d L i) =
    exp (21 * rowWeight i (d-1-i) / L) := by
  unfold rowB
  congr 1
  ring

theorem row_power (d L i : ℕ) : rowB d L i ^ 6 =
    3 ^ 6 * rowWeight i (d-1-i) ^ 6 * (L : ℝ)⁻¹ ^ 6 := by
  rw [rowB, div_eq_mul_inv, mul_pow, mul_pow]

theorem row_sum_sixth {L : ℕ} (hL : 84 ≤ L) (d : ℕ) :
    ∑ i ∈ range d, exp (7 * rowB d L i) *
        (rowB d L i ^ 6 + 8192 * (364 * π) ^ 6 * (L : ℝ)⁻¹ ^ 6) ≤
      (3 ^ 6 * averageConstant 6 + 8192 * (364 * π) ^ 6 * averageConstant 0) *
        (L : ℝ)⁻¹ ^ 6 * d := by
  have hl : (84 : ℝ) ≤ L := by exact_mod_cast hL
  have hm := row_average (L := L) (A := 21) (by linarith) (by linarith) d 6
  have hn := row_average (L := L) (A := 21) (by linarith) (by linarith) d 0
  simp only [pow_zero, one_mul] at hn
  have hx := mul_le_mul_of_nonneg_left hm (show 0 ≤ 3 ^ 6 * (L : ℝ)⁻¹ ^ 6 by positivity)
  have hy := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 8192 * (364 * π) ^ 6 * (L : ℝ)⁻¹ ^ 6 by positivity)
  refine le_trans ?_ ((add_le_add hx hy).trans (le_of_eq (by ring)))
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [row_exp, row_power]
  ring

theorem row_sum_end {L : ℕ} (hL : 84 ≤ L) (d : ℕ) :
    ∑ i ∈ range d, exp (rowB d L i) ≤ averageConstant 0 * d := by
  have hl : (84 : ℝ) ≤ L := by exact_mod_cast hL
  simpa only [pow_zero, one_mul, rowB] using
    row_average (L := L) (A := 3) (by linarith) (by linarith) d 0

end

end QuantumSwitch.Accuracy.TwoSided.Profile
