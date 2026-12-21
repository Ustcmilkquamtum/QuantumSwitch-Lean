import Accuracy.Optimal.Moments.Panel

/-! # A pointwise majorant of the matrix penalty -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame Shared Gaussian
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem den_pos {ℓ : ℝ} (hl : 0 < ℓ) (a b : Bit) : 0 < den ℓ a b := by
  unfold den
  split <;> positivity

theorem den_ge {ℓ : ℝ} (hl : 1 ≤ ℓ) (a b : Bit) : 1 ≤ den ℓ a b := by
  unfold den
  split
  · exact one_le_pow₀ hl
  exact hl

theorem squared_log {t a : ℝ} (_ht : 0 ≤ t) (ha : 1 ≤ a) :
    (Real.log a)^2 ≤ 2*t^2 + 8*Real.exp (-t)*a := by
  have hp : 0 < a := by linarith
  rcases le_total (Real.log a) t with h|h
  · have hh := pow_le_pow_left₀ (Real.log_nonneg ha) h 2
    linarith [sq_nonneg t,mul_nonneg (Real.exp_pos (-t)).le hp.le]
  have hh : (Real.log a - t) / 2 ≤ Real.exp ((Real.log a - t) / 2) := by
    linarith [Real.add_one_le_exp ((Real.log a - t) / 2)]
  have he := pow_le_pow_left₀ (by linarith) hh 2
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    sub_eq_add_neg (Real.log a),Real.exp_add,Real.exp_log hp] at he
  nlinarith [sq_nonneg (Real.log a - 2*t)]

namespace Panel
variable {k : ℕ} {ℓ : ℝ} (p : Panel k ℓ)

def fee (x : Sample k) : ℝ := 1 + ∑ i, Real.exp (tiltScore (p.test i) x)

theorem fee_ge (x : Sample k) : 1 ≤ p.fee x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem score_le (x : Sample k) (i : p.I) :
    tiltScore (p.test i) x ≤ Real.log (p.fee x) := by
  apply (Real.le_log_iff_exp_le (zero_lt_one.trans_le (p.fee_ge x))).mpr
  exact (Finset.single_le_sum (f := fun j => Real.exp (tiltScore (p.test j) x))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem norm_bound (x : Sample k) (c e : Bit) :
    ‖portion (collectiveK x) c e‖ ≤ 8 * Real.log (p.fee x) * den ℓ c e :=
  p.detect x _ (Real.log_nonneg (p.fee_ge x)) (p.score_le x) c e

theorem square_bound (x : Sample k) (c e : Bit) {t : ℝ} (ht : 0 ≤ t) :
    ‖portion (collectiveK x) c e‖^2 ≤ (8*den ℓ c e)^2 *
      (2*t^2 + 8*Real.exp (-t)*p.fee x) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (p.norm_bound x c e) 2).trans ?_
  rw [mul_right_comm (8:ℝ),mul_pow (8*den ℓ c e)]
  exact mul_le_mul_of_nonneg_left (squared_log ht (p.fee_ge x)) (sq_nonneg _)

end Panel
end QuantumSwitch.Accuracy.Optimal.Moments
