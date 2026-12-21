import Accuracy.Optimal.Moderate.Upper.Band
import Accuracy.Optimal.Moderate.Witness

/-!
# An explicit choice of the iteration depth

At depth ⌊√k⌋, geometric decay absorbs k³. The exponential cutoff
also dominates the powers of k incurred up to this depth.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open Prior Prior.Experiment Upper
variable {k n j : ℕ} {L p ε : ℝ} {R : Thresholds k}
namespace Upper.Band
variable (E : Band k n L p ε)

include E

theorem deep : 10^12 ≤ k.sqrt := by
  apply Nat.le_sqrt'.mpr
  have h : ((10:ℝ)^12)^2 ≤ (k:ℝ) := (by norm_num : ((10:ℝ)^12)^2 ≤ 10^150).trans E.large
  exact_mod_cast h

theorem sqrt_pos : 1 ≤ k.sqrt := (by norm_num : (1:ℕ) ≤ 10^12).trans E.deep

theorem dimension_exp : (k:ℝ) ≤ Real.exp ((k.sqrt:ℝ) / 1000) := by
  let t : ℝ := k.sqrt
  have ht : (10:ℝ)^12 ≤ t := by unfold t; exact_mod_cast E.deep
  have hu : (k:ℝ) ≤ (t+1)^2 := by unfold t; exact_mod_cast (Nat.lt_succ_sqrt' k).le
  have hc := Real.pow_div_factorial_le_exp (t/1000) (by positivity) 3
  apply le_trans hu
  apply le_trans _ hc
  norm_num [Nat.factorial]
  have h1 : 1 ≤ t := by linarith
  calc
    _ ≤ (2*t)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg t),sq_nonneg t]

theorem deep_geometric : (k:ℝ)^3 ≤ 2^k.sqrt := by
  have he : Real.exp (3/1000) ≤ 2 := by
    have hx := Real.add_one_le_exp (-(3/1000))
    rw [Real.exp_neg] at hx
    rw [← inv_le_inv₀ (by norm_num : (0:ℝ) < 2) (Real.exp_pos _)]
    linarith
  calc
    _ ≤ Real.exp ((k.sqrt:ℝ)/1000)^3 := pow_le_pow_left₀ (by positivity) E.dimension_exp _
    _ = Real.exp (3/1000)^k.sqrt := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; norm_num; ring_nf
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _

theorem deep_error {e : ℕ} (he : e ≤ 100*k.sqrt) :
    (k:ℝ)^e * Real.exp (-(k:ℝ)/2) ≤ ((k:ℝ)^4)⁻¹ := by
  have hj := E.sqrt_pos
  have hs : (k.sqrt:ℝ)^2 ≤ (k:ℝ) := by exact_mod_cast Nat.sqrt_le' k
  have hp : (k:ℝ)^(e+4) ≤ Real.exp ((k:ℝ)/2) := by
    calc
      _ ≤ (k:ℝ)^(500*k.sqrt) := pow_le_pow_right₀ E.dim (by omega)
      _ ≤ Real.exp ((k.sqrt:ℝ)/1000)^(500*k.sqrt) :=
        pow_le_pow_left₀ (by positivity) E.dimension_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        push_cast
        linarith
  have hk := E.dim_pos
  rw [← one_div,le_div_iff₀ (by positivity),mul_right_comm,← pow_add,neg_div,
    Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  exact hp


end Upper.Band
end QuantumSwitch.Accuracy.Optimal.Moderate
