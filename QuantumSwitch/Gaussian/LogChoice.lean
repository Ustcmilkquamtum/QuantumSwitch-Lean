import QuantumSwitch.Gaussian.LogMoment

/-! # The logarithmic even exponent, including small dimensions -/

open Matrix MeasureTheory Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

/-- The paper uses twice the ceiling of log r for all sufficiently
large r. The maximum sets the exponent to two also at r = 1. -/
def logHalf (r : ℕ) : ℕ := max 1 ⌈Real.log (r:ℝ)⌉₊

theorem logHalf_pos (r : ℕ) : 0 < logHalf r :=
  Nat.succ_le_iff.mp (le_max_left _ _)

theorem logHalf_eq {r : ℕ} (hr : 2 ≤ r) : logHalf r = ⌈Real.log (r:ℝ)⌉₊ := by
  have h : 1 < (r:ℝ) := by exact_mod_cast hr
  exact max_eq_right (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (Real.log_pos h)))

theorem logHalf_large {r : ℕ} (hr : 4 ≤ r) : 2 * logHalf r ≤ r := by
  have hu : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hr' : 0 < (r:ℝ) := by linarith
  have h₀ : Real.log 4 ≤ 3/2 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 4)).mpr
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (r:ℝ)/4 by positivity)
  rw [Real.log_div hr'.ne' (by norm_num)] at h₁
  have h₂ := Nat.ceil_lt_add_one (Real.log_nonneg (by linarith : 1 ≤ (r:ℝ)))
  rw [logHalf_eq (by omega : 2 ≤ r)]
  exact Nat.le_of_lt_succ (by
    exact_mod_cast (show (2:ℝ) * ⌈Real.log (r:ℝ)⌉₊ < r + 1 by linarith))

theorem log_factorial {r : ℕ} (hr : 2 ≤ r) :
    (2*logHalf r).factorial ≤ r^(2*logHalf r) := by
  by_cases h : 2*logHalf r ≤ r
  · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left h _)
  have h₀ : ¬ 4 ≤ r := fun h' => h (logHalf_large h')
  have h₁ : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h₂ : logHalf r ≤ r-1 := by
    rw [logHalf_eq hr,Nat.ceil_le,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    exact Real.log_le_sub_one_of_pos h₁
  have he : r = 3 := by omega
  have hi : 2*logHalf r = 4 := by omega
  rw [hi,he]
  decide

theorem log_power_cost {r : ℕ} (hr : 0 < r) :
    (r:ℝ)^2 ≤ exp 1 ^ (2*logHalf r) := by
  have h₀ : Real.log (r:ℝ) ≤ logHalf r :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h₁ : (r:ℝ) ≤ exp 1 ^ logHalf r := by
    rw [← Real.exp_nat_mul,mul_one]
    exact (Real.log_le_iff_le_exp (by positivity : 0 < (r:ℝ))).mp h₀
  exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq (by rw [← pow_mul,Nat.mul_comm])

theorem log_covariance_moment (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    let p := 2 * logHalf (Fintype.card I)
    (∫ x, ((sampleCovariance x)^p).trace.re ∂standard (I × I)) ≤ Fintype.card I * 80^p := by
  intro p
  have hp : 0 < p := Nat.mul_pos (by decide) (logHalf_pos _)
  by_cases h : 2 ≤ Fintype.card I
  · exact covariance_moment I hp (log_factorial h)
  have h₁ : Fintype.card I = 1 := by have := Fintype.card_pos (α := I); omega
  refine (covariance_factorial I hp).trans ?_
  unfold p logHalf
  rw [h₁]
  norm_num [Nat.factorial]

theorem log_loop_bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    let p := 2 * logHalf (Fintype.card I)
    (∑ σ : Equiv.Perm (Fin p), loops (Fintype.card I) σ) ≤
      Fintype.card I * (80 * (Fintype.card I:ℝ))^p := by
  intro p
  have hp : 0 < p := Nat.mul_pos (by decide) (logHalf_pos _)
  have h := log_covariance_moment I
  change (∫ x, ((sampleCovariance x)^p).trace.re ∂standard (I × I)) ≤ _ at h
  simp_rw [covariance_trace] at h
  rw [integral_const_mul,loop_moment I hp,inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by rw [mul_pow]; ring)

end QuantumSwitch.Gaussian
