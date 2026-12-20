import Accuracy.Allocation.Model

/-!
# Tilted moments of the Bell weights

Both moments are controlled after dividing the erasure count by 1+Mp.
The estimate concerns the sum over all marked positions, so no extra
factor N is incurred.
-/

open Real
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

variable {u n : ℝ}

def moments (m : ℕ) (u : ℝ) : ℝ := (m:ℝ)/(1+u) + ((m:ℝ)/(1+u))^2

theorem half_exp : exp (1/2) ≤ 2 := by
  have h : (1:ℝ)/2 ≤ exp (-(1/2)) := by linarith [add_one_le_exp (-(1/2))]
  rw [exp_neg] at h
  exact (le_inv_comm₀ (by norm_num) (exp_pos _)).mp h |>.trans_eq (by norm_num)

theorem large_power (m : ℕ) (h : 64 * (1+u) ≤ (m:ℝ)) (hu : 0 ≤ u) :
    (m:ℝ)^2 ≤ 32 * exp (-(8*u)) * 2^m := by
  have hg := pow_div_factorial_le_exp ((m:ℝ)/4) (by positivity) 2
  norm_num [Nat.factorial] at hg
  have he : exp ((m:ℝ)/4) ≤ exp (-(8*u)) * 2^m := by
    refine le_trans (b := exp (-(8*u)) * exp (1/2)^m) ?_ ?_
    · rw [← exp_nat_mul,← exp_add,exp_le_exp]
      linarith
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (exp_pos _).le half_exp m) (exp_pos _).le
  rw [mul_assoc]
  nlinarith

theorem moments_point (m : ℕ) (hu : 0 ≤ u) :
    moments m u ≤ 5000 + 64 * exp (-(8*u)) * 2^m := by
  let x := (m:ℝ)/(1+u)
  have hx : 0 ≤ x := by unfold x; positivity
  change x + x^2 ≤ _
  by_cases h : (m:ℝ) ≤ 64*(1+u)
  · have hk : x ≤ 64 := (div_le_iff₀ (by positivity)).mpr h
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    nlinarith
  · have he : x ≤ m := div_le_self (by positivity) (by linarith)
    have hm : 1 ≤ (m:ℝ) := by linarith
    nlinarith [large_power m (le_of_not_ge h) hu]

variable {J : Type} [Fintype J] {w : J → ℝ} {m r : J → ℕ}

theorem tilted_moments (hu : 0 ≤ u) (hw : ∀ j, 0 ≤ w j)
    (h₀ : ∑ j, w j ≤ 65536) (h₁ : ∑ j, 2^(m j) * w j ≤ 8 * exp (8*u)) :
    ∑ j, moments (m j) u * w j ≤ 500000000 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (moments_point (m j) hu) (hw j)).trans ?_
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 5000))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 64))).trans ?_
  rw [mul_left_comm (exp (-(8*u))) (8:ℝ),← exp_add,neg_add_cancel,exp_zero]
  norm_num

theorem cap_moment {r m : ℕ} (hr : r ≤ m) (hn : 1 ≤ n) (hu : 0 ≤ u) (hun : u ≤ n) :
    6 * (1+(r:ℝ)/n) * (r/n) ≤ 12 * ((1+u)/n) * moments m u := by
  have hn' : 0 < n := by linarith
  let x := (m:ℝ)/(1+u)
  let y := (1+u)/n
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 2 := (div_le_iff₀ hn').mpr (by linarith)
  have he : (m:ℝ)/n = x*y := by
    unfold x y
    field_simp
  refine le_trans (b := 6 * (1+(m:ℝ)/n) * (m/n)) ?_ ?_
  · gcongr
  change _ ≤ 12 * y * (x+x^2)
  rw [he]
  nlinarith [mul_nonneg hx hy, mul_nonneg (mul_nonneg (sq_nonneg x) hy) (sub_nonneg.mpr hy')]

theorem cap_sum (hr : ∀ j, r j ≤ m j) (hn : 1 ≤ n) (hu : 0 ≤ u) (hun : u ≤ n)
    (hw : ∀ j, 0 ≤ w j)
    (h₀ : ∑ j, w j ≤ 65536) (h₁ : ∑ j, 2^(m j) * w j ≤ 8 * exp (8*u)) :
    ∑ j, (6 * (1+(r j:ℝ)/n) * (r j/n)) * w j ≤ 6000000000 * ((1+u)/n) := by
  have hn' : 0 < n := by linarith
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (cap_moment (hr j) hn hu hun) (hw j)).trans ?_
  simp only [mul_assoc,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tilted_moments hu hw h₀ h₁) (by positivity))
    (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_
  ring

end QuantumSwitch.Accuracy.Allocation
