import Accuracy.Allocation.Physical.Scale

/-!
# Exponential and second-moment bounds

For the second moment a smaller tilt uses the same physical construction.
It avoids introducing separate tests for each subset of erasures.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

variable {M m : ℕ} {p w n : ℝ}

theorem shrink_lower (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    1 ≤ Real.exp (2*(w-1)*p) * (shrink p w)^2 := by
  have he : 1-2*w*p ≥ 0 := by nlinarith
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hw) hp) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (2*(w-1)*p)) (sq_nonneg _))
  rw [shrink_sq hp hp' hw',← mul_div_assoc,le_div_iff₀ (by linarith)]
  nlinarith only [h]

theorem scale_weight (M m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    w^m ≤ Real.exp (2*M*(w-1)*p) * weight M m p w := by
  have h := pow_le_pow_left₀ zero_le_one (shrink_lower hp hp' hw hw') M
  rw [one_pow,mul_pow] at h
  have hl := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sq_nonneg _) (shrink_le hp hp' hw hw') (Nat.sub_le M m))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right hl
    (pow_nonneg (zero_le_one.trans hw) m)
  rw [one_mul,← Real.exp_nat_mul,mul_assoc] at hh
  rw [weight,show 2*(M:ℝ)*(w-1)*p = M*(2*(w-1)*p) by ring]
  exact hh

theorem tilt_weight (M m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    (2:ℝ)^m ≤ Real.exp (8*M*p) * weight M m p 2 := by
  refine (scale_weight M m hp hp' (by norm_num : (1:ℝ) ≤ 2) le_rfl).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by unfold weight; positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hp]

def drift (n : ℝ) := (1 + 1 / (3*n))^2

theorem drift_le (hn : 1 ≤ n) : 1 ≤ drift n ∧ drift n ≤ 2 ∧ (drift n-1)*n ≤ 1 := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hl : drift n-1 = (6*n+1)/(9*n^2) := by
    unfold drift; field_simp; ring
  have hu : (drift n-1)*n ≤ 1 := by
    rw [hl]
    field_simp
    nlinarith
  have hpos : 0 ≤ drift n-1 := by rw [hl]; positivity
  exact ⟨sub_nonneg.mp hpos,by nlinarith,hu⟩

theorem drift_moment (m : ℕ) (hn : 1 ≤ n) : (1+(m:ℝ)/n)^2 ≤ 9*(drift n)^m := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(3*n) by
    linarith [show 0 ≤ (1:ℝ)/(3*n) by positivity]) m
  have he : 1 + (m:ℝ)/n ≤ 3 * (1 + 1/(3*n))^m := by
    have hf : (m:ℝ)/n = 3*(m*(1/(3*n))) := by ring
    linarith
  refine (pow_le_pow_left₀ (by positivity) he 2).trans_eq ?_
  rw [drift,mul_pow,← pow_mul,← pow_mul,mul_comm m]
  norm_num

theorem exp_two_small : Real.exp 2 ≤ 16 := by
  have he : 1/2 ≤ Real.exp (-(1/2)) := by linarith [Real.add_one_le_exp (-(1/2))]
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (by positivity)] at he
  have h := pow_le_pow_left₀ (Real.exp_pos _).le he 4
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  exact h

theorem small_weight (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hn : 1 ≤ n) (hm : M*p ≤ n) :
    (1+(m:ℝ)/n)^2 ≤ 1000 * weight M m p (drift n) := by
  obtain ⟨ha,hb,hc⟩ := drift_le hn
  have he : 2*(M:ℝ)*(drift n-1)*p ≤ 2 := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ha)]
  refine (drift_moment m hn).trans ?_
  refine (mul_le_mul_of_nonneg_left (scale_weight M m hp hp' ha hb) (by norm_num : (0:ℝ) ≤ 9)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · linarith only [(Real.exp_le_exp.mpr he).trans exp_two_small]
  · unfold weight
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (pow_nonneg (zero_le_one.trans ha) _)

end QuantumSwitch.Accuracy.Allocation.Physical
