import Accuracy.Optimal.Moments.Threshold

/-! # Absolute length-dependent growth and the choice of the probe threshold -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

def rate (k p : ℕ) (a : ℝ) := 256*(a+100)^2*(1+(p:ℝ)/k)^2

theorem two_pow_le (m : ℕ) : (2:ℝ)^m ≤ Real.exp m := by
  simpa only [← Real.exp_nat_mul,mul_one] using
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) m

variable {p : ℕ} {a w : ℝ}

theorem rate_ge (k p : ℕ) (ha : 0 ≤ a) : 1 ≤ rate k p a := by
  have h : 1 ≤ (a+100)^2 := one_le_pow₀ (by linarith)
  have h' : 1 ≤ (1+(p:ℝ)/k)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  unfold rate
  exact le_trans (by norm_num : (1:ℝ) ≤ 256)
    ((le_mul_of_one_le_right (by norm_num) h).trans (le_mul_of_one_le_right (by positivity) h'))

theorem rate_exp (k p : ℕ) (ha : 0 ≤ a) :
    rate k (p+p) a ≤ Real.exp (8+2*(a+100)+4*(p:ℝ)/k) := by
  have h₁ : (a+100)^2 ≤ Real.exp (2*(a+100)) := by
    rw [two_mul,Real.exp_add,← sq]
    gcongr
    linarith [Real.add_one_le_exp (a+100)]
  have h₂ : (1+((p+p:ℕ):ℝ)/k)^2 ≤ Real.exp (4*(p:ℝ)/k) := by
    rw [show 4*(p:ℝ)/k = (p+p)/k+(p+p)/k by ring,Real.exp_add,← sq,Nat.cast_add]
    gcongr
    linarith [Real.add_one_le_exp (((p:ℝ)+p)/k)]
  have h₀ : (256:ℝ) ≤ Real.exp 8 := by have h := two_pow_le 8; norm_num at h; exact h
  unfold rate
  rw [Real.exp_add,Real.exp_add]
  exact mul_le_mul (mul_le_mul h₀ h₁ (sq_nonneg _) (Real.exp_pos _).le)
    h₂ (sq_nonneg _) (by positivity)

theorem rate_numeric {h x : ℝ} (hh : 100 ≤ h) (hx : 0 ≤ x) :
    67 + (h-100) + 10*x + 2*x*(8+2*h+4*x) ≤ h^2*(1+x)^2 := by
  have h₀ : 0 ≤ h^2-h+33 := by nlinarith
  have h₁ : 0 ≤ 2*h^2-4*h-26 := by nlinarith
  have h₂ : 0 ≤ h^2-8 := by nlinarith
  nlinarith only [h₀,mul_nonneg h₁ hx,mul_nonneg h₂ (sq_nonneg x)]

theorem rate_threshold [NeZero k] (ha : 0 ≤ a) (k' : ℕ) :
    (64*k:ℝ)+a*k+k'*10+(k'+(k':ℝ))*(8+2*(a+100)+4*k'/k)+1 + 2*k ≤
      (a+100)^2*(1+(k':ℝ)/k)^2*k := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (NeZero.one_le (n := k))
  have hp : (0:ℝ) < k := by positivity
  have h := mul_le_mul_of_nonneg_right (rate_numeric (by linarith : 100 ≤ a+100)
    (by positivity : 0 ≤ (k':ℝ)/k)) hp.le
  rw [show 67+(a+100-100)+10*((k':ℝ)/k)+2*(k'/k)*(8+2*(a+100)+4*(k'/k)) =
    67+a+(k'*10+(k'+(k':ℝ))*(8+2*(a+100)+4*k'/k))/k by ring] at h
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h
  linarith only [h,hk]

end QuantumSwitch.Accuracy.Optimal.Moments
