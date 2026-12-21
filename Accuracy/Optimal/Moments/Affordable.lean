import Accuracy.Optimal.Moments.GrowthRate

/-! # Absorption of the measurement remainder at all lengths -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

variable {p : ℕ} {a w : ℝ} [NeZero k]

theorem affordable (ha : 0 ≤ a) (hw : Real.exp (-(k:ℝ)) ≤ w) (hu : w ≤ 2) (p : ℕ) :
    ∃ j : ℕ, k ≤ j ∧ 2*(32*(j:ℝ)/k) ≤ rate k p a ∧
      Real.exp (64*k-j)*(Real.exp (a*k)*(1024^p*(rate k (p+p) a^(p+p)*w))) ≤ w^2 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (NeZero.one_le (n := k))
  have hp : (0:ℝ) < k := by linarith
  let s := (a+100)^2*(1+(p:ℝ)/k)^2*k
  have hs : (k:ℝ) ≤ s := by
    have h₀ : 1 ≤ (a+100)^2 := one_le_pow₀ (by linarith)
    have h₁ : 1 ≤ (1+(p:ℝ)/k)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    exact le_mul_of_one_le_left hp.le (h₀.trans (le_mul_of_one_le_right (sq_nonneg _) h₁))
  let j := ⌈s⌉₊
  have hj : s ≤ (j:ℝ) := Nat.le_ceil s
  have hj' : (j:ℝ) ≤ s+1 := (Nat.ceil_lt_add_one (hp.le.trans hs)).le
  refine ⟨j, Nat.cast_le.mp (hs.trans hj),?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp,rate]
    have h₀ : (j:ℝ) ≤ 2*s := by linarith
    unfold s at h₀
    linarith only [h₀]
  have h₁ : (1024:ℝ)^p ≤ Real.exp ((p:ℝ)*10) := by
    have h := two_pow_le 10
    norm_num at h
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h _
  have h₂ := pow_le_pow_left₀ (zero_le_one.trans (rate_ge k (p+p) ha)) (rate_exp k p ha) (p+p)
  have hw₀ := (Real.exp_pos _).le.trans hw
  have h₃ : w ≤ Real.exp 1 := hu.trans (by linarith [Real.add_one_le_exp 1])
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hw 2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ (mul_le_mul h₂ h₃ hw₀ (by positivity))
      (mul_nonneg (pow_nonneg (zero_le_one.trans (rate_ge k (p+p) ha)) _) hw₀)
        (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_ofNat]
  have h₄ := (rate_threshold (k := k) ha p).trans hj
  linarith only [h₄]

theorem rate_long (ha : 0 ≤ a) {M : ℝ} {p : ℕ} (hm : 1 ≤ M) (hp : ⌈M*k⌉₊ ≤ p) :
    M ≤ rate k p a := by
  have h₁ : M ≤ (p:ℝ)/k := (le_div_iff₀ (by exact_mod_cast NeZero.pos k : (0:ℝ) < k)).mpr
    ((Nat.le_ceil (M*k)).trans (Nat.cast_le.mpr hp))
  have h₂ : 1 ≤ 256*(a+100)^2 := le_trans (by norm_num : (1:ℝ) ≤ 256)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith)))
  exact le_trans (by nlinarith : M ≤ (1+(p:ℝ)/k)^2)
    (le_mul_of_one_le_left (sq_nonneg _) h₂)

end QuantumSwitch.Accuracy.Optimal.Moments
