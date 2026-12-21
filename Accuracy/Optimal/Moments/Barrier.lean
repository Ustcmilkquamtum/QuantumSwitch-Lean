import Accuracy.Optimal.Moments.ColumnBound

/-! # A two-parameter bound for complete moves and commutators -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

variable {p s m : ℕ} {D : ℝ}

def slope (k : ℕ) (D : ℝ) (n : ℕ) := 32*D*n/k

def bulk (k : ℕ) (D : ℝ) (n s : ℕ) :=
  D^n * Real.exp (slope k D n * ((s:ℝ)-n))

def radius (k : ℕ) (D : ℝ) (n : ℕ) := bulk k D n 0

def forward (k : ℕ) (D : ℝ) (n l : ℕ) := D^n * Real.exp (slope k D n * l)

theorem bulk_nn (hd : 0 ≤ D) : 0 ≤ bulk k D n s := by unfold bulk; positivity
theorem forward_nn (hd : 0 ≤ D) : 0 ≤ forward k D n s := by unfold forward; positivity

theorem bulk_mono (hd : 0 ≤ D) (hs : s ≤ p) : bulk k D n s ≤ bulk k D n p := by
  have ht : 0 ≤ slope k D n := by unfold slope; positivity
  unfold bulk
  gcongr

theorem radius_sq (k : ℕ) (D : ℝ) (p : ℕ) :
    bulk k D (p+p) p = radius k D p ^2 := by
  unfold radius bulk slope
  rw [pow_add,mul_pow,← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem slope_small (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hn : n ≤ m+m) : slope k D n ≤ 1 := by
  have hd' := zero_le_one.trans hd
  by_cases hk : k = 0
  · simp [slope,hk]
  have hp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  unfold slope
  apply (div_le_one hp).mpr
  have hn' : (n:ℝ) ≤ (m:ℝ)+m := by exact_mod_cast hn
  linarith only [hm,mul_le_mul_of_nonneg_left hn' hd']

theorem radius_ge (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hn : n ≤ m+m) :
    (D/4)^n ≤ radius k D n := by
  have hd' := zero_le_one.trans hd
  have hs := slope_small hd hm hn
  have he : (1:ℝ)/4 ≤ Real.exp (-(slope k D n)) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr hs).trans
      (by linarith [Real.exp_one_lt_three]))
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) he n
  unfold radius bulk
  rw [show D/4 = D*(1/4) by ring,mul_pow,Nat.cast_zero,zero_sub,
    show slope k D n * (-(n:ℝ)) = n * -slope k D n by ring,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem exp_discount {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    Real.exp (-z) + z/2 ≤ 1 := by
  have h : Real.exp (-z) ≤ 1/(z+1) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp z)
  have h' := (le_div_iff₀ (by positivity : 0 < z+1)).mp h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < z+1)
  nlinarith

theorem bulk_step (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hn : n ≤ m+m) (hs : s+1 ≤ n) :
    bulk k D n s + n*(8/(k:ℝ))*bulk k D (n+1) (s+1) ≤ bulk k D n (s+1) := by
  have hd' := zero_le_one.trans hd
  have hz : 0 ≤ slope k D n := by unfold slope; positivity
  have hu := slope_small hd hm hn
  have hp : 0 ≤ bulk k D n (s+1) := bulk_nn hd'
  have hh : bulk k D n s = Real.exp (-(slope k D n)) * bulk k D n (s+1) := by
    unfold bulk
    rw [mul_left_comm,← Real.exp_add]
    push_cast
    ring_nf
  have he : bulk k D (n+1) (s+1) ≤ D*bulk k D n (s+1) := by
    unfold bulk
    rw [pow_succ',← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h₁ : (s:ℝ)+1 ≤ n := by exact_mod_cast hs
    have h₂ : slope k D n ≤ slope k D (n+1) := by unfold slope; gcongr; omega
    push_cast
    nlinarith only [hz,h₂,mul_le_mul_of_nonpos_right h₂ (sub_nonpos.mpr h₁)]
  rw [hh]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _).trans ?_
  rw [show (n:ℝ)*(8/(k:ℝ))*(D*bulk k D n (s+1)) = slope k D n/4*bulk k D n (s+1)
    by unfold slope; ring,← add_mul]
  exact mul_le_of_le_one_left hp (by linarith [exp_discount hz hu])

end QuantumSwitch.Accuracy.Optimal.Moments
