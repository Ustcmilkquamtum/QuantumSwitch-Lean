import Accuracy.Optimal.Moments.Unified
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # One normalized column estimate in both orientations -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

variable [NeZero k] {j : ℕ}

theorem diag_account {T w : ℝ} (hj : k ≤ j) (hw : 0 ≤ w) (hb : 0 ≤ B) :
    T^2 * (17*(j:ℝ)^2*w + 64*Real.exp (-(j:ℝ))*B) ≤
      T^2 * toll k j B w := by
  have H : 1 ≤ (j:ℝ) := by exact_mod_cast (NeZero.one_le.trans hj)
  have hp := one_le_pow₀ (n := 2) H
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (toll_le hj hw hb)
  have ha : 1 ≤ (j:ℝ)^2 * overhead k := hp.trans
    (le_mul_of_one_le_right (sq_nonneg _) (fee_large _))
  linarith only [mul_nonneg (sq_nonneg (j:ℝ)) hw,show 0 ≤ Real.exp (-(j:ℝ))*B by positivity,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ Real.exp (-(j:ℝ))*B by positivity)]

theorem cross_account {T w : ℝ} (ht : 1 ≤ T) (hj : k ≤ j) (hw : 0 ≤ w) (hb : 0 ≤ B) :
    (columnBudget j T + j*(2*(k:ℝ)+4*T*j))*w + (4*j*T*Real.exp (-(j:ℝ)))*B +
      16*(T*j^2)*Real.exp (-(j:ℝ))*(overhead k*B) ≤ T * toll k j B w := by
  have hp : 0 < T := by linarith
  have H : 1 ≤ (j:ℝ) := by exact_mod_cast (NeZero.one_le.trans hj)
  have h₁ : (k:ℝ) ≤ T*j := (Nat.cast_le.mpr hj).trans (le_mul_of_one_le_left (by positivity) ht)
  have h₂ : 1 ≤ (j:ℝ)*overhead k := H.trans (le_mul_of_one_le_right (by positivity) (fee_large _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (toll_le hj hw hb) hp.le)
  unfold columnBudget
  have h₃ : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (j:ℝ)*w by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (j:ℝ)*T*Real.exp (-(j:ℝ))*B by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ T*(j:ℝ)^2*w by positivity),
    show 0 ≤ T*(j:ℝ)^2*w by positivity,show 0 ≤ (j:ℝ)*T*Real.exp (-(j:ℝ))*B by positivity]

theorem Axes.column_bound (u : Axes k) (c e : Bit) (v : Tape k n × X → ℂ)
    (hl : 1 ≤ ℓ) (hj : k ≤ j) (hb : 0 ≤ B)
    (he : ∀ G : CMatrix (Data k), Admissible ℓ G → energy (u.act n X G) v ≤ B) :
    Column.mass (u.transfer n X c e) 1 v ≤ (den ℓ c e)^2 * toll k j B (weight v) := by
  have ht := one_le_pow₀ (n := 2) hl
  have hc := u.control_count v hl he
  have hp := zero_lt_one.trans_le ht
  have hn := (NeZero.pos k).trans_le hj
  by_cases h : c = e
  · subst e
    simp only [den,↓reduceIte]
    exact (u.mass_diag _ v ht (t := j) (by exact_mod_cast hj)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hc
        (by positivity)) _) (sq_nonneg _)).trans (diag_account hj (weight_nonneg _) hb))
  simp only [den,h,↓reduceIte]
  have hm := Column.mass_le _ _ hp hb (u.control_shear v hl he h)
    (u.transfer_commute n X c e h) (show 0 < j+1 by omega)
  have hr := columnBudget_pos hn hp
  refine (u.count_first v h j hr ht j).trans (le_trans ?_ (cross_account ht hj (weight_nonneg _) hb))
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hc (by positivity)) _)
    ((div_le_div_of_nonneg_right hm (pow_pos hr _).le).trans (high_column hn hp hb))

end QuantumSwitch.Accuracy.Optimal.Moments
