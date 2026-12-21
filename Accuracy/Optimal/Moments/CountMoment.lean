import Accuracy.Optimal.Moments.BasicColumn

/-! # Paying for the selected count inside the first-moment bound -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame
open scoped Kronecker ComplexOrder MatrixOrder

theorem small_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (x/2) ≤ 1+x := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(x/2)))
    (show (0:ℝ) ≤ 1+x by positivity)
  rw [Real.exp_neg,inv_mul_eq_div] at he
  rw [← one_mul (Real.exp _)]
  exact (le_div_iff₀ (Real.exp_pos _)).mp (show (1:ℝ) ≤ (1+x)/Real.exp (x/2) by
    nlinarith)

theorem count_point {T : ℝ} (ht : 1 ≤ T) (b : ℝ) (n : ℕ) :
    (n:ℝ) ≤ 2*T*b + 2*T*Real.exp (-b) * (1+1/T)^n := by
  have hp : 0 < T := by linarith
  have he := pow_le_pow_left₀ (Real.exp_pos _).le
    (small_exp (by positivity : 0 ≤ 1/T) (one_div_le_one_div_of_le (by norm_num) ht |>.trans
      (by norm_num : (1:ℝ) / 1 ≤ 1))) n
  rw [← Real.exp_nat_mul] at he
  have hz := Real.add_one_le_exp (-b + n * (1/T/2))
  rw [Real.exp_add] at hz
  have hv := mul_le_mul_of_nonneg_left
    (hz.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)) (show 0 ≤ 2*T by positivity)
  have hi : 2*T*(n*(1/T/2)) = (n:ℝ) := by field_simp
  linarith

variable {k n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
namespace Axes

def countWeight (u : Axes k) (T : ℝ) (v : Tape k n × X → ℂ) : ℝ :=
  ∑ s : Finset (Fin n), (1+1/T)^s.card * weight (u.readCut s X *ᵥ v)

theorem countWeight_eq (u : Axes k) (T : ℝ) (v : Tape k n × X → ℂ) :
    u.countWeight T v =
      energy (power n (1 + (1/T:ℝ) • u.select) ⊗ₖ (1 : CMatrix X)) v := by
  rw [countWeight,readCut_tilt]
  have h : (((1+1/T:ℝ):ℂ) • u.select + (1-u.select)) = 1 + (1/T:ℝ) • u.select := by
    rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,Complex.coe_smul]
    abel
  rw [h]

theorem count_first [NeZero k] (u : Axes k) (v : Tape k n × X → ℂ)
    {c e : Bit} (h : c ≠ e) (m : ℕ) {r T : ℝ} (hr : 0 < r) (ht : 1 ≤ T) (b : ℝ) :
    Column.mass (u.transfer n X c e) 1 v ≤
      (r + m*(2*k+4*T*b))*weight v + (4*m*T*Real.exp (-b))*u.countWeight T v +
        Column.mass (u.transfer n X c e) (m+1) v / r^m := by
  rw [mass_split _ h 1,mass_split _ h (m+1),← u.readCut_total v,countWeight,
    Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  refine (basic_first h m hr _).trans (add_le_add_left ?_ _)
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (count_point ht b s.card)
    (show (0:ℝ) ≤ 2*m by positivity)) (weight_nonneg (u.readCut s X *ᵥ v))
  linarith only [hv]

end Axes
end QuantumSwitch.Accuracy.Optimal.Moments
