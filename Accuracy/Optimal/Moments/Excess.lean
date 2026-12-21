import Accuracy.Optimal.Moments.LiftInterp

/-! # A threshold depending on the observed matrix norm -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024


theorem Column.mass_add {I J : Type} [Fintype I] [Fintype J] (F : I → CMatrix J)
    (m : ℕ) (v w : J → ℂ) : mass F m (v+w) ≤ 2*(mass F m v + mass F m w) := by
  induction m generalizing v w with
  | zero => exact weight_add_le _ _
  | succ m ih =>
    simp only [mass_succ,Matrix.mulVec_add,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => ih _ _

theorem Column.mass_neg {I J : Type} [Fintype I] [Fintype J] (F : I → CMatrix J)
    (m : ℕ) (v : J → ℂ) : mass F m (-v) = mass F m v := by
  induction m generalizing v with
  | zero => simp [weight]
  | succ m ih => simp only [mass_succ,Matrix.mulVec_neg,ih]

theorem split_cost {m : ℕ} {d q r t p a b v w A B : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hte : t ≤ r)
    (hq : 1 ≤ q) (hd : 0 ≤ d) (hdq : d ≤ q*r)
    (hw : 0 ≤ w) (hB : 0 ≤ B) (h₁ : a ≤ 2*(b+d*w))
    (h₂ : b ≤ p*v + A/r^m) (h₃ : A ≤ 2*(B+d^(m+1)*w)) :
    a ≤ 2*p*v + 6*q^m*d*w + 4*(B/t^m) := by
  have hq' := zero_lt_one.trans_le hq
  have hc : d^(m+1)*w/r^m ≤ q^m*d*w := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd hdq m) hd) hw).trans_eq ?_
    rw [mul_pow]
    ring
  have ha := div_le_div_of_nonneg_right h₃ (pow_nonneg hr.le m)
  have hx := div_le_div_of_nonneg_left hB (pow_pos ht m) (pow_le_pow_left₀ ht.le hte m)
  have hy := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hd (one_le_pow₀ hq (n := m))) hw
  rw [mul_div_assoc,add_div] at ha
  linarith only [h₁,h₂,hc,ha,hx,hy]

def levelPrice (k q m : ℕ) := 6 * ((k:ℝ)*q)^m * (k*(q:ℝ)^2)

def terminal (q : ℕ) (T Z : ℝ) := T * ((q:ℝ)^2 + q*Z^2)

theorem terminal_nn {q : ℕ} {T : ℝ} (ht : 0 ≤ T) (Z : ℝ) : 0 ≤ terminal q T Z := by
  unfold terminal; positivity

theorem terminal_cost {q m k : ℕ} {T B : ℝ} (hb : 0 ≤ B) (hm : m ≤ k)
    (Z : ℝ) :
    terminal q T Z + m*(B*k*load q k*Z^2) ≤ terminal q (T+B) Z := by
  by_cases hk : k = 0
  · subst k; simp only [terminal,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity)
  let _ : NeZero k := ⟨hk⟩
  have hl : 0 ≤ load q k := by unfold load; positivity
  have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
  have hh : m*(B*k*load q k*Z^2) ≤ B*q*Z^2 := by
    refine (mul_le_mul_of_nonneg_right hm' (show 0 ≤ B*k*load q k*Z^2 by positivity)).trans_eq ?_
    conv_rhs => rw [← load_id (k := k) q]
    ring
  unfold terminal
  linarith only [hh,show 0 ≤ B*(q:ℝ)^2 by positivity]

end QuantumSwitch.Accuracy.Optimal.Moments
