import Accuracy.Optimal.Shared.PickedMean

/-! # From one large direction to a lower bound on the exponential average -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

theorem tangent_sum {I : Type} [Fintype I] (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    {a : ℝ} (ha : (∑ i, p i) * a ≤ ∑ i, p i * f i) :
    (∑ i, p i) * Real.exp a ≤ ∑ i, p i * Real.exp (f i) := by
  have hh (i : I) : p i * ((f i - a + 1) * Real.exp a) ≤ p i * Real.exp (f i) := by
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f i - a)) (Real.exp_pos a).le
    rwa [← Real.exp_add,sub_add_cancel] at h
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hh i))
  simp only [← mul_assoc,← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos a).le
  simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  linarith

variable {T : Type} [Fintype T] [DecidableEq T]

def realForm (B : CMatrix T) (u : T → ℂ) : ℝ := (star u ⬝ᵥ B *ᵥ u).re

omit [DecidableEq T] in
theorem realForm_ray (u v : T → ℂ) : realForm (ray u) v = ‖star u ⬝ᵥ v‖^2 := by
  rw [realForm,ray_form,Complex.ofReal_re]

omit [DecidableEq T] in
theorem mul_ray_trace (B : CMatrix T) (v : T → ℂ) :
    (B * ray v).trace.re = realForm B v := by
  rw [ray,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm,realForm]

omit [DecidableEq T] in
theorem realForm_smul (a : ℝ) (B : CMatrix T) (u : T → ℂ) :
    realForm (a • B) u = a * realForm B u := by
  rw [realForm,realForm,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]

omit [DecidableEq T] in
theorem realForm_sub (A B : CMatrix T) (u : T → ℂ) :
    realForm (A-B) u = realForm A u - realForm B u := by
  rw [realForm,realForm,realForm,sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem realForm_one (u : T → ℂ) : realForm (1 : CMatrix T) u = lengthSq u := by
  rw [realForm,one_mulVec,← lengthSq_inner,Complex.ofReal_re]

namespace RowRule

variable [Nonempty T] (F : RowRule T (Fintype.card T+1))

theorem picked_score {u : T → ℂ} (hu : lengthSq u = 1) (B : CMatrix T) :
    ∑ j, F.pickedWeight u j * realForm B (F.sample j) =
      B.trace.re + (Fintype.card T : ℝ) * realForm B u := by
  have h := congrArg (fun M => (B * M).trace.re) (F.picked_matrix hu)
  simpa only [Matrix.mul_sum,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,trace_sum,
    trace_add,trace_smul,Complex.real_smul,Complex.re_sum,Complex.add_re,
    Complex.re_ofReal_mul,mul_ray_trace] using h

theorem picked_upper {u : T → ℂ} (hu : lengthSq u = 1) (j : Fin F.size) :
    F.pickedWeight u j ≤ ((Fintype.card T : ℝ) + Fintype.card T) *
      Real.exp (3 * Fintype.card T) * F.weight j := by
  let k := Fintype.card T
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (Fintype.card_pos (α := T))
  have hd : symDimension k (k+1) ≤ Real.exp (3*k) := by
    refine (symDimension_exp (k := k) (k+1) 0).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    rw [neg_zero,Real.exp_zero]
    linarith
  have hw : ‖star (F.sample j) ⬝ᵥ u‖^2 ≤ 1 := by
    have h := lengthSq_dot (star (F.sample j)) u
    rwa [star_length,F.unit,hu,one_mul] at h
  have he := mul_le_of_le_one_right (F.weight_nonneg j)
    (show (‖star (F.sample j) ⬝ᵥ u‖^2)^k ≤ 1 from pow_le_one₀ (sq_nonneg _) hw)
  rw [pickedWeight,mul_assoc]
  exact mul_le_mul (by push_cast; change (k : ℝ) + _ ≤ (k : ℝ) + k; linarith)
    (mul_le_mul hd he (mul_nonneg (F.weight_nonneg j) (by positivity)) (Real.exp_pos _).le)
      (mul_nonneg (symDimension_pos Fintype.card_pos _).le
        (mul_nonneg (F.weight_nonneg _) (by positivity))) (by positivity)

theorem directional_lower {u : T → ℂ} (hu : lengthSq u = 1) (B : CMatrix T)
    {a : ℝ} (ha : -(Fintype.card T : ℝ) * a ≤ B.trace.re) :
    Real.exp ((realForm B u - a)/2 - 3 * Fintype.card T) ≤
      ∑ j, F.weight j * Real.exp (realForm B (F.sample j)) := by
  let k := Fintype.card T
  have hk : 0 < (k : ℝ) := by exact_mod_cast Fintype.card_pos (α := T)
  have ht := tangent_sum (F.pickedWeight u) (fun j => realForm B (F.sample j))
    (F.pickedWeight_nonneg u) (a := (realForm B u - a)/2) (by
      rw [F.picked_total hu,F.picked_score hu]
      linarith)
  rw [F.picked_total hu] at ht
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _),mul_comm]
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ)+k by positivity)
  refine ht.trans ?_
  rw [← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.picked_upper hu j) (Real.exp_pos _).le

end RowRule
end QuantumSwitch.Accuracy.Optimal.Shared
