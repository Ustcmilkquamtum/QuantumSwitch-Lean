import Accuracy.Optimal.Precision.Integrate

/-!
# Detecting a signal after Haar averaging

The response may already be averaged over all visible frames. The test
matrix is allowed to depend on the varying private metric and need not
be Hermitian. No dimension factor is paid for scalarizing the error.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Gaussian MeasureTheory

namespace Prior.Window

variable [NeZero k] {O : Angles k K} (W : Window O) {z ε R : ℝ}

def amount := ∫ x, W.w x ∂standard (Ix k)

def total (z : ℝ) (f : Form k) := ∫ x, W.wC x * signal z f x ∂standard (Ix k)

omit [NeZero k] in
theorem amount_lower : 1/2 ≤ W.amount := W.mass

theorem total_ideal (hz : 0 < z) : ‖W.total z (ideal k z)‖ = W.amount / 2 := by
  have hn : 0 ≤ W.amount := (by norm_num : (0 : ℝ) ≤ 1/2).trans W.amount_lower
  rw [total]
  simp_rw [ideal_signal k hz,wC]
  rw [integral_mul_const,integral_complex_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    ← amount,abs_of_nonneg hn,norm_inv,Complex.norm_ofNat,div_eq_mul_inv]

omit [NeZero k] in
theorem total_bound {f : Form k} (h : ∀ x ∈ tsupport W.w, ‖signal z f x‖ ≤ R) :
    ‖W.total z f‖ ≤ W.amount * R := by
  rw [total,amount,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((W.regular.continuous.integrable_of_hasCompactSupport W.compact).mul_const R) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [wC,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W.bounds x).1]
  by_cases hx : x ∈ tsupport W.w
  · exact mul_le_mul_of_nonneg_left (h x hx) (W.bounds x).1
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem total_error {f : Form k} (hf : Smooth f) (hz : 0 < z) (hε : 0 ≤ ε)
    (h : ∀ x ∈ tsupport W.w,
      ‖contract (W.score x) (f x) - contract (W.score x) (ideal k z x)‖ ≤ 64*k*(4*ε)) :
    ‖W.total z f - W.total z (ideal k z)‖ ≤ 8192 * ε / z := by
  have hd := W.transfer z hf
  have hi := W.transfer z (ideal_smooth k z)
  rw [total,total,← integral_sub hd.left hi.left,(hd.sub hi).eq]
  have hp : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine (norm_integral_le_of_norm_le
    (integrable_const (μ := standard (Ix k)) (8192 * ε / z)) ?_).trans (by simp)
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport W.w
  · rw [← mul_sub,norm_mul]
    refine (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [factor,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (size_pos k hz),size]
    field_simp
    ring
  · simp [W.score_off hx,contract]
    positivity

include W in
theorem squeeze {f : Form k} (hf : Smooth f) (hz : 0 < z) (hz' : z ≤ 1/2)
    (hε : 0 ≤ ε)
    (h : ∀ (x : Point k) (G : Geometry k), metric G = matrix z x → Allowed O z G →
      ‖signal z f x‖ ≤ R)
    (he : ∀ (x : Point k) (G : Geometry k), metric G = matrix z x → Allowed O z G →
      ∀ (P : CMatrix (Pair k)), Bound ((64*(k:ℝ))^2) P →
        ‖contract P (f x) - contract P (ideal k z x)‖ ≤ 64*k*(4*ε)) :
    1/2 ≤ R + 16384 * ε / z := by
  have ha : ∀ x ∈ tsupport W.w, ∃ G : Geometry k, metric G = matrix z x ∧ Allowed O z G :=
    fun x hx => physical hz hz' (W.support hx)
  have hu := W.total_bound (z := z) (f := f) (R := R) (fun x hx => by
    obtain ⟨G,hg,hp⟩ := ha x hx
    exact h x G hg hp)
  have hv := W.total_error hf hz hε (fun x hx => by
    obtain ⟨G,hg,hp⟩ := ha x hx
    exact he x G hg hp _ (W.score_bound hx))
  have he' := norm_sub_le (W.total z f) (W.total z f - W.total z (ideal k z))
  rw [sub_sub_cancel,W.total_ideal hz] at he'
  have hm : 1/2 ≤ W.amount := W.amount_lower
  have hn : 0 < W.amount := lt_of_lt_of_le (by norm_num) hm
  have hi := mul_le_mul_of_nonneg_right hm (show 0 ≤ ε / z by positivity)
  apply le_of_mul_le_mul_left _ hn
  rw [show 16384 * ε / z = 16384 * (ε / z) by ring]
  rw [show 8192 * ε / z = 8192 * (ε / z) by ring] at hv
  linarith only [hu,hv,he',hi]

end Prior.Window

end QuantumSwitch.Accuracy.Optimal.Precision
