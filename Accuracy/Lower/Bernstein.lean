import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A Bernstein bound at the centre of a diameter

For the mixed response in §5.1 we only need a uniform constant times
the degree. Multiplying the trigonometric substitution by z^m clears
the pole. The symmetry z ↦ -1/z then provides a bound just outside the
unit circle, where Cauchy's estimate applies.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower

open Complex Metric Filter
open scoped Topology ComplexConjugate

theorem disk_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R C : ℝ} (hR : 0 < R) (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖f z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := 0) (r := R))
      hf.diffContOnCl _ (z := z)
  · simpa [closure_ball _ hR.ne', mem_closedBall] using hz
  · simpa [frontier_ball _ hR.ne', mem_sphere] using hb

def diam (z : ℂ) : ℂ := (z - z⁻¹) * (-I / 2)

@[simp] theorem diam_one : diam 1 = 0 := by simp [diam]

theorem diam_circle {z : ℂ} (h : ‖z‖ = 1) : diam z = z.im := by
  have hc : z⁻¹ = conj z := inv_eq_of_mul_eq_one_right (by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num)
  rw [diam, hc, Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -(z.im : ℂ) * Complex.I_sq

theorem diam_reflect (z : ℂ) : diam (-z⁻¹) = diam z := by
  simp [diam, sub_eq_add_neg, add_comm]

theorem diam_deriv : HasDerivAt diam (-I) 1 := by
  convert (((hasDerivAt_id' (1 : ℂ)).sub (hasDerivAt_inv one_ne_zero)).mul_const (-I / 2)) using 1
  · rfl
  · norm_num
    ring

/-- A degree certificate adapted to the real diameter test. -/
structure Diameter (m : ℕ) (f : ℂ → ℂ) (d : ℂ) : Prop where
  derivative : HasDerivAt f d 0
  lift : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ≠ 0, F z = z ^ m * f (diam z)

namespace Diameter

variable {m : ℕ} {f g : ℂ → ℂ} {d e : ℂ}

theorem const (m : ℕ) (a : ℂ) : Diameter m (fun _ => a) 0 where
  derivative := hasDerivAt_const _ _
  lift := ⟨fun z => z ^ m * a, (differentiable_id.pow m).mul_const _, fun _ _ => rfl⟩

theorem sub (hf : Diameter m f d) (hg : Diameter m g e) :
    Diameter m (fun t => f t - g t) (d - e) where
  derivative := hf.derivative.sub hg.derivative
  lift := by
    obtain ⟨F, hF, h1⟩ := hf.lift
    obtain ⟨G, hG, h2⟩ := hg.lift
    refine ⟨fun z => F z - G z, hF.sub hG, ?_⟩
    intro z hz
    dsimp only
    rw [h1 z hz, h2 z hz, mul_sub]

theorem next (hf : Diameter m f d) (hg : Diameter m g e) :
    Diameter (m + 1) (fun t => f t + t * g t) (d + g 0) where
  derivative := by
    have ht := hf.derivative.add ((hasDerivAt_id' (0 : ℂ)).mul hg.derivative)
    simp only [one_mul, zero_mul, add_zero] at ht
    exact ht
  lift := by
    obtain ⟨F, hF, h1⟩ := hf.lift
    obtain ⟨G, hG, h2⟩ := hg.lift
    refine ⟨fun z => z * F z + (z ^ 2 - 1) * (-I / 2) * G z, ?_, ?_⟩
    · exact (differentiable_id.mul hF).add
        ((((differentiable_id.pow 2).sub_const 1).mul_const _).mul hG)
    intro z hz
    dsimp only
    rw [h1 z hz, h2 z hz, pow_succ]
    unfold diam
    field_simp
    ring

theorem linear (hm : 0 < m) (a b : ℂ) :
    Diameter m (fun t => a + t * b) b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa using (const k a).next (const k b)

private theorem derivative_lift (hf : Diameter m f d) {F : ℂ → ℂ}
    (hF : ∀ z ≠ 0, F z = z ^ m * f (diam z)) :
    deriv F 1 = (m : ℂ) * f 0 + d * (-I) := by
  have h1 : HasDerivAt f d (diam 1) := by rw [diam_one]; exact hf.derivative
  have h2 : HasDerivAt F ((m : ℂ) * f 0 + d * (-I)) 1 := by
    have h := (hasDerivAt_pow m (1 : ℂ)).mul (h1.comp 1 diam_deriv)
    simp only [diam_one, one_pow, mul_one, one_mul, Function.comp_def] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
    exact hF z hz
  exact h2.deriv

theorem bernstein (hf : Diameter m f d) (hm : 0 < m)
    {B : ℝ} (h : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ B) :
    ‖d‖ ≤ (Real.exp 1 ^ 2 + 1) * m * B := by
  obtain ⟨F, hF, hfz⟩ := hf.lift
  have h0 : ‖f 0‖ ≤ B := by simpa using h 0 (by simp)
  have hB := (norm_nonneg _).trans h0
  have hin (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖F z‖ ≤ B := by
    apply disk_bound hF zero_lt_one _ hz
    intro w hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    rw [hfz w hw0, norm_mul, norm_pow, hw, one_pow, one_mul, diam_circle hw]
    exact h w.im ((Complex.abs_im_le_norm w).trans hw.le)
  have hr : 0 < (m : ℝ)⁻¹ := by positivity
  have hs (z : ℂ) (hz : z ∈ sphere (1 : ℂ) (m : ℝ)⁻¹) :
      ‖F z‖ ≤ Real.exp 1 ^ 2 * B := by
    by_cases hz1 : ‖z‖ ≤ 1
    · refine (hin z hz1).trans ?_
      exact le_mul_of_one_le_left hB (one_le_pow₀ (Real.one_le_exp (by norm_num)))
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (lt_of_not_ge hz1))
    have hzinv : ‖-z⁻¹‖ ≤ 1 := by
      rw [norm_neg, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hz1)
    have hl := hin (-z⁻¹) hzinv
    rw [hfz _ (neg_ne_zero.mpr (inv_ne_zero hz0)), diam_reflect, norm_mul, norm_pow,
      norm_neg, norm_inv, inv_pow, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖z‖ ^ m)] at hl
    have hz2 : ‖z‖ ≤ 1 + (m : ℝ)⁻¹ := by
      rw [mem_sphere, dist_eq_norm] at hz
      simpa [hz, add_comm] using (norm_add_le (z - 1) (1 : ℂ))
    have hg : ‖z‖ ^ m ≤ Real.exp 1 :=
      (pow_le_pow_left₀ (norm_nonneg _) hz2 m).trans Real.one_add_inv_pow_le_exp
    rw [hfz z hz0, norm_mul, norm_pow, sq, mul_assoc]
    exact mul_le_mul hg (hl.trans (mul_le_mul_of_nonneg_right hg hB))
      (norm_nonneg _) (Real.exp_pos _).le
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hF.diffContOnCl hs
  rw [hf.derivative_lift hfz, div_inv_eq_mul] at hd
  have ht := norm_sub_le ((m : ℂ) * f 0 + d * (-I)) ((m : ℂ) * f 0)
  rw [add_sub_cancel_left, norm_mul, norm_neg, Complex.norm_I, mul_one,
    norm_mul, Complex.norm_natCast] at ht
  nlinarith [mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ m)]

end Diameter
end QuantumSwitch.Accuracy.Lower
