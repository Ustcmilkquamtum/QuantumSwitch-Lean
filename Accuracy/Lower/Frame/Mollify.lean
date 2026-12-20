import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth cutoffs with a dimension-independent Lipschitz estimate

Convolution by a positive, normalized bump preserves a Lipschitz
constant. A clipped distance function therefore gives a smooth
cutoff with the same bound, a plateau on the original set, and
controlled enlargement of its support.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open MeasureTheory Metric Function ContinuousLinearMap
open scoped Convolution NNReal ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem mollify {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f)
    (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    ∃ F : E → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith K F ∧
      (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, (∀ y ∈ ball x r, f y = f x) → F x = f x) := by
  let φ : ContDiffBump (0 : E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g := φ.normed (volume : Measure E)
  let F : E → ℝ := (g ⋆[lsmul ℝ ℝ, volume] f)
  have hn : ∀ x, 0 ≤ g x := φ.nonneg_normed
  have hc : ContDiff ℝ 1 g := φ.contDiff_normed (n := 1)
  have hs : HasCompactSupport g := φ.hasCompactSupport_normed
  have hi : Integrable g := hc.continuous.integrable_of_hasCompactSupport hs
  have hg : (∫ x, g x) = 1 := φ.integral_normed
  have he (x : E) : Integrable (fun t => g t * f (x-t)) :=
    hs.convolutionExists_left (lsmul ℝ ℝ) hc.continuous hf.continuous.locallyIntegrable x
  have hu (x : E) : F x = ∫ t, g t * f (x-t) := rfl
  refine ⟨F,?_,?_,?_,?_⟩
  · exact hs.contDiff_convolution_left (n := 1) (lsmul ℝ ℝ) hc hf.continuous.locallyIntegrable
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,hu,hu,← integral_sub (he x) (he y)]
    refine (norm_integral_le_of_norm_le (hi.mul_const (K * dist x y)) ?_).trans ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn t),← dist_eq_norm]
      apply mul_le_mul_of_nonneg_left _ (hn t)
      simpa using hf.dist_le_mul (x-t) (y-t)
    · rw [integral_mul_const,hg,one_mul]
  · intro x
    rw [hu]
    constructor
    · exact integral_nonneg (fun t => mul_nonneg (hn t) (hb _).1)
    · refine (integral_mono (he x) hi ?_).trans hg.le
      exact fun t => mul_le_of_le_one_right (hn t) (hb _).2
  · exact fun _ h => ContDiffBump.normed_convolution_eq_right (φ := φ) h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
private theorem clipped_distance (S : Set E) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (⟨r⁻¹,by positivity⟩ : ℝ≥0)
      (fun x => max 0 (min 1 (2 - infDist x S / r))) := by
  let K : ℝ≥0 := ⟨r⁻¹,by positivity⟩
  have h : LipschitzWith K (fun x => 2 - infDist x S / r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he := (lipschitz_infDist_pt S).dist_le_mul x y
    rw [NNReal.coe_one,one_mul] at he
    rw [Real.dist_eq] at he
    rw [Real.dist_eq,sub_sub_sub_cancel_left, ← sub_div,abs_div,abs_of_pos hr,
      abs_sub_comm,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have h₀ : LipschitzWith K (fun _ : E => (0 : ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_self]
    positivity
  have h₁ : LipschitzWith K (fun _ : E => (1 : ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_self]
    positivity
  simpa only [max_self] using h₀.max (h₁.min h)

theorem smooth_cutoff (S : Set E) {r : ℝ} (hr : 0 < r) :
    ∃ F : E → ℝ, ContDiff ℝ 1 F ∧
      LipschitzWith (⟨r⁻¹,by positivity⟩ : ℝ≥0) F ∧
      (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ S, F x = 1) ∧
      tsupport F ⊆ {x | infDist x S ≤ 3*r} := by
  let f := fun x => max 0 (min 1 (2 - infDist x S / r))
  have hf (x : E) : f x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨F,hc,hl,hb,he⟩ := mollify (clipped_distance S hr) hf hr
  have h₁ (x : E) (hx : infDist x S ≤ r) : f x = 1 := by
    have ht : 1 ≤ 2 - infDist x S / r := by
      linarith only [(div_le_one hr).mpr hx]
    exact (congrArg (max 0) (min_eq_left ht)).trans (max_eq_right zero_le_one)
  have h₀ (x : E) (hx : 2*r ≤ infDist x S) : f x = 0 := by
    apply max_eq_left
    exact (min_le_right _ _).trans (sub_nonpos.mpr ((le_div_iff₀ hr).mpr hx))
  refine ⟨F,hc,hl,hb,?_,?_⟩
  · intro x hx
    have hu := h₁ x ((infDist_le_dist_of_mem hx).trans (by simpa using hr.le))
    exact (he x (fun y hy => (h₁ y ((infDist_le_dist_of_mem hx).trans
      (mem_ball.mp hy).le)).trans hu.symm)).trans hu
  · apply closure_minimal _ (isClosed_le (lipschitz_infDist_pt S).continuous continuous_const)
    intro x hx
    change infDist x S ≤ 3*r
    by_contra! h
    apply hx
    have hx₀ := h₀ x (by linarith only [h,hr])
    refine (he x ?_).trans hx₀
    intro y hy
    have hxy := (lipschitz_infDist_pt S).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le] at hxy
    exact (h₀ y (by linarith only [hxy.1,h,mem_ball.mp hy])).trans hx₀.symm

end QuantumSwitch.Accuracy.Lower.Frame
