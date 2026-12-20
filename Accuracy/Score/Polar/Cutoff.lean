import Accuracy.Score.Polar.Space
import Accuracy.Lower.Frame.Mollify
import QuantumSwitch.Gaussian.BlockNorm

/-!
# Smooth cutoff on the Hermitian operator ball

Use convolution as in the construction of the private-record cutoff,
retaining smoothness of every order and a dimension-free Lipschitz bound.
-/

open Matrix QIT MeasureTheory Metric Function ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Convolution NNReal ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

structure Window (I : Type) [Fintype I] [DecidableEq I] where
  ξ : Herm I → ℝ
  smooth : ContDiff ℝ ∞ ξ
  lip : LipschitzWith 8 ξ
  bounds : ∀ H, ξ H ∈ Set.Icc 0 1
  plateau : ∀ H, ‖H‖ ≤ 1/4 → ξ H = 1
  support : ∀ H ∈ tsupport ξ, ‖H‖ ≤ 7/16

private def clipped {E : Type} [NormedAddCommGroup E] (x : E) : ℝ :=
  max 0 (min 1 (13/4 - 8 * ‖x‖))

private theorem clipped_lip {E : Type} [NormedAddCommGroup E] :
    LipschitzWith 8 (clipped (E := E)) := by
  have h (c : ℝ) : LipschitzWith 8 (fun _ : E => c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_self]
    positivity
  have ht : LipschitzWith 8 (fun x : E => 13/4 - 8 * ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8)]
    norm_num
    exact abs_norm_sub_norm_le y x |>.trans_eq ((dist_eq_norm y x).symm.trans (dist_comm _ _))
  unfold clipped
  simpa only [max_self] using (h 0).max ((h 1).min ht)

def radius (I : Type) [Fintype I] : ℝ := 1 / (32 * ((Fintype.card I : ℝ) + 1))

omit [DecidableEq I] in
theorem radius_small (I : Type) [Fintype I] : radius I ≤ 1/32 := by
  unfold radius
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])

def bump (I : Type) [Fintype I] [DecidableEq I] : ContDiffBump (0 : ↥(Herm I)) :=
  let h : 0 < radius I := by unfold radius; positivity
  ⟨radius I / 2, radius I, half_pos h, half_lt_self h⟩

/-- In every dimension the convolution is supported in the same
Hilbert–Schmidt ball. -/
theorem smoothing_support (μ : Measure (Herm I)) [Measure.IsAddHaarMeasure μ]
    {Y : Herm I} (hY : Y ∈ tsupport ((bump I).normed μ)) :
    Real.sqrt ((Y.valᴴ * Y.val).trace.re) ≤ 1/32 := by
  rw [ContDiffBump.tsupport_normed_eq, mem_closedBall, dist_zero_right] at hY
  change ‖Y.val‖ ≤ radius I at hY
  have hr : 0 ≤ radius I := by unfold radius; positivity
  have hs : (Fintype.card I : ℝ) * radius I ≤ 1/32 := by
    rw [radius, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  calc
    _ ≤ ∑ _ : I, ∑ _ : I, radius I ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((Gaussian.entry_control Y.val j i).trans hY) 2
    _ = ((Fintype.card I : ℝ) * radius I)^2 := by simp; ring
    _ ≤ (1/32:ℝ)^2 := pow_le_pow_left₀ (by positivity) hs 2

theorem window_exists (I : Type) [Fintype I] [DecidableEq I] : Nonempty (Window I) := by
  let E := ↥(Herm I)
  let _ : MeasureSpace E := ⟨Measure.addHaar⟩
  let _ : Measure.IsAddHaarMeasure (volume : Measure E) :=
    inferInstanceAs (Measure.IsAddHaarMeasure Measure.addHaar)
  let φ : ContDiffBump (0 : E) := bump I
  have hr : 0 < radius I := by unfold radius; positivity
  have hh := radius_small I
  let g := φ.normed (volume : Measure E)
  let F : E → ℝ := (g ⋆[lsmul ℝ ℝ, volume] clipped)
  have hf := clipped_lip (E := E)
  have hb (x : E) : clipped x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hn : ∀ x, 0 ≤ g x := φ.nonneg_normed
  have hc : ContDiff ℝ ∞ g := φ.contDiff_normed (n := ⊤)
  have hs : HasCompactSupport g := φ.hasCompactSupport_normed
  have hi : Integrable g := hc.continuous.integrable_of_hasCompactSupport hs
  have hg : (∫ x, g x) = 1 := φ.integral_normed
  have he (x : E) : Integrable (fun t => g t * clipped (x-t)) :=
    hs.convolutionExists_left (lsmul ℝ ℝ) hc.continuous hf.continuous.locallyIntegrable x
  have hu (x : E) : F x = ∫ t, g t * clipped (x-t) := rfl
  refine ⟨⟨F,?_,?_,?_,?_,?_⟩⟩
  · exact hs.contDiff_convolution_left (n := ⊤) (lsmul ℝ ℝ) hc hf.continuous.locallyIntegrable
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,hu,hu,← integral_sub (he x) (he y)]
    refine (norm_integral_le_of_norm_le (hi.mul_const ((8:ℝ≥0) * dist x y)) ?_).trans ?_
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
  · intro x hx
    have h₁ (y : E) (hy : y ∈ ball x (radius I)) : clipped y = 1 := by
      have hl : ‖y‖ ≤ dist y x + ‖x‖ := by rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
      rw [clipped, min_eq_left (by linarith [mem_ball.mp hy]), max_eq_right zero_le_one]
    have h' := h₁ x (mem_ball_self hr)
    exact (ContDiffBump.normed_convolution_eq_right (φ := φ) (g := clipped) (x₀ := x)
      (μ := volume) (fun y hy => (h₁ y hy).trans h'.symm)).trans h'
  · apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
    intro x hx
    change ‖x‖ ≤ 7 / 16
    by_contra! h
    apply hx
    have h₀ (y : E) (hy : y ∈ ball x (radius I)) : clipped y = 0 := by
      have hl : ‖x‖ ≤ dist y x + ‖y‖ := by rw [dist_comm, dist_eq_norm]; exact norm_le_norm_sub_add _ _
      exact max_eq_left ((min_le_right _ _).trans (by linarith [mem_ball.mp hy]))
    have h' := h₀ x (mem_ball_self hr)
    exact (ContDiffBump.normed_convolution_eq_right (φ := φ) (g := clipped) (x₀ := x)
      (μ := volume) (fun y hy => (h₀ y hy).trans h'.symm)).trans h'

theorem Window.compact (w : Window I) : HasCompactSupport w.ξ := by
  refine (isCompact_closedBall (0 : Herm I) (7/16)).of_isClosed_subset (isClosed_tsupport _) ?_
  intro H hH
  rw [mem_closedBall,dist_zero_right]
  exact w.support H hH

end QuantumSwitch.Accuracy.Score.Polar
