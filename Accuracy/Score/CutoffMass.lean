import Accuracy.Score.Cutoff

/-! # The Gaussian cutoff on raw coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score.Cutoff
open Matrix MeasureTheory Metric QIT Gaussian
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable (u : Cutoff I)

def g (x : I × I → ℂ) : ℂ := u.F (array x)

theorem smooth_g : ContDiff ℝ 1 u.g :=
  Complex.ofRealCLM.contDiff.comp (u.smooth.comp (reshape I).contDiff)

theorem bound_g (x : I × I → ℂ) : ‖u.g x‖ ≤ 1 := by
  rw [g, Complex.norm_real, Real.norm_of_nonneg (u.bounds _).1]
  exact (u.bounds _).2

theorem support_g :
    tsupport u.g ⊆ (reshape I) ⁻¹' closedBall (0 : CMatrix I) (14 * root I) := by
  apply closure_minimal _ (isClosed_closedBall.preimage (reshape I).continuous)
  intro x hx
  have h : array x ∈ Function.support u.F := by
    simpa [Function.mem_support, g] using hx
  simpa only [Set.mem_preimage, reshape_apply, mem_closedBall, dist_zero_right] using
    u.support _ (subset_closure h)

theorem compact_g : HasCompactSupport u.g :=
  ((reshape I).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_tsupport _) u.support_g

theorem norm_le (x : I × I → ℂ) (hx : x ∈ tsupport u.g) :
    ‖array x‖ ≤ 14 * root I := by
  simpa only [Set.mem_preimage, reshape_apply, mem_closedBall, dist_zero_right] using u.support_g hx

theorem integrable : Integrable (fun x => u.F (array x)) (standard (I × I)) :=
  ((u.smooth.continuous.comp (reshape I).continuous).integrable_of_hasCompactSupport
    (by
      have he : Function.support (fun x => u.F (array x)) = Function.support u.g := by
        ext x; simp [Function.mem_support, g]
      change IsCompact (closure (Function.support (fun x => u.F (array x))))
      rw [he]
      exact u.compact_g))

theorem mass : 1 / 2 ≤ ∫ x, u.F (array x) ∂(standard (I × I)) := by
  let s := {x : I × I → ℂ | 8 * root I < ‖array x‖}
  let μ := standard (I × I)
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (reshape I).continuous.norm.measurable
  have hs' : 1 / 2 ≤ μ.real sᶜ := by
    rw [measureReal_compl hs, probReal_univ]
    have h : μ.real s ≤ 1 / 2 := gaussian_tail I
    linarith
  rw [← integral_indicator_one hs.compl] at hs'
  refine hs'.trans (integral_mono ((integrable_const 1).indicator hs.compl) u.integrable ?_)
  intro x
  dsimp only
  by_cases hx : x ∈ sᶜ
  · rw [Set.indicator_of_mem hx, u.plateau _ (not_lt.mp hx)]
    exact le_rfl
  · rw [Set.indicator_of_notMem hx]
    exact (u.bounds _).1

end QuantumSwitch.Accuracy.Score.Cutoff
