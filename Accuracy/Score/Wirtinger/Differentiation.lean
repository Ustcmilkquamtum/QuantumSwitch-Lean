import Accuracy.Score.Wirtinger.Orbit

/-!
# Haar averaging commutes with the physical functional

Pass the real derivative under Haar measure by compactness and a
continuous bound on the closed unit ball around the evaluation point.
-/

open Matrix QIT MeasureTheory Filter QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {f : CMatrix I → CMatrix I}
  {K : CMatrix I}

def average (f : CMatrix I → CMatrix I) (K : CMatrix I) : CMatrix I :=
  ∫ U : Orbit I, f (act U K) ∂unitaryHaarMeasure

omit [Nonempty I] in
theorem jac_continuous (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : CMatrix I × Orbit I => jac f p.1 p.2) := by
  have hu := (act_continuous I).comp (continuous_snd (X := CMatrix I))
  exact ((hf.continuous_fderiv (by simp)).comp (hu.clm_apply continuous_fst)).clm_comp hu

set_option maxHeartbeats 500000 in
theorem jac_integrable (hf : ContDiff ℝ 1 f) (K : CMatrix I) :
    Integrable (jac f K) unitaryHaarMeasure := by
  have hc : Continuous (jac f K) :=
    ((hf.continuous_fderiv (by simp)).comp ((act_continuous I).clm_apply
      (continuous_const (y := K)))).clm_comp (act_continuous I)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const (μ := unitaryHaarMeasure) C).mono' (β := Jac I) (f := jac f K)
    hc.aestronglyMeasurable
    (Eventually.of_forall fun U => hC U (Set.mem_univ _))

theorem average_diff (hf : ContDiff ℝ 1 f) (K : CMatrix I) :
    HasFDerivAt (average f) (∫ U, jac f K U ∂unitaryHaarMeasure) K := by
  have hc (X : CMatrix I) : Continuous (fun U : Orbit I => f (act U X)) :=
    hf.continuous.comp ((act_continuous I).clm_apply continuous_const)
  have hc' := (isCompact_closedBall K 1).prod (isCompact_univ (X := Orbit I))
  obtain ⟨C, hC⟩ := hc'.exists_bound_of_continuousOn (jac_continuous hf).continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun X (U : Orbit I) => f (act U X)) (F' := jac f) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds K one_pos) (Eventually.of_forall fun X =>
      (hc X).aestronglyMeasurable)
    ((hc K).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (jac_integrable hf K).aestronglyMeasurable ?_ (integrable_const C) ?_
  · exact Eventually.of_forall fun U X hX => hC (X,U) ⟨hX, Set.mem_univ _⟩
  · exact Eventually.of_forall fun U X _ =>
      ((hf.differentiable (by simp) (act U X)).hasFDerivAt.comp X (act U).hasFDerivAt)

set_option maxHeartbeats 500000 in
theorem orbit_J (hf : ContDiff ℝ 1 f) (hk : IsUnit K) :
    J (average f) K = ∫ U : Orbit I, J f (act U K) ∂unitaryHaarMeasure := by
  rw [← pairing_eq, (average_diff hf K).fderiv]
  simp only [← pairing_jac f hk]
  exact (ContinuousLinearMap.integral_comp_comm (E := Jac I) (φ := jac f K)
    (pairing K) (jac_integrable hf K)).symm

theorem orbit_integrable (hf : ContDiff ℝ 1 f) (hk : IsUnit K) :
    Integrable (fun U : Orbit I => J f (act U K)) unitaryHaarMeasure := by
  simp only [← pairing_jac f hk]
  have hc : Continuous (jac f K) :=
    ((hf.continuous_fderiv (by simp)).comp ((act_continuous I).clm_apply
      (continuous_const (y := K)))).clm_comp (act_continuous I)
  exact ((pairing K).continuous.comp hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end QuantumSwitch.Accuracy.Score.Wirtinger
