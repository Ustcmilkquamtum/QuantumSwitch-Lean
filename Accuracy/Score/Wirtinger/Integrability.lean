import Accuracy.Score.Wirtinger.Conditional
import Accuracy.Score.Wirtinger.Draw

/-! # Integrability of the physical derivative and the dual test -/

open Matrix QIT Filter MeasureTheory QuantumSwitch.Gaussian Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I]
  {f : CMatrix I → CMatrix I} {K : CMatrix I}

theorem derivative_continuous (hf : ContDiff ℝ 1 f) (hk : IsUnit K) (B : CMatrix I) :
    ContinuousAt (fun X => D f X (lift X B)) K := by
  have hc := (hf.continuous_fderiv (by simp)).continuousAt (x := K)
  have hl := (lift_diff hk B).continuousAt
  simp only [D_apply]
  exact (continuousAt_const (y := (2:ℂ)⁻¹)).smul ((hc.clm_apply hl).sub
    ((continuousAt_const (y := Complex.I)).smul
      (hc.clm_apply ((continuousAt_const (y := Complex.I)).smul hl))))

theorem J_continuous (hf : ContDiff ℝ 1 f) : ContinuousOn (J f) {X | IsUnit X} := by
  change ContinuousOn (fun X => J f X) _
  simp only [J_entry]
  refine ContinuousOn.div_const (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_) _
  intro X hx
  apply ContinuousAt.continuousWithinAt
  exact (entry j i).continuous.continuousAt.comp
    (derivative_continuous hf hx (center (elementary i j)))

variable [Nonempty I]
  (u : Cutoff I) {p : ℝ}

def μ (p : ℝ) : Measure (CMatrix I) := (joint u).map (draw u p)

theorem μ_probability (hp : 0 < p) (hq : p ≤ 1/4) : IsProbabilityMeasure (μ u p) :=
  (Measure.isProbabilityMeasure_map_iff (draw_measurable u hp hq).aemeasurable).mpr inferInstance

theorem μ_units (hp : 0 < p) (hq : p ≤ 1/4) : ∀ᵐ K ∂μ u p, IsUnit K := by
  rw [μ, ae_map_iff (draw_measurable u hp hq).aemeasurable Units.isOpen.measurableSet]
  exact Eventually.of_forall (draw_unit u hp hq)

theorem μ_measurable {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    {g : CMatrix I → E} (hp : 0 < p) (hq : p ≤ 1/4) (hg : ContinuousOn g {K | IsUnit K}) :
    AEStronglyMeasurable g (μ u p) := by
  classical
  let s := {K : CMatrix I | IsUnit K}
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hm : Measurable (s.piecewise g (fun _ => 0)) :=
    hg.measurable_piecewise continuousOn_const Units.isOpen.measurableSet
  exact hm.stronglyMeasurable.aestronglyMeasurable.congr
    ((μ_units u hp hq).mono fun K hk => by simp [s,hk])

theorem J_integrable (hp : 0 < p) (hq : p ≤ 1/4) (hf : ContDiff ℝ 1 f) :
    Integrable (J f) (μ u p) := by
  have hm := μ_measurable u hp hq (J_continuous hf)
  rw [μ, integrable_map_measure hm (draw_measurable u hp hq).aemeasurable]
  obtain ⟨b,hb⟩ := bounded_draw u hp hq (J_continuous hf)
  exact (integrable_const b).mono' (hm.comp_measurable (draw_measurable u hp hq)) hb

theorem dual_integrable (hp : 0 < p) (hq : p ≤ 1/4) (hf : Continuous f) :
    Integrable (fun ω => (S u p ω.1 * f (draw u p ω)).trace) (joint u) := by
  obtain ⟨b,hb⟩ := bounded_draw u hp hq hf.continuousOn
  have hm : AEStronglyMeasurable (fun ω => f (draw u p ω)) (joint u) :=
    (hf.measurable.comp (draw_measurable u hp hq)).aestronglyMeasurable
  have hi := (joint_S u hp).mul_bdd hm hb
  simp only [← trCLM_apply]
  exact (trCLM I).integrable_comp hi

end QuantumSwitch.Accuracy.Score.Wirtinger
