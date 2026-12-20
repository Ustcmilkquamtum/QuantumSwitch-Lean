import Accuracy.Score.Wirtinger.Integrability
import Accuracy.Score.Wirtinger.GeneralParts
import Accuracy.Score.Wirtinger.Interior

/-!
# Physical law and operator score on K

The observation K takes values in a compact set of admissible tests.
We use one conditional score matrix for every smooth response.
-/

open Matrix QIT Filter MeasureTheory QuantumSwitch.Gaussian Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (u : Cutoff I) {p : ℝ} {f : CMatrix I → CMatrix I}

theorem admissible (hp : 0 < p) (hq : p ≤ 1/4) :
    ∃ A : Set (CMatrix I), IsCompact A ∧ (∀ᵐ K ∂μ u p, K ∈ A) ∧
      ∀ K ∈ A, IsUnit K ∧ Interior p K ∧ ∃ L, Test p K L := by
  have hc := (region_compact u).image_of_continuousOn (sample_continuous u hp hq)
  refine ⟨sample p '' region u, hc, ?_, ?_⟩
  · rw [μ, ae_map_iff (p := fun K => K ∈ sample p '' region u)
      (draw_measurable u hp hq).aemeasurable hc.measurableSet]
    exact (region_full u).mono fun ω hω => ⟨ω,hω,(draw_eq u p hω).symm⟩
  · rintro _ ⟨ω,hω,rfl⟩
    exact ⟨sample_unit u hp hq hω, sample_interior u hp hq hω, _, point_test u hp hq hω.1 _⟩

theorem draw_integral (p : ℝ) (g : Raw I → CMatrix I → ℂ)
    (h : Integrable (fun ω => g ω.1 (draw u p ω)) (joint u)) :
    (∫ ω, g ω.1 (draw u p ω) ∂joint u) = expectation u p g := by
  rw [joint_integral _ _ h, expectation]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport u.g
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [draw_eq u p (ω := (x,U)) ⟨hx, Set.mem_univ _⟩]
    rfl
  have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  rw [hz, zero_mul, zero_mul]

theorem J_expectation (hp : 0 < p) (hq : p ≤ 1/4) (hf : ContDiff ℝ 1 f) :
    (∫ K, J f K ∂μ u p) = expectation u p (fun _ K => J f K) := by
  have hm := J_integrable u hp hq hf
  rw [μ, integral_map (draw_measurable u hp hq).aemeasurable hm.aestronglyMeasurable]
  exact draw_integral u p (fun _ K => J f K) (hm.comp_measurable (draw_measurable u hp hq))

theorem score_field (hp : 0 < p) (hq : p ≤ 1/4) :
    ∃ T : CMatrix I → CMatrix I, StronglyMeasurable T ∧
      (∀ K, (T K).trace = 0) ∧ Integrable T (μ u p) ∧
      (∫ K, ‖T K‖ ∂μ u p) ≤ 4096 / p ∧
      ∀ f : CMatrix I → CMatrix I, ContDiff ℝ 1 f →
        MeanIdentity (μ u p) (J f) (fun K => (T K * f K).trace) := by
  have hK := draw_measurable u hp hq
  have hz := joint_S u hp
  obtain ⟨T,hT,ht,he⟩ := condition (draw u p) hz (fun ω => S_trace u p ω.1)
  refine ⟨T,hT,ht,condition_integrable hK hT he,
    (condition_norm hK hT he).trans (joint_S_norm u hp), ?_⟩
  intro f hf
  have hi := dual_integrable u hp hq hf.continuous
  have h := condition_pair hK hT he hz hf.continuous.stronglyMeasurable hi
  refine ⟨J_integrable u hp hq hf,h.1,?_⟩
  rw [J_expectation u hp hq hf, normalized_parts u hf hp hq]
  exact ((draw_integral u p (fun x K => (S u p x * f K).trace) hi).symm.trans h.2.symm)

/-- Physical integration by parts with one law and one traceless score,
uniform over all continuously differentiable responses. -/
theorem score_parts (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (hp : 0 < p) (hq : p ≤ 1/4) :
    ∃ (ν : Measure (CMatrix I)) (T : CMatrix I → CMatrix I) (A : Set (CMatrix I)),
      IsProbabilityMeasure ν ∧ IsCompact A ∧ (∀ᵐ K ∂ν, K ∈ A) ∧
      (∀ K ∈ A, IsUnit K ∧ Interior p K ∧ ∃ L, Test p K L) ∧
      StronglyMeasurable T ∧ (∀ K, (T K).trace = 0) ∧ Integrable T ν ∧
      (∫ K, ‖T K‖ ∂ν) ≤ 4096 / p ∧
      ∀ f : CMatrix I → CMatrix I, ContDiff ℝ 1 f →
        MeanIdentity ν (J f) (fun K => (T K * f K).trace) := by
  obtain ⟨v⟩ := cutoff_exists I
  obtain ⟨A, hc, ha, hadm⟩ := admissible v hp hq
  obtain ⟨T, hT⟩ := score_field v hp hq
  exact ⟨μ v p,T,A,μ_probability v hp hq,hc,ha,hadm,hT⟩

end QuantumSwitch.Accuracy.Score.Wirtinger
