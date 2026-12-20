import Accuracy.Score.Wirtinger.Normalization
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Turning an auxiliary score into a function of the observed matrix

This step works on any probability space. Conditional expectation keeps
the trace zero, preserves the duality with observable responses and
can only decrease the mean operator norm. Factorization through the
observation gives one measurable function valid for every response.
-/

open Matrix QIT Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {Ω Y : Type} [mΩ : MeasurableSpace Ω] [mY : MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : Ω → Y} {z : Ω → CMatrix I}

def trCLM (I : Type) [Fintype I] [DecidableEq I] : CMatrix I →L[ℝ] ℂ :=
  (traceTest 1).toContinuousLinearMap.restrictScalars ℝ

omit [Nonempty I] in
theorem trCLM_apply (A : CMatrix I) : trCLM I A = A.trace := by
  change (A*1).trace = _
  rw [Matrix.mul_one]

def tracePair (I : Type) [Fintype I] [DecidableEq I] :
    CMatrix I →L[ℝ] CMatrix I →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ (CMatrix I) (CMatrix I) ℂ (trCLM I)).comp
    (ContinuousLinearMap.mul ℝ (CMatrix I))

omit [Nonempty I] in
theorem tracePair_apply (A B : CMatrix I) : tracePair I A B = (A * B).trace := by
  rw [tracePair, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', trCLM_apply]

omit [IsProbabilityMeasure μ] in
theorem condition (K : Ω → Y) (hz : Integrable z μ) (ht : ∀ ω, (z ω).trace = 0) :
    ∃ S : Y → CMatrix I, StronglyMeasurable S ∧ (∀ y, (S y).trace = 0) ∧
      S ∘ K =ᵐ[μ] μ[z | mY.comap K] := by
  let m := mY.comap K
  have he : (trCLM I) ∘ z = 0 := by
    funext ω; exact (trCLM_apply _).trans (ht ω)
  have hh := ContinuousLinearMap.comp_condExp_comm (m := m) hz (trCLM I)
  rw [he, condExp_zero] at hh
  have hm : StronglyMeasurable[mY.comap K] (μ[z | mY.comap K]) :=
    stronglyMeasurable_condExp
  obtain ⟨T,hT,h⟩ := hm.exists_eq_measurable_comp
  refine ⟨fun y => center (T y), (centering I).toContinuousLinearMap.continuous.comp_stronglyMeasurable hT,
    fun y => center_traceless _, ?_⟩
  filter_upwards [hh] with ω hω
  change trCLM I (μ[z | mY.comap K] ω) = 0 at hω
  rw [h, Function.comp_apply, trCLM_apply] at hω
  rw [h, Function.comp_apply, Function.comp_apply, center, scalar, hω, zero_div, zero_smul,
    sub_zero]

omit [Nonempty I] [IsProbabilityMeasure μ] in
theorem condition_integrable {S : Y → CMatrix I} (hK : Measurable K)
    (hS : StronglyMeasurable S) (he : S ∘ K =ᵐ[μ] μ[z | mY.comap K]) :
    Integrable S (μ.map K) := by
  rw [integrable_map_measure hS.aestronglyMeasurable hK.aemeasurable]
  exact integrable_condExp.congr he.symm

omit [Nonempty I] in
theorem condition_norm {S : Y → CMatrix I} (hK : Measurable K)
    (hS : StronglyMeasurable S) (he : S ∘ K =ᵐ[μ] μ[z | mY.comap K]) :
    (∫ y, ‖S y‖ ∂μ.map K) ≤ ∫ ω, ‖z ω‖ ∂μ := by
  rw [integral_map hK.aemeasurable hS.norm.aestronglyMeasurable]
  have hn : (fun ω => ‖S (K ω)‖) =ᵐ[μ] (fun ω => ‖μ[z | mY.comap K] ω‖) :=
    he.mono fun _ hω => congrArg norm hω
  rw [integral_congr_ae hn]
  exact (integral_mono_ae integrable_condExp.norm integrable_condExp
    (norm_condExp_le (m := mY.comap K) (μ := μ) z)).trans_eq (integral_condExp hK.comap_le)

omit [Nonempty I] in
theorem condition_pair {S : Y → CMatrix I} (hK : Measurable K)
    (hS : StronglyMeasurable S) (he : S ∘ K =ᵐ[μ] μ[z | mY.comap K]) (hz : Integrable z μ)
    {f : Y → CMatrix I} (hf : StronglyMeasurable f)
    (h : Integrable (fun ω => (z ω * f (K ω)).trace) μ) :
    Integrable (fun y => (S y * f y).trace) (μ.map K) ∧
      (∫ y, (S y * f y).trace ∂μ.map K) = ∫ ω, (z ω * f (K ω)).trace ∂μ := by
  let g : Ω → ℂ := fun ω => (z ω * f (K ω)).trace
  have ht : StronglyMeasurable[mY.comap K] (f ∘ K) := hf.comp_measurable (comap_measurable K)
  have hp : μ[g | mY.comap K] =ᵐ[μ] fun ω => (μ[z | mY.comap K] ω * f (K ω)).trace := by
    simpa only [tracePair_apply, Function.comp_apply, g] using
      condExp_bilin_of_stronglyMeasurable_right (tracePair I) ht
        (by simpa only [tracePair_apply, Function.comp_apply] using h) hz
  have hg : (fun ω => (S (K ω) * f (K ω)).trace) =ᵐ[μ] μ[g | mY.comap K] := by
    filter_upwards [hp, he] with ω hω hs
    rw [hω, ← hs]; rfl
  have hm : StronglyMeasurable (fun y => (S y * f y).trace) := by
    simp only [← trCLM_apply]
    exact (trCLM I).continuous.comp_stronglyMeasurable (hS.mul hf)
  rw [integrable_map_measure hm.aestronglyMeasurable hK.aemeasurable,
    integral_map hK.aemeasurable hm.aestronglyMeasurable]
  exact ⟨integrable_condExp.congr hg.symm,
    (integral_congr_ae hg).trans (integral_condExp hK.comap_le)⟩

end QuantumSwitch.Accuracy.Score.Wirtinger
