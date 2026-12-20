import Accuracy.Score.Wirtinger.Observed
import Accuracy.Score.Wirtinger.Translation
import Verification.Audit

/-!
# Accuracy note, Draft 2, Section S2.1, original integration-by-parts quantifiers

Both the testing law and the operator field precede the response.
The estimate is uniform in the dimension and applies to arbitrary
continuously differentiable matrix responses.
-/

open Matrix QIT MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open QuantumSwitch.Accuracy.Score QuantumSwitch.Accuracy.Score.Wirtinger
open scoped Matrix.Norms.L2Operator

example (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/4) :
    ∃ (ν : Measure (CMatrix I)) (T : CMatrix I → CMatrix I) (A : Set (CMatrix I)),
      IsProbabilityMeasure ν ∧ IsCompact A ∧ (∀ᵐ K ∂ν, K ∈ A) ∧
      (∀ K ∈ A, IsUnit K ∧ Interior p K ∧ ∃ L, Test p K L) ∧
      StronglyMeasurable T ∧ (∀ K, (T K).trace = 0) ∧ Integrable T ν ∧
      (∫ K, ‖T K‖ ∂ν) ≤ 4096 / p ∧
      ∀ f : CMatrix I → CMatrix I, ContDiff ℝ 1 f →
        Gaussian.MeanIdentity ν (J f) (fun K => (T K * f K).trace) :=
  score_parts I hp hq

run_cmd do
  for n in [``generator_site,``generator_transfer,``generator_score,``generator_bounds,
    ``translate_monomial,``translate_lift,``translate_ket,``haar_generator,
    ``smooth_section,``same_orbit,``Wirtinger.average_congr,``local_average,``local_average_D,
    ``wide_seed,``localized_smooth,``localized_divergence,``smooth_parts,``normalized_parts,
    ``law_support,``S_law,``S_law_norm,``sample_continuous,``draw_measurable,
    ``condition,``condition_pair,``condition_norm,``J_continuous,``J_integrable,
    ``dual_integrable,``admissible,``J_expectation,``score_field,``sample_interior,
    ``ideal_probability,``score_parts,``J_sum,``observed_smooth,``observed_eq,
    ``functional_observed,``observed_target,``observed_low] do
    Verification.checkTheorem n
