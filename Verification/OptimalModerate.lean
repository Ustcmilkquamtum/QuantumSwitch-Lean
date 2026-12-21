import Accuracy.Optimal.Moderate.Result
import Verification.Audit

/-! # The moderate-budget estimate for the original circuits in Draft 3 -/

open QuantumSwitch QuantumSwitch.Accuracy.Optimal.Moderate

example : ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∃ k₀ : ℕ,
    ∀ {d k M N q : ℕ} {ε : ℝ}, k₀ ≤ k → 8*k ≤ d → 2 ≤ d →
      0 < ε → ε ≤ 1/4 → M + N ≤ q →
      1 ≤ (q : ℝ) / (k : ℝ)^2 → (q : ℝ) / (k : ℝ)^2 ≤ δ * k →
      ∀ C : SwitchCircuit (.dim d) M N, C.Simulates ε →
        a ≤ ((q : ℝ) / (k : ℝ)^2)^3 * ε := estimate

run_cmd do
  for n in [``schedule,``correct_of_alternating,``alternating_tests,
    ``Correct.error_bound,``Correct.copies,``Correct.visible,
    ``filter_complete,``filter_branch_complete,``record_complete,
    ``exposed_bound,``restricted_bell,``pair_estimate,
    ``Thresholds.history_rank,``Thresholds.actual_tests,``Thresholds.directional,
    ``Ensemble.compare_array,``Thresholds.physical_pass,``Thresholds.pass_estimate,
    ``Trial.timing,``Thresholds.timing_actual,``Limits.reverse_estimate,
    ``Limits.screened_endpoint,``Limits.close_depth,``Limits.open_depth,
    ``Limits.half_mean,``Prior.exists_law,``Prior.Law.ideal,
    ``Prior.Law.ibp,``Prior.Law.ibp_bar,``Prior.gaussian_prior,
    ``Prior.paired_ibp,``Prior.Experiment.initial_ibp,``Prior.Experiment.step_ibp,
    ``Prior.Experiment.step_gap,``Prior.Experiment.tested_visible,``Prior.Experiment.tested_initial,
    ``Prior.Experiment.tested_step,``Prior.Experiment.tested_first,
    ``circuit_observations,``Upper.Band.choose,``Upper.Design.rate_bound,
    ``Upper.Design.half,``moderate_parameters,``Upper.Band.deep_error,
    ``Upper.Band.iterate,``Upper.Band.first_upper,``Upper.Band.first_lower,
    ``Upper.Band.contradiction,``estimate] do
    Verification.checkTheorem n
