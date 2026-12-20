import QuantumSwitch.Haar.Gram
import Verification.Audit

/-! # S3.5 for both orders of two independent frames -/

open MeasureTheory QuantumSwitch QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator

example : ∃ C : ℝ, 0 < C ∧ ∀ {K R : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype R] [DecidableEq R] [Nonempty R] (ι : K ↪ K × R), Fintype.card R ≤ Fintype.card K →
    let b := C * ((Fintype.card R:ℝ)/Fintype.card K + 1/Fintype.card R)
    (∫ U : Pairs (K × R), ‖gram0 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) ∈ Set.Icc 0 b ∧
    (∫ U : Pairs (K × R), ‖gram1 (cols ι U.1) (cols ι U.2)‖ - 1 ∂law (K × R)) ∈ Set.Icc 0 b :=
  ⟨gramConstant,gramConstant_pos,fun ι hk => gram_bound ι hk⟩

run_cmd do
  for n in [``Gaussian.cycles_le,``Gaussian.three_cycles,``Gaussian.intermediate_colors,
    ``Gaussian.colors,``Gaussian.word_trace,``Gaussian.hermitian_power,
    ``Gaussian.gram_trace_ge,``Gaussian.net_moment,``Gaussian.op_moment,
    ``Gaussian.square_trace,``Gaussian.wishart_mean,``Gaussian.loop_bound,
    ``Gaussian.gram_mean,``Gaussian.centered_entry,``Gaussian.step_mean,
    ``Gaussian.centered_expansion,``Gaussian.coupling_sum,``Gaussian.centered_moment,
    ``Gaussian.gain,``Gaussian.separated_sum,``Gaussian.trace_expectation,
    ``Gaussian.mean_power_le,``Gaussian.centered_control,``Gaussian.gaussian_bound,
    ``Haar.gramConstant_pos,``Haar.gram_scalar,``Haar.gram0_average,
    ``Haar.gram1_average,``Haar.gram_order,``Haar.gram_bound] do
    Verification.checkTheorem n
