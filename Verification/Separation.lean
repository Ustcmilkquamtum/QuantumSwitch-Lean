import Accuracy.Separation.Crossover
import Verification.Audit

/-! # Draft 2, Corollary S6.1 and its final figure -/

open QuantumSwitch QuantumSwitch.Accuracy.Separation Asymptotics
open scoped Topology

example : ∃ c : ℝ, 0 < c ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    Q (target d) ε ≠ ⊤ ∧
    c * max (rareScale d.val ε) (frameScale d.val ε) ≤ sw d ε ∧
    sw d ε ≤ Accuracy.TwoSided.uniformConstant * (d.val : ℝ)^2 / ε^(1/3 : ℝ) :=
  switch_bounds

example (d : Dimension) :
    sw d =Θ[𝓝[>] (0 : ℝ)] fun ε => ε ^ (-1/3 : ℝ) := fixed_dimension d

example : (fun ε => ⨆ d : Dimension, sw d ε / dil d ε) =O[𝓝[>] (0 : ℝ)]
    fun ε => ε ^ (1/6 : ℝ) := uniform_ratio

run_cmd do
  for n in [``dilation_bounds,``lower_bounds,``switch_bounds,
    ``fixed_dimension,``dimension_ratios,``ratio_bound,
    ``uniform_ratio,``scale_ratios,``crossover,
    ``scale_gap,``graph_powers] do
    Verification.checkTheorem n
