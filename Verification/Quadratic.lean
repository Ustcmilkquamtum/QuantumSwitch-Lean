import Paper.Lower.Quadratic
import Verification.Audit

/-! # S3.4. Worst-case total cost at every fixed positive error below one half -/

open QuantumSwitch QuantumSwitch.Paper.Lower

example (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (⌈c * (d:ℝ)^2⌉₊ : ℕ∞) ≤ Q (.dim d) ε := by
  obtain ⟨c,hc,d₀,h⟩ := quadratic_cost h₀ h₁
  refine ⟨c,hc,d₀,fun d hd => ?_⟩
  have he : Fintype.card (Register.dim d) = d := Fintype.card_fin _
  simpa only [he] using h (.dim d) (he.symm ▸ hd)

run_cmd do
  for n in [``Estimate.Plan.exists_plan,``Estimate.Plan.signal_lower,``Estimate.Plan.pointwise,
    ``Estimate.Plan.avg_reversal,``Estimate.Plan.avg_signal,``Estimate.Plan.trial,
    ``Estimate.Plan.mean_defect,``Estimate.Plan.mean_residual,``Estimate.mean_order,
    ``Estimate.mean_cross,``Estimate.mean_inequality,``Estimate.collect,
    ``Estimate.scalar,``Estimate.fraction_large,``Estimate.fraction_ratio,
    ``Estimate.compose_ratio,``Estimate.Subquadratic.scaled,``Estimate.Subquadratic.admissible,
    ``Estimate.Subquadratic.degree_zero,``Estimate.tail_scaled,``Estimate.Subquadratic.tail_zero,
    ``Estimate.Subquadratic.defect_limit,``Estimate.Subquadratic.reverse_zero,``Estimate.Subquadratic.limit,
    ``Estimate.half_le,``Estimate.Subquadratic.obstruction,``Estimate.uniform,
    ``circuit_tests,``quadratic,``quadratic_cost] do
    Verification.checkTheorem n
