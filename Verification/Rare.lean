import Accuracy.Lower.Rare.Result
import Verification.Audit

/-! # Unconditional audit of the rare-activation lower bound in Draft 2 -/

open QuantumSwitch QuantumSwitch.Accuracy.Lower.Rare

example : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (C : SwitchCircuit (.dim d) M N), C.Simulates ε →
      c * (d : ℝ)^2 * ε^(-1/4 : ℝ) ≤ ((M+N : ℕ) : ℝ) := rare_bound

run_cmd do
  for n in [``Past.reverse, ``Experiment.pointwise, ``integrated, ``medium_budget,
    ``quartic_bound, ``rare_bound, ``rare_cost] do
    Verification.checkTheorem n
