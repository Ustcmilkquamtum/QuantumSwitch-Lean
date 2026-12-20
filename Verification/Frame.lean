import Accuracy.Lower.Frame.Result
import Verification.Audit

/-! # Unconditional audit of the output-frame lower bound in Draft 2 -/

open QuantumSwitch QuantumSwitch.Accuracy.Lower.Frame

example : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (C : SwitchCircuit (.dim d) M N), C.Simulates ε →
      c * max ((d : ℝ)^2) ((d : ℝ)^(4/3 : ℝ) * ε^(-1/3 : ℝ)) ≤
        ((M+N : ℕ) : ℝ) := frame_bound

run_cmd do
  for n in [``fixed_quarter,``cubic_bound,``frame_bound,
    ``frame_cost] do
    Verification.checkTheorem n
