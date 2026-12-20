import Accuracy.Lower.QubitBound
import Verification.Audit

open QuantumSwitch
open QuantumSwitch.Accuracy.Lower

example : ∃ c : ℝ, 0 < c ∧ ∀ (d M N : ℕ), 2 ≤ d →
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 → ∀ C : SwitchCircuit (.dim d) M N,
      C.Simulates ε → c ≤ (M : ℝ) * N * (M + (N : ℝ)) * ε := by
  refine ⟨qubitConstant, qubitConstant_pos, ?_⟩
  intro d M N hd ε hε he C h
  exact mixed_response_lower hd h hε.le he

run_cmd do
  for n in [``complete_entry, ``CompleteBound.eq_of_zero, ``Diameter.bernstein,
    ``mixed_response, ``Plan.twice_sum, ``Plan.trace_twice, ``Plan.twice_bound,
    ``Plan.mixed, ``Plan.at_zero, ``Plan.one_order, ``qubit_lower, ``mixed_response_lower,
    ``qubitConstant_pos] do
    Verification.checkTheorem n
