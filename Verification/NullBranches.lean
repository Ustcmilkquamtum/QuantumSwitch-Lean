import Accuracy.Blocks.Support
import Accuracy.Cut.Violation
import Verification.Audit

/-! # Support versus syntax in the A.S3.1 schedule condition -/

open QuantumSwitch QuantumSwitch.Accuracy QuantumSwitch.Accuracy.Blocks

example (o : Order) (T : Register) [Nonempty T] (ε : ℝ) :
    minimumCost (fun q => ∃ M N : ℕ, q = M + N ∧
      ∃ c : SwitchCircuit T M N, Supported o c ∧ c.Simulates ε) =
        cost o T ε :=
  cost_supported o

run_cmd do
  for n in [``Cut.Prune.order_query, ``Cut.Prune.order_branch, ``Cut.Prune.mass_of_order,
    ``Cut.Prune.fallback, ``Cut.Prune.repair, ``Cut.Prune.ext_states, ``Cut.Prune.prune,
    ``Cut.Prune.event_sum, ``Cut.Prune.event_cp, ``Cut.Prune.event_trace,
    ``Cut.Prune.zero_event_reference, ``Cut.Prune.switch, ``allowed_order, ``supported_iff, ``cost_supported, ``uniform_supported] do
    Verification.checkTheorem n
