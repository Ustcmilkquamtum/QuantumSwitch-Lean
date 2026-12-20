import Paper.Exact.Binary
import Verification.Audit

/-! # Checked contract of the complete two-channel obstruction -/

open QuantumSwitch
open QuantumSwitch.Paper.Exact

example (d M N : ℕ) (hd : 2 ≤ d) (c : SwitchCircuit (Register.dim d) M N) :
    ¬ (∀ A B : QIT.Channel (Fin d) (Fin d),
      (c.output A B).map = (qSwitch A B).map) :=
  no_exact_switch hd c

run_cmd do
  for n in [``Circuit.extraction, ``Circuit.run_retain_reference, ``Circuit.runFirst_kraus,
    ``selected_pair_average, ``physical_vector, ``no_one_use, ``no_one_each,
    ``Code.encoded_switch, ``Code.run_oneQuery, ``dimension_transfer, ``transfer_simulates,
    ``both_queries, ``exact_both_queries, ``no_qubit_exact, ``no_exact_switch] do
    Verification.checkTheorem n
