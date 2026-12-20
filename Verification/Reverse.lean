import Paper.Lower.Reverse
import Verification.Audit

open QuantumSwitch.Paper.Lower.Reverse

run_cmd do
  for n in [``exists_filling, ``prepared_mem, ``prepared_weight, ``selected_QR,
    ``reverse_weight, ``QuantumSwitch.Paper.Lower.Reverse.reverse, ``reverse_control,
    ``reverse_prepared] do
    Verification.checkTheorem n
