import Paper.Exact.Many
import Verification.Audit

open QuantumSwitch

run_cmd do
  for n in [``KrausTensor.congr, ``Orders.Enumeration.trace_preserving,
    ``Orders.Enumeration.map_manySwitch, ``Paper.Orders.recover_pair,
    ``Paper.Orders.toPair, ``Paper.Orders.no_exact_r] do
    Verification.checkTheorem n
