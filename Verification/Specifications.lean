import Specifications.ProvedLetter
import Specifications.ProvedNote
import Verification.Audit

/-! # Closed witnesses for the public statements of both manuscripts -/

open QuantumSwitch.Specifications

run_cmd do
  for n in [``exactSwitch,``exactDilation,``approximateSwitch,``approximateDilation,
    ``oneQuery,``twoBlocks,``allocation,``twoSided,
    ``mixed,``frame,``rare,``separation,
    ``uniformLower,``optimalCost,``pointwiseRatio,``optimalSeparation] do
    Verification.checkTheorem n
