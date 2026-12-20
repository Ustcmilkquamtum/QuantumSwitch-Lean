import Paper.Threshold.Diamond
import Verification.Audit

/-! # The boundary of the strict error regime in S3 -/

open QIT QuantumSwitch QuantumSwitch.Paper

example (T : Register) [Nonempty T] :
    ∃ C : SwitchCircuit T 1 1, C.Simulates (1/2) ∧
      let A := Channel.idChannel T
      Channel.diamondTraceDistance (SwitchCircuit.output C A A) (qSwitch A A) = 1/2 :=
  ⟨Threshold.circuit T,Threshold.simulates T,Threshold.diamond_exact T⟩

run_cmd do
  for n in [``CompleteBound.iff_diamond,``Threshold.read_apply,``Threshold.write_entry,
    ``Threshold.output,``Threshold.phase_entry,``Threshold.dephase_mixture,
    ``Threshold.threshold,``Threshold.simulates,``Threshold.cost,
    ``Threshold.identity_switch,``Threshold.plus_gram,``Threshold.attained,
    ``Threshold.diamond_exact] do
    Verification.checkTheorem n
