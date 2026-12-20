import QuantumSwitch.Stinespring.Ordinary.Reference
import Verification.Audit

/-!
# S3.A of the Supplement

Check both the physical ordinary circuit and its reduced reference blocks.
The two occurrences of the first oracle have distinct Kraus indices.
-/

open QuantumSwitch

run_cmd do
  for n in [``OrdinaryABA.joint_map, ``OrdinaryABA.kraus_apply,
    ``OrdinaryABA.overlap_eq, ``OrdinaryABA.off_diagonal, ``OrdinaryABA.with_reference,
    ``OrdinaryABA.unitary_factor, ``OrdinaryABA.unitary_exact] do
    Verification.checkTheorem n
