import Accuracy.Score.Polar.Physical
import Verification.TargetAudit

/-!
# Compare the two physical statements of A.S2.1

The comparison uses the actual theorem types in the kernel. Check that the
density proof reaches its physical integration and pointwise estimates,
and that it never invokes the earlier versions of the lower bound.
-/

open Lean Elab Command
open QuantumSwitch.Accuracy QuantumSwitch.Accuracy.Score

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let oldName := ``Erasure.score
  let newName := ``Erasure.score_by_density
  let some old := kernel.find? oldName | throwError "Original score theorem missing"
  let some fresh := kernel.find? newName | throwError "Density theorem missing"
  unless old.levelParams == fresh.levelParams && old.type == fresh.type do
    throwError "Different physical hypotheses or conclusion for A.S2.1"
  Verification.checkTheorem oldName
  Verification.checkTheorem newName
  Verification.checkTheorem ``Cut.lower_density
  let mut work := #[newName]
  let mut seen : Std.HashSet Name := {}
  while let some n := work.back? do
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let mod ← Verification.moduleOf env n
    unless Verification.isProofModule mod do continue
    let some info := kernel.find? n | throwError "Missing dependency {n}"
    for k in info.getUsedConstantsAsSet do
      unless seen.contains k do work := work.push k
  for n in [``Cut.lower_density, ``Polar.lower, ``Polar.impossible, ``Polar.obstruction,
      ``Polar.score_parts, ``Polar.flat_parts, ``Polar.scorelow] do
    unless seen.contains n do throwError "Density proof does not reach {n}"
  for n in [oldName, ``Cut.lower, ``Score.lower] do
    if seen.contains n then throwError "Unexpected use of the original lower bound {n}"
  logInfo "A.S2.1 has matching physical statements and a separate density derivation"
