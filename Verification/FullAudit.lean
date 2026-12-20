import Verification.Audit
import Lean.Util.FoldConsts

/-!
# Project-wide checks on the imported kernel declarations

Each project constant gets the standard axiom check. The second pass
reads types, bodies and inductive constructors directly from the kernel
environment, independently of the cached axiom lists. It treats missing
declarations as errors. The verification commands themselves are not
mathematical inputs to any result.
-/

open Lean Elab Command
namespace Verification

def isProofModule (mod : Name) : Bool :=
  [`QuantumSwitch, `Paper, `Accuracy, `Specifications, `LeanHaar].any (·.isPrefixOf mod)

def allowedAxiom (n : Name) : Bool :=
  [``propext, ``Classical.choice, ``Quot.sound].contains n

/-- Scan every imported project module, including auxiliary and private declarations. -/
def fullAudit : CommandElabM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let mut work : Array Name := #[]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut companions : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless isProofModule mod do continue
    modules := modules + 1
    for name in data.constNames do
      let some info := kernel.find? name | throwError "{mod} is missing {name}"
      if info.isTheorem then theorems := theorems + 1
      if info.isAxiom then throwError "Local axiom {name} in {mod}"
      for ax in (← collectAxioms name) do
        unless allowedAxiom ax do throwError "{name} in {mod} uses {ax}"
      -- Lean generates executable companions for structurally recursive definitions.
      -- They receive the same axiom test above. Kernel proofs must never reach one.
      if info.isUnsafe || info.isPartial then
        companions := companions + 1
      else
        work := work.push name
  let total := work.size
  if theorems == 0 then throwError "No project theorems imported"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while let some n := work.back? do
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := kernel.find? n | throwError "Missing dependency {n}"
    if info.isUnsafe || info.isPartial then throwError "Executable dependency {n} in proof closure"
    if info.isAxiom then
      unless allowedAxiom n do throwError "Unapproved dependency {n}"
      axioms := axioms.insert n
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do work := work.push dep
  logInfo m!"Verified {modules} modules, {total} logical declarations, {theorems} theorem declarations"
  logInfo m!"Also checked the axiom lists of {companions} compiler companions"
  logInfo m!"Transitive closure of {seen.size} kernel declarations uses {axioms.toArray}"

end Verification
