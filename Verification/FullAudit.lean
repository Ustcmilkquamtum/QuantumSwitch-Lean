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

/-- An equation theorem may be emitted by more than one importing module.
Compare the original module data, before looking up the merged declaration.
Use the same strict test as the separate Lean4Lean replay. -/
private def sameTheorem : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a.levelParams == b.levelParams &&
      a.type == b.type && a.value == b.value && a.all == b.all
  | _, _ => false

/-- Scan every imported project module, including auxiliary and private declarations. -/
def fullAudit : CommandElabM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let mut work : Array Name := #[]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut companions : Nat := 0
  let mut first : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut repeats : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless isProofModule mod do continue
    modules := modules + 1
    unless data.constNames.size == data.constants.size do throwError "Invalid declaration list in {mod}"
    for name in data.constNames, raw in data.constants do
      unless name == raw.name do throwError "Name mismatch for {name} in {mod}"
      if let some (origin, prev) := first[name]? then
        unless sameTheorem prev raw do
          throwError "Inconsistent repeated declaration {name} in {origin} and {mod}"
        repeats := repeats + 1
      else
        first := first.insert name (mod, raw)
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
  -- Some equation and congruence theorems can already be in the external
  -- environment used for replay. Compare all their copies, then count
  -- each overlapping name only once, even if several libraries emit it.
  let mut shared : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if isProofModule mod || (`Verification).isPrefixOf mod then continue
    for name in data.constNames, raw in data.constants do
      if let some (origin, prev) := first[name]? then
        unless name == raw.name && sameTheorem prev raw do
          throwError "Inconsistent library declaration {name} in {origin} and {mod}"
        logInfo m!"Library match {name} in {origin} and {mod}"
        shared := shared.insert name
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
  logInfo m!"Matched {repeats} identical repeated theorem declarations across project files"
  logInfo m!"Matched {shared.size} project theorem names already present in the external libraries"
  logInfo m!"Also checked the axiom lists of {companions} compiler companions"
  logInfo m!"Transitive closure of {seen.size} kernel declarations uses {axioms.toArray}"

end Verification
