import Verification.FullAudit

/-!
# Identify each published result by its declaration in the kernel

The full audit checks the complete transitive closure separately.
Here the traversal follows local declarations only, to identify other
indexed results actually used and to document the size of each proof.
-/

open Lean Elab Command
namespace Verification

structure Target where
  decl : Name
  source : Name

def moduleOf (env : Environment) (n : Name) : CommandElabM Name := do
  let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
  let some mod := env.header.moduleNames[idx.toNat]? | throwError "No module at {idx.toNat}"
  return mod

def checkTargets (targets : Array Target) : CommandElabM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let mut index : Std.HashSet Name := {}
  for t in targets do
    if index.contains t.decl then throwError "Repeated witness {t.decl}"
    index := index.insert t.decl
    let mod ← moduleOf env t.decl
    unless mod == t.source && isProofModule mod do
      throwError "{t.decl} is in {mod}, expected {t.source}"
    checkTheorem t.decl
  for t in targets do
    let mut work := #[t.decl]
    let mut seen : Std.HashSet Name := {}
    let mut mods : Std.HashSet Name := {}
    let mut reached : Array String := #[]
    let mut count := 0
    while let some n := work.back? do
      work := work.pop
      if seen.contains n then continue
      seen := seen.insert n
      let mod ← moduleOf env n
      unless isProofModule mod do continue
      mods := mods.insert mod
      count := count + 1
      if index.contains n && n != t.decl then reached := reached.push n.toString
      let some info := kernel.find? n | throwError "Missing local dependency {n}"
      for dep in info.getUsedConstantsAsSet do
        unless seen.contains dep do work := work.push dep
    let axioms := ((← collectAxioms t.decl).map Name.toString).qsort (· < ·)
    let record := Json.mkObj [("name", toJson t.decl.toString), ("module", toJson t.source.toString),
      ("modules", toJson mods.size), ("declarations", toJson count), ("axioms", toJson axioms),
      ("uses", toJson (reached.qsort (· < ·)))]
    logInfo ("QS_TARGET " ++ record.compress)

end Verification
