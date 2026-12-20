import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Dependency check for the advertised results

This command runs after the project modules are imported. It checks that
each named result exists, is a theorem, and has no transitive axiom beyond
Lean's three standard logical dependencies. Missing names also fail the build.
-/

open Lean Elab Command

namespace Verification

def checkTheorem (name : Name) : CommandElabM Unit := do
  let some ci := (← getEnv).find? name | throwError "Missing theorem {name}"
  unless ci.isTheorem do throwError "{name} is not a theorem"
  let axioms ← collectAxioms name
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} depends on {ax}"
  logInfo m!"{name} uses {axioms}"

end Verification
