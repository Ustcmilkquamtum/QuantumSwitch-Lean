import Lean4Lean.Replay

/-!
Replay mathematical modules in dependency order. The starting kernel
environment contains only external imports. Each compiled declaration
enters it via the Lean4Lean checker. Never load an umbrella module to
prepare this environment. Keep the mapped declarations alive until exit.

The driver uses the public replay API from Lean4Lean.Replay, whose
import and module-reader code is distributed under Apache 2.0.
-/
open Lean

def names (file : String) : IO (Array Name) := do
  let lines ← IO.FS.lines file
  return (lines.filter (· != "")).map (·.trimAscii.toString.toName)

def initial (deps : Array Name) : IO Kernel.Environment := do
  let imports : Array Import := deps.map fun n => { module := n }
  let (_, s) ← (importModulesCore imports).run
  match Kernel.Environment.finalizeImport s imports `ReplayAudit 0 with
  | .ok env => return env
  | .error e => throw <| .userError <| ← (e.toMessageData {}).toString

def readObject (name : Name) : IO ModuleData := do
  let file ← findOLean name
  let mut paths := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let extra := level.adjustFileName file
    if ← extra.pathExists then paths := paths.push extra
  let parts ← readModuleDataParts paths
  let some (mod, _) := parts.back? | throw <| IO.userError s!"empty module {name}"
  return mod

def identicalProof : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a.levelParams == b.levelParams &&
      a.type == b.type && a.value == b.value && a.all == b.all
  | _, _ => false

def main (args : List String) : IO Unit := do
  let [deps, modules] := args | throw <| IO.userError "expected dependencies and module list"
  initSearchPath (← findSysroot)
  let order ← names modules
  let mut env ← initial (← names deps)
  let base : NameSet := env.header.modules.foldl (fun s i => s.insert i.module) {}
  for name in order do
    if base.contains name then throw <| IO.userError s!"project module in base {name}"
  let mut done : NameSet := {}
  let mut repeats := 0
  let mut n := 0
  let mut aux := 0
  let mut additions := 0
  for name in order do
    if done.contains name then throw <| IO.userError s!"repeated {name}"
    let data ← readObject name
    for dep in data.imports do
      unless base.contains dep.module || done.contains dep.module do
        throw <| IO.userError s!"unsatisfied dependency {name} -> {dep.module}"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut count := 0
    for id in data.constNames, decl in data.constants do
      if id != decl.name || cs.contains id then throw <| IO.userError s!"invalid name {id}"
      if let some prev := env.constants.find? id then
        unless identicalProof prev decl do
          throw <| IO.userError s!"different repeated declaration {id} in {name}"
        repeats := repeats + 1
        continue
      if decl.isUnsafe || decl.isPartial then aux := aux + 1
      else count := count + 1
      cs := cs.insert id decl
    let t ← IO.monoMsNow
    let (k, out) ← Lean4Lean.Replay.replay { newConstants := cs } env
    for decl in data.constants do
      unless decl.isUnsafe || decl.isPartial || (out.constants.find? decl.name).isSome do
        throw <| IO.userError s!"unchecked declaration {decl.name}"
    env := out
    n := n + count
    additions := additions + k
    done := done.insert name
    IO.println s!"OK {name} {count} {k} {(← IO.monoMsNow) - t}"
    (← IO.getStdout).flush
  IO.println s!"DONE {order.size} modules {n} safe constants {additions} declarations {aux} unsafe or partial companions {repeats} identical repeats"
