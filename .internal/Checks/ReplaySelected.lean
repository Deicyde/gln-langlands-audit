/-
Adapted from Lean 4.34.1's LeanChecker.lean.
Copyright (c) 2023 Kim Morrison. Apache License 2.0.
Authors of LeanChecker: Kim Morrison, Sebastian Ullrich.

After building, run from the project root with
  lake env lean --run .internal/Checks/ReplaySelected.lean Proof.KernelLength Proof.KernelHecke
The requested modules are replayed together against their other imports.
The selection must contain every module on a dependency path between two targets.
The upstream Gln module and Mathlib remain in the imported base.
For targets that use the module system, pass --exported before their
names to import the base at the compiler's exported visibility level.
All target declarations are still read from the full module data.
-/
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let exported := args.head? == some "--exported"
  let targets := (if exported then args.drop 1 else args).map String.toName
  let mut todo := targets.toArray
  let mut seen : NameSet := {}
  let mut base : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut checked : Array Name := #[]
  for _ in [:100000] do
    let some m := todo.back? | break
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if !targets.contains m then
      base := base.push {module := m}
      continue
    unless [`Challenge, `Conditional, `Counterexample].contains m || (`Proof).isPrefixOf m do
      throw (IO.userError s!"Expected a local audit module: {m}")
    let file ← findOLean m
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let extra := level.adjustFileName file
      if ← extra.pathExists then files := files.push extra
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw (IO.userError s!"Missing module data for {m}")
    if exported && !data.isModule then
      throw (IO.userError s!"Expected a module-system target with --exported: {m}")
    for imp in data.imports do
      todo := todo.push imp.module
    for name in data.constNames, ci in data.constants do
      decls := decls.insert name ci
    checked := checked.push m
  unless todo.isEmpty && !checked.isEmpty do
    throw (IO.userError "Expected a finite graph rooted at a local audit module")
  IO.println s!"Replaying {checked.size} audit modules with Lean.Kernel.Environment.replay"
  IO.println checked
  let env ← importModules base {} (level := if exported then .exported else .private)
  for m in checked do
    if env.header.moduleNames.contains m then
      throw (IO.userError s!"Audit module {m} is already in the imported environment")
  -- The result types are explicit hypotheses. No audit proof should
  -- apply the upstream result constants or use a direct placeholder.
  for (name, ci) in decls do
    if let .axiomInfo _ := ci then
      throw (IO.userError s!"Unexpected local axiom {name}")
    for ref in ci.getUsedConstantsAsSet do
      if ref == `sorryAx || (`Results).isPrefixOf ref then
        throw (IO.userError s!"Direct reference to {ref} from {name}")
  let result ← env.toKernelEnv.replay decls
  let mut count := 0
  for (name, ci) in decls do
    if ci.isUnsafe || ci.isPartial then continue
    if (result.find? name).isNone then
      throw (IO.userError s!"Missing declaration after replay: {name}")
    count := count + 1
  IO.println s!"Kernel replay succeeded for {count} declarations."
