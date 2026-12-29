/-
Adapted from Lean 4.34.1's LeanChecker.lean.
Copyright (c) 2023 Kim Morrison. Apache License 2.0.
Authors of LeanChecker: Kim Morrison, Sebastian Ullrich.

After building, run from the project root with
  lake env lean --run scripts/CheckAudit.lean Obligations
Scan the compiled local modules for axioms, direct uses of sorryAx,
and direct uses of gln Results proofs. This is a check of references.
It does not validate the dependencies of the vendored libraries.
Use Lean's leanchecker for kernel replay.
-/
import Lean.CoreM
import Lean.Util.FoldConsts

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := (args.map String.toName).toArray
  let mut seen : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut checked : Array Name := #[]
  for _ in [:100000] do
    let some m := todo.back? | break
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if m == `Challenge || !(← System.FilePath.pathExists ⟨m.toString ++ ".lean"⟩) then
      continue
    let file ← findOLean m
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let extra := level.adjustFileName file
      if ← extra.pathExists then files := files.push extra
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw (IO.userError s!"Missing module data for {m}")
    for imp in data.imports do
      todo := todo.push imp.module
    for name in data.constNames, ci in data.constants do
      decls := decls.insert name ci
    checked := checked.push m
  unless todo.isEmpty && !checked.isEmpty do
    throw (IO.userError "Expected a finite graph rooted at a local audit module")
  for root in args do
    unless checked.contains root.toName do
      throw (IO.userError s!"Missing audit module {root}")
  IO.println s!"Checking {checked.size} audit modules"
  IO.println checked
  -- The result types are explicit hypotheses. No audit proof should
  -- apply the upstream result constants or use a direct placeholder.
  for (name, ci) in decls do
    if let .axiomInfo _ := ci then
      throw (IO.userError s!"Unexpected local axiom {name}")
    for ref in ci.getUsedConstantsAsSet do
      if ref == `sorryAx || (`Results).isPrefixOf ref then
        throw (IO.userError s!"Direct reference to {ref} from {name}")
  IO.println s!"Checked {decls.size} declarations. No local axioms or direct references to sorryAx or Results.*."
