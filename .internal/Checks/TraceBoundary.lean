/-
Adapted from Lean 4.34.1's LeanChecker.lean.
Copyright (c) 2023 Kim Morrison. Apache License 2.0.
Authors of LeanChecker: Kim Morrison, Sebastian Ullrich.

After building, run from the project root with
  lake env lean --run .internal/Checks/TraceBoundary.lean Conditional GlnChallenge.Draft.Rational.correctedFromChallenge

Compare the upstream placeholders reachable from the elaborated statement
with those reachable from the entire declaration, following definitions
and proof terms. This is a syntactic dependency check. The traversed graph
consists of the local audit modules and Gln. It stops at imports
outside this graph, including Mathlib.
-/
import Lean.CoreM
import Lean.Util.FoldConsts

open Lean

private abbrev Graph := Std.HashMap Name ConstantInfo

private def placeholders (graph : Graph) (initial : Array Name) : IO NameSet := do
  let mut todo := initial
  let mut seen : NameSet := {}
  let mut bad : NameSet := {}
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := graph[n]? | continue
    for ref in ci.getUsedConstantsAsSet do
      if ref == `sorryAx then bad := bad.insert n
      if !seen.contains ref && graph.contains ref then todo := todo.push ref
  return bad

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root :: targets := args | throw (IO.userError "Missing module")
  if targets.isEmpty then throw (IO.userError "Missing declaration names")
  let mut todo := #[root.toName]
  let mut seen : NameSet := {}
  let mut decls : Graph := {}
  while let some m := todo.back? do
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    unless [`Gln, `Challenge, `Conditional, `Counterexample].contains m || (`Proof).isPrefixOf m do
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
  unless decls.contains `Results.words do throw (IO.userError "Missing original gln module")
  let mut allTypes : NameSet := {}
  for t in targets do
    let some ci := decls[t.toName]? | throw (IO.userError s!"Unknown declaration {t}")
    let byType ← placeholders decls ci.type.getUsedConstants
    let full ← placeholders decls #[ci.name]
    let extra := full.toList.filter fun n => !byType.contains n
    IO.println s!"{t}"
    IO.println s!"  Direct sorryAx users reachable from the statement ({byType.toList.length})"
    for n in byType do allTypes := allTypes.insert n
    IO.println s!"  Additional direct sorryAx users in proof dependencies ({extra.length})"
    unless extra.isEmpty do
      throw (IO.userError s!"Unexpected placeholder dependencies: {extra}")
  IO.println s!"\nCombined statement dependencies that refer directly to sorryAx ({allTypes.toList.length})"
  for n in allTypes.toList.mergeSort Name.quickLt do IO.println s!"  {n}"
