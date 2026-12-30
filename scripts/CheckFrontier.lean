/-
Adapted from Lean 4.34.1's LeanChecker.lean.
Copyright (c) 2023 Kim Morrison. Apache License 2.0.
Authors of LeanChecker: Kim Morrison, Sebastian Ullrich.

Run after building with
  lake env lean --run scripts/CheckFrontier.lean FullComparison GlnChallenge.Draft.Rational.correctedFromChallenge

Follow the dependencies of the requested declarations only inside the
audit. At the first edge to Challenge, inspect that upstream declaration
for a direct reference to sorryAx. See FieldInstances.lean for proofs of
the two instance types allowed here. TraceBoundary.lean checks transitive
dependencies separately. Both scripts stop at external libraries.
-/
import Lean.CoreM
import Lean.Util.FoldConsts

open Lean

private abbrev Graph := Std.HashMap Name ConstantInfo

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root :: targets := args | throw (IO.userError "Missing module")
  if targets.isEmpty then throw (IO.userError "Missing declaration names")
  let mut todo := #[root.toName]
  let mut seen : NameSet := {}
  let mut upstream : NameSet := {}
  let mut decls : Graph := {}
  while let some m := todo.back? do
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    unless ← System.FilePath.pathExists ⟨m.toString ++ ".lean"⟩ do continue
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
      if m == `Challenge then upstream := upstream.insert name
      decls := decls.insert name ci
  unless decls.contains `Results.words do throw (IO.userError "Missing Challenge")
  for name in targets do
    unless decls.contains name.toName && !upstream.contains name.toName do
      throw (IO.userError s!"Unknown audit target {name}")
  let mut reach : NameSet := {}
  let mut direct : NameSet := {}
  let mut work := (targets.map String.toName).toArray
  while let some nm := work.back? do
    work := work.pop
    if reach.contains nm then continue
    reach := reach.insert nm
    let some ci := decls[nm]? | continue
    for ref in ci.getUsedConstantsAsSet do
      if upstream.contains ref then
        direct := direct.insert ref
      else if decls.contains ref then work := work.push ref
  IO.println s!"Reached {reach.toList.length} local declarations and {direct.toList.length} direct upstream dependencies."
  let expected : NameSet := ({} : NameSet).insert `LocalCorrespondence.instNumberFieldF
  let expected := expected.insert `WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
  for nm in direct.toList.mergeSort Name.quickLt do
    let some ci := decls[nm]? | throw (IO.userError s!"Missing {nm}")
    if ci.getUsedConstantsAsSet.contains `sorryAx then
      IO.println s!"  Upstream declaration containing a direct placeholder: {nm}"
      unless expected.contains nm do throw (IO.userError s!"Unexpected placeholder dependency {nm}")
  IO.println "All direct placeholder dependencies are covered by scripts/FieldInstances.lean."
