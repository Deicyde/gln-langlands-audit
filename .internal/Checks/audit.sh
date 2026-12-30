#!/usr/bin/env bash
# Run from the repository root after lake build.
set -euo pipefail
here=.internal/Checks
lake env lean --run "$here/CheckAudit.lean" --details Conditional Counterexample
lake env lean --run "$here/TraceBoundary.lean" Conditional \
  GlnChallenge.Draft.Rational.correctedFromChallenge

# Replay every local target. Use module-system visibility for imports
# of files that opt in, then replay the files using ordinary imports.
modules=(Challenge Counterexample)
ordinary=(Conditional)
for file in .internal/Proof/*.lean; do
  name=${file##*/}
  name=Proof.${name%.lean}
  if grep -qx module "$file"; then
    modules+=("$name")
  else
    ordinary+=("$name")
  fi
done
lake env lean --run "$here/ReplaySelected.lean" --exported "${modules[@]}"
lake env lean --run "$here/ReplaySelected.lean" "${ordinary[@]}"
