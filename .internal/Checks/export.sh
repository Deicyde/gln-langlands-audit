#!/usr/bin/env bash
# Run from the repository root after lake build. Use lean4export v4.34.0.
set -euo pipefail
exporter=${LEAN4EXPORT:-lean4export}
out=${1:?usage: export.sh OUTPUT.ndjson}
test ! -e "$out" || { echo "Output already exists" >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Export the exact application against the specification. The comparator
# will check the real upstream proofs and justify the specification holes.
# Keep the source-build axiom check out of this temporary challenge.
{
  echo 'import Conditional'
  sed -n '/^namespace GlnChallenge.Draft$/,/^end GlnChallenge.Draft$/p' Unconditional.lean
} > "$work/Applied.lean"
grep -q '^theorem corrected : Corrected :=' "$work/Applied.lean"
lake env lean -R "$work" -o "$work/Applied.olean" "$work/Applied.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec "$2" Applied -- GlnChallenge.Draft.corrected' \
  _ "$work" "$exporter" > "$work/proof.ndjson" 2> "$work/stderr" || {
    cat "$work/stderr" >&2
    exit 1
  }
test ! -s "$work/stderr" || { cat "$work/stderr" >&2; exit 1; }
tail -n 1 "$work/proof.ndjson" | grep -q '"thm"'
mv "$work/proof.ndjson" "$out"
