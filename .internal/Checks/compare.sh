#!/usr/bin/env bash
# Use the con-leche bundled with Lean 4.37.0-rc2.
set -euo pipefail
challenge=${1:?usage: compare.sh APPLIED.ndjson RESULTS.ndjson}
solution=${2:?expected the decompressed Results.All export}
checker=${CON_LECHE:-con-leche}
expected=c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7
printf '%s  %s\n' "$expected" "$solution" | sha256sum -c -
log=$(mktemp)
trap 'rm -f "$log"' EXIT
"$checker" --verified --jobs="${JOBS:-24}" --compare "$challenge" "$solution" 2>&1 | tee "$log"
grep -q '2314919 declarations accepted' "$log"
for n in words functoriality_all_representations cusp_forms_equiv_irreducible_representations; do
  grep -Fq "Results.$n justified by the solution" "$log"
done
if grep -F 'GlnChallenge.' "$log" | grep -q 'justified by the solution'; then
  echo "Unexpected hole in the comparison proof" >&2
  exit 1
fi
