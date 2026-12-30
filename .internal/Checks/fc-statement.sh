#!/usr/bin/env bash
# Run from the audit repository root. The argument is the contributor's FC checkout.
set -euo pipefail
fc=${1:?usage: fc-statement.sh FC_CHECKOUT [corrected|original]}
case ${2:-corrected} in
  corrected) target=Corrected ;;
  original) target=Original ;;
  *) echo "Choose corrected or original" >&2; exit 2 ;;
esac
module=FormalConjectures.Langlands.SymmetricPowerFunctoriality
source=FormalConjectures/Langlands/SymmetricPowerFunctoriality.lean
test -f "$fc/$source"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Use the FC checkout's definitions and toolchain. Extract just the final
# proposition from our file. Never evaluate or apply the FC theorem.
{
  echo "import $module"
  echo '/-! Compare the FC declaration type with the audit statement. -/'
  echo 'noncomputable section'
  sed -n '/^namespace GlnChallenge.Draft$/,/^end GlnChallenge.Draft$/p' Challenge.lean
  if [[ $target == Original ]]; then
    echo 'namespace GlnChallenge.Draft'
    sed -n '/^def Original : Prop :=/p' Counterexample.lean
    echo 'end GlnChallenge.Draft'
  fi
  echo 'end'
  echo "theorem agreement : GlnChallenge.Draft.$target ="
  echo '    (type_of% SymmetricPowerFunctoriality.symmetric_power_functoriality) := rfl'
  echo '#print axioms agreement'
  cat <<'LEAN'
run_cmd do
  for a in ← Lean.collectAxioms ``agreement do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom in the statement comparison: {a}"
LEAN
} > "$work/CheckTransfer.lean"
cd "$fc"
lake --wfail build "$module"
lake env lean -DwarningAsError=true "$work/CheckTransfer.lean"
