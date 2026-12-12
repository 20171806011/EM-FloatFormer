#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set absolute paths to built mathlib and dependencies}"
annuli=${1:-../causal-rotation-round4-realization/Annuli.lean}
printf 'ba64c75594ccee7863e8a365141bc016eec9577e73c021e92f8f059ea79c1653  %s\n' "$annuli" | sha256sum -c -
scratch=$(mktemp -d)
cleanup() {
  rm -f "$scratch"/{Annuli.lean,Annuli.olean,Aperture.olean,Ledger.olean,Physical.olean,LEAN.txt,EXACT.json,CHECKER.txt}
  rmdir "$scratch"
}
trap cleanup EXIT
sha256sum -c SHA256SUMS
python3 check.py > "$scratch/EXACT.json"
cmp EXACT.json "$scratch/EXACT.json"
cp "$annuli" "$scratch/Annuli.lean"
export LEAN_PATH="$scratch:$LEAN_PATH"
for m in Annuli Aperture Ledger Physical; do
  if [[ "$m" == Annuli ]]; then
    (cd "$scratch"; lean --trust=0 -DwarningAsError=true -o Annuli.olean Annuli.lean) >> "$scratch/LEAN.txt"
  else
    lean --trust=0 -DwarningAsError=true -o "$scratch/$m.olean" "$m.lean" >> "$scratch/LEAN.txt"
  fi
  (cd "$scratch"; LEAN_PATH=".:$LEAN_PATH" leanchecker "$m"; echo "leanchecker $m: exit 0") >> "$scratch/CHECKER.txt" 2>&1
done
cmp LEAN.txt "$scratch/LEAN.txt"
cmp CHECKER.txt "$scratch/CHECKER.txt"
echo 'A exact: CPU, Lean and individual kernel replays agree.'

