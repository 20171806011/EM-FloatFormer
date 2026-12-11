#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set absolute paths to built mathlib and dependencies}"
scratch=$(mktemp -d)
cleanup() {
  rm -f "$scratch"/{RotatingLower.olean,ClockMass.olean,ClockDrive.olean,LEAN.txt,EXACT.json,CHECKER.txt}
  rmdir "$scratch"
}
trap cleanup EXIT
sha256sum -c SHA256SUMS
python3 check.py > "$scratch/EXACT.json"
cmp EXACT.json "$scratch/EXACT.json"
export LEAN_PATH="$scratch:$LEAN_PATH"
for m in RotatingLower ClockMass ClockDrive; do
  lean --trust=0 -DwarningAsError=true -o "$scratch/$m.olean" "$m.lean" >> "$scratch/LEAN.txt"
  (cd "$scratch"; LEAN_PATH=".:$LEAN_PATH" leanchecker "$m"; echo "leanchecker $m: exit 0") >> "$scratch/CHECKER.txt" 2>&1
done
cmp LEAN.txt "$scratch/LEAN.txt"
cmp CHECKER.txt "$scratch/CHECKER.txt"
echo 'A: exact CPU, Lean and individual kernel replays agree.'

