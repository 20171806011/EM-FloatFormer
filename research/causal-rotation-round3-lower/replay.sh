#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set absolute paths to built mathlib and dependencies}"
scratch=$(mktemp -d)
trap 'rm -f "$scratch"/{RotatingLower.olean,LEAN.txt,EXACT.json,CHECKER.txt}; rmdir "$scratch"' EXIT
sha256sum -c SHA256SUMS
python3 check.py > "$scratch/EXACT.json"
cmp EXACT.json "$scratch/EXACT.json"
lean --trust=0 -DwarningAsError=true -o "$scratch/RotatingLower.olean" RotatingLower.lean > "$scratch/LEAN.txt"
cmp LEAN.txt "$scratch/LEAN.txt"
(cd "$scratch"; LEAN_PATH=".:$LEAN_PATH" leanchecker RotatingLower; echo "leanchecker RotatingLower: exit 0") > "$scratch/CHECKER.txt" 2>&1
cmp CHECKER.txt "$scratch/CHECKER.txt"
echo 'A: CPU, Lean and leanchecker outputs agree.'
