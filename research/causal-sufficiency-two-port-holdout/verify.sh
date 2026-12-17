#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p="$(mktemp -d)"
trap 'rm -rf "$p"' EXIT
python3 oracle.py > "$p/EXACT.json"
python3 sumset.py > "$p/SUMSET.json"
cmp EXACT.json "$p/EXACT.json"
cmp SUMSET.json "$p/SUMSET.json"
lean --trust=0 -DwarningAsError=true -o "$p/Holdout.olean" Holdout.lean > "$p/LEAN.txt"
cmp LEAN.txt "$p/LEAN.txt"
(cd "$p"; LEAN_PATH=".:$LEAN_PATH" leanchecker Holdout)
echo 'Exact oracle, sumset replay, axiom report, and Lean kernel check passed.'
