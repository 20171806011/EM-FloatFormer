#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set absolute dependency paths for the pinned mathlib}"
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{WeightedStream.olean,LEAN.txt,EXACT.json,CHECKER.txt}; rmdir "$tmp"' EXIT
sha256sum -c SHA256SUMS
python3 check.py > "$tmp/EXACT.json"
cmp EXACT.json "$tmp/EXACT.json"
lean --trust=0 -DwarningAsError=true -o "$tmp/WeightedStream.olean" WeightedStream.lean > "$tmp/LEAN.txt"
cmp LEAN.txt "$tmp/LEAN.txt"
(cd "$tmp"; LEAN_PATH=".:$LEAN_PATH" leanchecker WeightedStream; echo "leanchecker WeightedStream: exit 0") > "$tmp/CHECKER.txt" 2>&1
cmp CHECKER.txt "$tmp/CHECKER.txt"
echo 'CPU, Lean, and leanchecker outputs agree.'
