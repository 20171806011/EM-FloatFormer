#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c SHA256SUMS
python3 -B clock_holdout.py > "$d/EXACT.json"
cmp EXACT.json "$d/EXACT.json"
lean --trust=0 -DwarningAsError=true -o "$d/Holdout.olean" Holdout.lean > "$d/LEAN.txt"
cmp LEAN.txt "$d/LEAN.txt"
(cd "$d"; LEAN_PATH=".:$LEAN_PATH" leanchecker Holdout)
echo 'Holdout predictions, exact replay and Lean checks agreed.'
