#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c SHA256SUMS
python3 oracle.py > "$d/EXACT.json"
cmp EXACT.json "$d/EXACT.json"
lean --trust=0 -DwarningAsError=true -o "$d/Bench.olean" Bench.lean > "$d/LEAN.txt"
cmp LEAN.txt "$d/LEAN.txt"
(cd "$d"; LEAN_PATH=".:$LEAN_PATH" leanchecker Bench)
echo 'Frozen replay and Lean kernel checks passed.'
