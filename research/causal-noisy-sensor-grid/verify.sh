#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c SHA256SUMS
python3 replay.py > "$d/EXACT.json"
cmp EXACT.json "$d/EXACT.json"
lean --trust=0 -DwarningAsError=true -o "$d/NoisyGrid.olean" NoisyGrid.lean > "$d/LEAN.txt"
cmp LEAN.txt "$d/LEAN.txt"
(cd "$d"; LEAN_PATH=".:$LEAN_PATH" leanchecker NoisyGrid)
echo 'Exact replay and Lean kernel check passed.'
