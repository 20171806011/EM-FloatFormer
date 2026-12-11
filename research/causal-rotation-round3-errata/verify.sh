#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c SHA256SUMS
python3 -B check.py > "$d/EXACT.json"
cmp EXACT.json "$d/EXACT.json"
lean --trust=0 -DwarningAsError=true -o "$d/Errata.olean" Errata.lean > "$d/LEAN.txt"
cmp LEAN.txt "$d/LEAN.txt"
(cd "$d"; LEAN_PATH=".:$LEAN_PATH" leanchecker Errata)
echo 'Corrected packet: exact CPU and Lean checks passed.'
