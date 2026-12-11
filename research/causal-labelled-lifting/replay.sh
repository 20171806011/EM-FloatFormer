#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{Labelled.olean,Gauge.olean,EXACT.txt,LEAN.txt,CHECK.txt}; rmdir "$tmp"' EXIT
python3 verify.py > "$tmp/EXACT.txt"
cmp EXACT.txt "$tmp/EXACT.txt"
for mod in Labelled Gauge; do
    lean --trust=0 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean"
    (cd "$tmp" && LEAN_PATH=".:$LEAN_PATH" leanchecker "$mod") >&2
    echo "leanchecker $mod: exit 0" >> "$tmp/CHECK.txt"
done > "$tmp/LEAN.txt"
cmp LEAN.txt "$tmp/LEAN.txt"
cmp CHECK.txt "$tmp/CHECK.txt"
echo "Finite oracle, Lean axioms and leanchecker match."
