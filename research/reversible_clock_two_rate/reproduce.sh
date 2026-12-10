#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B verify.py > "$tmp/cpu.json"
cmp "$tmp/cpu.json" cpu.json
lean --version
lean --trust=0 -DwarningAsError=true -o "$tmp/TwoRate.olean" TwoRate.lean > "$tmp/AXIOMS.txt"
cmp AXIOMS.txt "$tmp/AXIOMS.txt"
LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" leanchecker -v TwoRate
echo 'exact enumeration and mathematical kernel checks passed'
