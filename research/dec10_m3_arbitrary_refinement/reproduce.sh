#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
python3 -B verify.py > "$out/FINITE.txt"
cmp FINITE.txt "$out/FINITE.txt"
lean --version
lean --trust=0 -DwarningAsError=true -o "$out/ArbitraryRefinement.olean" ArbitraryRefinement.lean > "$out/LEAN_CHECK.txt"
cmp LEAN_CHECK.txt "$out/LEAN_CHECK.txt"
LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" leanchecker -v ArbitraryRefinement
echo "Exact audit, Lean axiom report and leanchecker passed."
