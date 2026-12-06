#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true Witness.lean > "$tmp/axioms"
diff -u lean-axioms.txt "$tmp/axioms"
python3 audit.py > "$tmp/results"
diff -u results.json "$tmp/results"
echo "Lean and exact rational regression logs reproduced."
