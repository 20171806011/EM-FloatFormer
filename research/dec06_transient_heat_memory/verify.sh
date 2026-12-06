#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true Prefix.lean > "$tmp/axioms"
diff -u lean-axioms.txt "$tmp/axioms"
python3 transient.py > "$tmp/results"
diff -u results.json "$tmp/results"
