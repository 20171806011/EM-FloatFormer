#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean_bin="${LEAN:-lean}"
"$lean_bin" --version
"$lean_bin" --trust=0 -DwarningAsError=true Audit.lean | tee "$tmp/axioms.txt"
diff -u axioms.txt "$tmp/axioms.txt"
python audit.py "$@" --output "$tmp/results.json"
diff -u results.json "$tmp/results.json"
echo 'Lean axiom output and replay JSON match.'
