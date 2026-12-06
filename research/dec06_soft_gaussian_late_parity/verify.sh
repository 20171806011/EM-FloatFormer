#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version | grep -F 'version 4.19.0'
"${LEAN:-lean}" --trust=0 -DwarningAsError=true "$here/GaussianMargins.lean" > "$tmp/lean-axioms.txt"
cmp "$here/lean-axioms.txt" "$tmp/lean-axioms.txt"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 "$here/triangle.py" > "$tmp/results.json"
cmp "$here/results.json" "$tmp/results.json"
echo 'Margin certificates and numerical equalizer verified.'
