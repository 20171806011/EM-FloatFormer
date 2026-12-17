#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version | grep -F 'version 4.19.0'
"${LEAN:-lean}" --trust=0 -DwarningAsError=true "$here/Memory.lean" > "$tmp/lean-axioms.txt"
cmp "$here/lean-axioms.txt" "$tmp/lean-axioms.txt"
python3 "$here/cover.py" > "$tmp/results.json"
cmp "$here/results.json" "$tmp/results.json"
echo 'Finite covers and Lean output verified.'
