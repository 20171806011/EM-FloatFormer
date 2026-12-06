#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version | grep -F 'version 4.19.0'
"${LEAN:-lean}" --trust=0 -DwarningAsError=true "$here/Fiber.lean" > "$tmp/lean-axioms.txt"
cmp "$here/lean-axioms.txt" "$tmp/lean-axioms.txt"
python3 "$here/canary.py" > "$tmp/results.json"
cmp "$here/results.json" "$tmp/results.json"
echo 'Fiber certificates and rational tests verified.'
