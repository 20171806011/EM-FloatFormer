#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version | grep -F 'version 4.19.0'
"${LEAN:-lean}" --trust=0 -DwarningAsError=true "$here/GainCeiling.lean" > "$tmp/lean-axioms.txt"
cmp "$here/lean-axioms.txt" "$tmp/lean-axioms.txt"
if [[ $# -eq 0 ]]; then
    curl -fLsS --retry 2 --max-time 120 \
      'https://raw.githubusercontent.com/linteresa/WiAR/master/data/volunteer_b_all_data.rar' \
      -o "$tmp/B.rar"
    set -- "$tmp/B.rar"
fi
[[ $# -eq 1 ]]
python3 "$here/ceiling.py" "$1" > "$tmp/results.json"
cmp "$here/results.json" "$tmp/results.json"
echo 'Replay counts and Lean axioms verified.'
