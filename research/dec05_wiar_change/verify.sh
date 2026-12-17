#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version | grep -F 'version 4.19.0'
"${LEAN:-lean}" --trust=0 -DwarningAsError=true "$here/ChangeCount.lean" > "$tmp/lean-axioms.txt"
cmp "$here/lean-axioms.txt" "$tmp/lean-axioms.txt"
if [[ $# -eq 0 ]]; then
    base='https://raw.githubusercontent.com/linteresa/WiAR/master/data'
    names=(volunteerD_2.rar volunteerE_2.rar volunteer_f_all_data.rar)
    pids=()
    for i in 0 1 2; do
        (curl -fLsS --retry 2 --max-time 120 "$base/${names[i]}" -o "$tmp/$i.rar") &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    set -- "$tmp/0.rar" "$tmp/1.rar" "$tmp/2.rar"
fi
[[ $# -eq 3 ]]
python3 "$here/forecast.py" "$@" > "$tmp/results.json"
cmp "$here/results.json" "$tmp/results.json"
echo 'Forecast output and Lean axioms verified.'
