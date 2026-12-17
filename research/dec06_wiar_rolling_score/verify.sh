#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true "$here/Codes.lean" > "$tmp/axioms"
diff -u "$here/lean-axioms.txt" "$tmp/axioms"
if [[ $# == 0 ]]; then
    url='https://raw.githubusercontent.com/linteresa/WiAR/master/data'
    names=(volunteer_a_all_data.rar volunteer_b_all_data.rar volunteer_c_all_data.rar volunteerD_2.rar volunteerE_2.rar volunteer_f_all_data.rar)
    pids=()
    for i in 0 1 2 3 4 5; do
        (curl -fLsS --retry 2 --max-time 120 "$url/${names[i]}" -o "$tmp/$i.rar") &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    set -- "$tmp/0.rar" "$tmp/1.rar" "$tmp/2.rar" "$tmp/3.rar" "$tmp/4.rar" "$tmp/5.rar"
fi
[[ $# == 6 ]]
python3 "$here/panel.py" "$@" > "$tmp/results"
diff -u "$here/results.json" "$tmp/results"
