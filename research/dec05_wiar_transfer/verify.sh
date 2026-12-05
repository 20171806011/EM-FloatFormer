#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ $# -eq 0 ]]; then
    for p in D E; do
        curl -fLsS --max-time 120 \
          "https://raw.githubusercontent.com/linteresa/WiAR/master/data/volunteer${p}_2.rar" \
          -o "$tmp/$p.rar"
    done
    set -- "$tmp/D.rar" "$tmp/E.rar"
fi
[[ $# -eq 2 ]]
python3 "$here/transfer.py" "$1" "$2" > "$tmp/results.json"
cmp "$here/results.json" "$tmp/results.json"
echo 'Exact WiAR replay result verified.'
