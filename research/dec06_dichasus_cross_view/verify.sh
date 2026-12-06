#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ $# -eq 0 ]]; then
    (cd "$tmp"; bash "$here/fetch.sh")
    set -- "$tmp"
fi
[[ $# -eq 1 ]]
(cd "$1"; sha256sum -c "$here/inputs.sha256")
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 "$here/cross_view.py" "$1" > "$tmp/result.json"
cmp "$here/results.json" "$tmp/result.json"
echo 'Exact cross-view replay verified.'
