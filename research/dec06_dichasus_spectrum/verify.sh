#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ $# -eq 0 ]]; then
    mkdir "$tmp/train" "$tmp/test"
    (cd "$tmp/train"; bash "$here/../dec06_dichasus_cross_view/fetch.sh")
    (cd "$tmp/test"; bash "$here/fetch_new.sh")
    set -- "$tmp/train" "$tmp/test"
fi
[[ $# -eq 2 ]]
(cd "$1"; sha256sum -c "$here/../dec06_dichasus_cross_view/inputs.sha256")
(cd "$2"; sha256sum -c "$here/inputs_new.sha256")
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 "$here/spectrum.py" "$1" "$2" > "$tmp/results.json"
cmp "$here/results.json" "$tmp/results.json"
echo 'Exact spectral transfer replay verified.'
