#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
 echo 'Usage: verify.sh <cross-view data dir> <spectral data dir> <phase data dir>' >&2
 exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
old=$(realpath "$1"); prior=$(realpath "$2"); new=$(realpath "$3")
(cd "$old"; sha256sum -c "$here/../dec06_dichasus_cross_view/inputs.sha256")
(cd "$prior"; sha256sum -c "$here/../dec06_dichasus_spectrum/inputs_new.sha256")
(cd "$new"; sha256sum -c "$here/inputs.sha256")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true "$here/Phase.lean" > "$tmp/axioms"
diff -u "$here/lean-axioms.txt" "$tmp/axioms"
OPENBLAS_NUM_THREADS=1 python3 "$here/phase.py" "$old" "$prior" "$new" > "$tmp/results"
diff -u "$here/results.json" "$tmp/results"
echo 'Pinned ranges, Lean kernel and CSI replay verified.'
