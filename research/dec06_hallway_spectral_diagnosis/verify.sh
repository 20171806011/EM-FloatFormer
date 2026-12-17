#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
root="$1"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
manifest=$(realpath ../dec06_hallway_cache_holdout/inputs.sha256)
(cd "$root" && sha256sum -c "$manifest")
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true Canary.lean
python3 delay.py "$root" > "$out"
diff -u results.json "$out"
echo 'Recomputed results.json: byte-identical'
