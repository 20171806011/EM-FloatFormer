#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
root="${1:-inputs}"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
manifest=$(realpath input.sha256)
(cd "$root" && sha256sum -c "$manifest")
python3 factory_replay.py "$root" > "$out"
diff -u results.json "$out"
echo 'Recomputed results.json: byte-identical'
