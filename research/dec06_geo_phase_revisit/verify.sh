#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
root="${1:-inputs}"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
manifest=$(realpath inputs.sha256); (cd "$root" && sha256sum -c "$manifest")
python3 replay.py "$root" > "$out"
diff -u results.json "$out"
