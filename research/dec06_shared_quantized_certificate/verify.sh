#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
root="$1"
out=$(mktemp)
trap 'rm -f "$out"' EXIT
manifest=$(realpath ../dec06_factory_phase_proximity/input.sha256)
(cd "$root" && sha256sum -c "$manifest")
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true Shared.lean
python3 pair_joint.py "$root" > "$out"
diff -u audited_results.json "$out"
echo 'Recomputed audited_results.json: byte-identical'
