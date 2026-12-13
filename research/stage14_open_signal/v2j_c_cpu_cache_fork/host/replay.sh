#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export HF_HUB_OFFLINE=1 HF_HUB_DISABLE_TELEMETRY=1 CUDA_VISIBLE_DEVICES=""
export MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
py="${PYTHON:-python}"
sha256sum --check --strict SHA256SUMS
out="$(mktemp -d)"
echo "New local output: $out"
"$py" -B test_negative.py
"$py" -B run.py offline --output "$out/cpu.json"
"$py" -B locate_partition.py > "$out/partition.json"
"$py" -B verify.py "$out/cpu.json" "$out/partition.json"

