#!/usr/bin/env bash
set -euo pipefail
base="$(realpath "$1")"
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
python3 synthetic.py "$base" | cmp SYNTHETIC.json -
echo 'PASS: unchanged reader, mirrored validation, receipt trust, and unselected-arm blind boundary.'
