#!/usr/bin/env bash
set -euo pipefail
umask 077
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 LC_ALL=C
if [ "$#" -ne 0 ]; then echo 'offline only: bash verify.sh' >&2; exit 2; fi
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
sha256sum -c PRECOMMIT.sha256 ANALYSIS.sha256
python3 -I -B check.py
python3 -I -B fixture.py
echo 'NETWORK_BLOCKED: no scientific outcome. No network request made by this replay.'
