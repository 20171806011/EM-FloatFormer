#!/usr/bin/env bash
set -euo pipefail
umask 077
export LC_ALL=C
if (( $# > 1 )); then echo 'Usage: bash verify.sh [join-directory]' >&2; exit 2; fi
if (( $# )); then source_dir="$(cd -- "$1" && pwd -P)"; fi
cd -- "$(dirname -- "$0")"
sha256sum -c PREREG.sha256
sha256sum -c SHA256SUMS
python3 -I -S -B exercise.py "${source_dir:-../causal-ebq-join}" | cmp - expected.json
echo "Synthetic dispatch/lineage simulation verified. No real acquisition or model result."
