#!/usr/bin/env bash
set -euo pipefail
mode=${1:-all}
case "$mode" in
  --cpu|all) ;;
  *) echo 'Usage: bash reproduce.sh [--cpu|all]' >&2; exit 2 ;;
esac
if (( $# > 1 )); then echo 'Expected at most one mode.' >&2; exit 2; fi
if [[ -n "${MATHLIB_DIR:-}" ]]; then
  MATHLIB_DIR=$(cd "$MATHLIB_DIR" && pwd)
  export MATHLIB_DIR
fi
cd "$(dirname "$0")"
python3 -E -B -c 'import sys; assert sys.version_info >= (3, 10), "Python 3.10+ is required"; print(sys.version)'
for entry in layer/check.py recursive/check.py recursive/asymmetry.py search/frontier.py \
             asymptotic/check.py risk/check.py erasure/check.py dag/check.py; do
  echo "+ python3 -E -B $entry"
  python3 -E -B "$entry"
done
if [[ "$mode" == all ]]; then
  echo '+ bash lean/check.sh'
  bash lean/check.sh
fi
echo "PASS ($mode)"
