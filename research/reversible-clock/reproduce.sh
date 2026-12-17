#!/usr/bin/env bash
set -euo pipefail

root_dir=$(cd "$(dirname "$0")" && pwd)
mode=${1:-all}
case "$mode" in
  all|--cpu|--stdlib) ;;
  *) echo "Usage: bash reproduce.sh [all|--cpu|--stdlib]" >&2; exit 2 ;;
esac
if (( $# > 1 )); then echo 'Expected at most one mode.' >&2; exit 2; fi
if [[ -n "${MATHLIB_DIR:-}" ]]; then
  MATHLIB_DIR=$(cd "$MATHLIB_DIR" && pwd)
  export MATHLIB_DIR
fi
cd "$root_dir"
python3 -E -B -c 'import sys; assert sys.version_info >= (3, 10), "requires Python 3.10+"; print(sys.version.splitlines()[0])'
for test_file in clock/check.py paths/check.py paths/dominance.py cert/verify.py cert/dual.py cert/sweep.py; do
  echo "+ python3 -E -B $test_file"
  python3 -E -B "$test_file"
done
if [[ "$mode" != "--stdlib" ]]; then
  echo '+ python3 -E -B exact/check.py'
  python3 -E -B exact/check.py
fi
if [[ "$mode" == "all" ]]; then
  # Other machines can use a toolchain on PATH and set MATHLIB_DIR explicitly.
  local_cache="$root_dir/../m2-tools"
  if [[ -z "${MATHLIB_DIR:-}" && -d "$local_cache/mathlib4" ]]; then
    export MATHLIB_DIR="$local_cache/mathlib4"
  fi
  if ! command -v lean >/dev/null && [[ -x "$local_cache/lean-4.36.0-linux/bin/lean" ]]; then
    export PATH="$local_cache/lean-4.36.0-linux/bin:$PATH"
  fi
  echo '+ bash lean/check.sh'
  bash lean/check.sh
fi
echo "PASS ($mode)"
