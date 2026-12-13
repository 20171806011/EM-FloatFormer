#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 LEAN_NUM_THREADS=2
if [[ "${1:-}" != "--emit-lean" ]]; then
    sha256sum --check --strict SHA256SUMS
    python3 -B exact.py | cmp records/exact.json -
    python3 -B window_check.py
    echo "PASS exact CPU transcript"
fi
case "${1:-}" in
    --cpu) exit 0 ;;
    --emit-lean) args=(--print) ;;
    "") args=() ;;
    *) echo "Usage: bash verify.sh [--cpu|--emit-lean]" >&2; exit 2 ;;
esac
TOOLS="${M2_TOOLS:-$PWD/../m2-tools}"
ML="${MATHLIB_ROOT:-$TOOLS/mathlib4}"
if [[ -d "$TOOLS/lean-4.36.0-linux/bin" ]]; then
    export PATH="$(cd "$TOOLS/lean-4.36.0-linux/bin" && pwd):$PATH"
fi
if [[ -d "$ML/.lake/build/lib/lean" ]]; then
    ROOT="$(cd "$ML" && pwd)"
    deps=("$ROOT"/.lake/packages/*/.lake/build/lib/lean "$ROOT/.lake/build/lib/lean")
    export LEAN_PATH="$(IFS=:; echo "${deps[*]}")"
fi
exec python3 -B kernel.py "${args[@]}"
