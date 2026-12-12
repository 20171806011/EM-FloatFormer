#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 LEAN_NUM_THREADS=2
TOOLS="${M2_TOOLS:-$PWD/../m2-tools}"
if [[ -x "$TOOLS/lean-4.36.0-linux/bin/lean" ]]; then
  export PATH="$(cd "$TOOLS/lean-4.36.0-linux/bin" && pwd):$PATH"
fi
ML="${MATHLIB_ROOT:-$TOOLS/mathlib4}"
if [[ -d "$ML/.lake/build/lib/lean" ]]; then
  ML="$(cd "$ML" && pwd)"
  export LEAN_PATH="$ML/.lake/build/lib/lean"
  for p in "$ML"/.lake/packages/*/.lake/build/lib/lean; do
    [[ ! -d "$p" ]] || LEAN_PATH="$LEAN_PATH:$p"
  done
fi
exec python3 -B verify.py "$@"
