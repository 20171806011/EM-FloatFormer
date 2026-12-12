#!/usr/bin/env bash
# Set M2_TOOLS to a prepared Lean 4.36.0 + mathlib directory, or set absolute
# PATH and LEAN_PATH yourself. No dependency installation or network access.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 LEAN_NUM_THREADS=2
TOOLS="${M2_TOOLS:-$PWD/../m2-tools}"
if [[ -d "$TOOLS/lean-4.36.0-linux/bin" ]]; then
  export PATH="$(cd "$TOOLS/lean-4.36.0-linux/bin" && pwd):$PATH"
fi
if [[ -d "${MATHLIB_ROOT:-$TOOLS/mathlib4}/.lake/build/lib/lean" ]]; then
  ML="$(cd "${MATHLIB_ROOT:-$TOOLS/mathlib4}" && pwd)"
  paths=("$ML"/.lake/packages/*/.lake/build/lib/lean "$ML/.lake/build/lib/lean")
  export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
fi
exec python3 -B replay.py "$@"
