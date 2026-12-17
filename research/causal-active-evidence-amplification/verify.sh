#!/usr/bin/env bash
# CPU replay. No network, package installation, project edits or external state.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONHASHSEED=0
export LEAN_NUM_THREADS=2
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
