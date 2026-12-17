#!/usr/bin/env bash
# Source from this directory. The local sibling bundle is used only as a fallback.
if [[ -z "${LEAN_BIN:-}" ]]; then
  if [[ -x ../m2-tools/lean-4.36.0-linux/bin/lean ]]; then
    LEAN_BIN="$(cd ../m2-tools/lean-4.36.0-linux/bin && pwd)"
  else
    LEAN_BIN="$(dirname "$(command -v lean)")"
  fi
fi
export PATH="$LEAN_BIN:$PATH"
if [[ -z "${LEAN_PATH:-}" ]]; then
  ML="${MATHLIB_ROOT:-../m2-tools/mathlib4}"
  ML="$(cd "$ML" && pwd)"
  LEAN_PATH="$ML/.lake/build/lib/lean"
  for sub in "$ML"/.lake/packages/*/.lake/build/lib/lean; do
    if [[ -d "$sub" ]]; then LEAN_PATH="$LEAN_PATH:$sub"; fi
  done
fi
export LEAN_PATH
