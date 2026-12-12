#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 LEAN_NUM_THREADS=2
mode="${1:-full}"
case "$mode" in full|--cpu|--fresh|--emit-lean) ;; *) echo 'Usage: bash replay.sh [--cpu|--fresh|--emit-lean]' >&2; exit 2 ;; esac
if [[ "$mode" != --emit-lean ]]; then
  sha256sum -c SHA256SUMS
  python3 -B oracle.py | cmp - EXACT.json
  echo 'Exact CPU record matched'
fi
[[ "$mode" != --cpu ]] || exit 0
TOOLS="${M2_TOOLS:-$PWD/../m2-tools}"
if [[ -d "$TOOLS/lean-4.36.0-linux/bin" ]]; then
  export PATH="$(cd "$TOOLS/lean-4.36.0-linux/bin" && pwd):$PATH"
fi
if [[ -d "${MATHLIB_ROOT:-$TOOLS/mathlib4}/.lake/build/lib/lean" ]]; then
  ML="$(cd "${MATHLIB_ROOT:-$TOOLS/mathlib4}" && pwd)"
  paths=("$ML"/.lake/packages/*/.lake/build/lib/lean "$ML/.lake/build/lib/lean")
  export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
fi
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
cp ./*.lean "$tmp"
base="$PWD"
cd "$tmp"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
{
  trap 'cat replay.log >&2' ERR
  lean --version | grep 'version 4.36.0,'
  for m in EchoBound EchoTape EchoPhysical EchoMask Replay; do
    ! grep -E '\b(sorry|admit|axiom|unsafe|native_decide)\b' "$m.lean" || exit 1
    diff -u <(sed -nE 's/^theorem ([[:alnum:]_]+).*/\1/p' "$m.lean") <(sed -nE 's/^#print axioms Echo\.([[:alnum:]_]+)$/\1/p' "$m.lean")
    lean -j2 --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker -v "$m"
    echo "$m checked, exit 0"
  done
} > replay.log 2>&1
if [[ "$mode" == --emit-lean ]]; then
  cat replay.log
else
  cmp replay.log "$base/LEAN.txt"
  echo 'Lean axiom log and kernel replay matched'
  if [[ "$mode" == --fresh ]]; then
    leanchecker --fresh -v Replay
    echo 'Replay with imports checked from a fresh kernel, exit 0'
  fi
fi
