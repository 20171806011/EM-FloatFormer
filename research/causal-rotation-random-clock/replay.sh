#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ -z "${LEAN_PATH:-}" ]]; then
  root="${M2_TOOLS:-}"
  if [[ -z "$root" ]]; then
    p=$PWD
    while [[ "$p" != / ]]; do
      if [[ -x "$p/m2-tools/lean-4.36.0-linux/bin/lean" ]]; then
        root="$p/m2-tools"
        break
      fi
      p=$(dirname "$p")
    done
  fi
  if [[ -z "$root" ]]; then
    echo "Set M2_TOOLS or set PATH and absolute LEAN_PATH for built mathlib." >&2
    exit 1
  fi
  root=$(cd "$root" && pwd)
  export PATH="$root/lean-4.36.0-linux/bin:$PATH"
  deps=("$root"/mathlib4/.lake/packages/*/.lake/build/lib/lean)
  deps+=("$root/mathlib4/.lake/build/lib/lean" "$root/lean-4.36.0-linux/lib/lean")
  LEAN_PATH=$(IFS=:; echo "${deps[*]}")
  export LEAN_PATH
fi
sha256sum -c SHA256SUMS
python3 -B verify.py
