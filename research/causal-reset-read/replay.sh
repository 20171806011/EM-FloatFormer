#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ -n "${M2_TOOLS:-}" || -z "${LEAN_PATH:-}" ]]; then
    root="${M2_TOOLS:-}"
    if [[ -z "$root" ]]; then
        d=$PWD
        while [[ "$d" != / ]]; do
            if [[ -d "$d/m2-tools/lean-4.36.0-linux" ]]; then root="$d/m2-tools"; break; fi
            d=$(dirname "$d")
        done
    fi
    [[ -n "$root" ]] || { echo 'Set M2_TOOLS or PATH and absolute LEAN_PATH.' >&2; exit 2; }
    root=$(cd "$root" && pwd)
    export PATH="$root/lean-4.36.0-linux/bin:$PATH"
    deps=("$root"/mathlib4/.lake/packages/*/.lake/build/lib/lean)
    deps+=("$root/mathlib4/.lake/build/lib/lean" "$root/lean-4.36.0-linux/lib/lean")
    export LEAN_PATH="$(IFS=:; echo "${deps[*]}")"
fi
sha256sum -c SHA256SUMS
python3 -B verify.py
printf '%s\n' 'All exact checks, Lean reports and checker logs match.'
