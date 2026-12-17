#!/usr/bin/env bash
# Run with Lean 4.36.0 and the pinned mathlib environment on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/ClockGeometry.olean" "$tmp/EXACT.txt" "$tmp/LEAN.txt" "$tmp/LEANCHECKER.txt"; rmdir "$tmp"' EXIT
python3 verify.py > "$tmp/EXACT.txt"
cmp EXACT.txt "$tmp/EXACT.txt"
lean --trust=0 -DwarningAsError=true -o "$tmp/ClockGeometry.olean" ClockGeometry.lean > "$tmp/LEAN.txt"
cmp LEAN.txt "$tmp/LEAN.txt"
(
  cd "$tmp"
  LEAN_PATH=".:$LEAN_PATH" leanchecker ClockGeometry
  printf '%s\n' 'leanchecker ClockGeometry: exit 0'
) > "$tmp/LEANCHECKER.txt" 2>&1
cmp LEANCHECKER.txt "$tmp/LEANCHECKER.txt"
echo 'Exact replay, Lean axioms and checker status match.'
