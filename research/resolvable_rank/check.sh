#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
math=$(cd "${1:?pass pinned Mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
stage=$(mktemp -d)
if [ "${KEEP_STAGE:-0}" = 1 ]; then printf 'Preserved stage: %s\n' "$stage"; else trap 'rm -rf -- "$stage"' EXIT; fi
cp "$root/research/probe_backtracking/GaussianProbe.lean" "$root/research/noise_geometry/Geometry.lean" "$stage/"
cp "$root/research/resolvable_rank/"*.lean "$stage/"
cd "$math"
mapfile -t deps < <(awk '/^import Mathlib\./ {gsub(/\./,"/",$2); print $2 ".lean"}' "$stage/"*.lean | sort -u)
lake exe cache get "${deps[@]}"
lake env lean --version
printf 'Mathlib %s\n' "$(git rev-parse HEAD)"
cat lake-manifest.json
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
failed=0
for name in GaussianProbe Geometry Comparison Approximation Boundary; do
  if [ ! -f "$stage/$name.lean" ]; then continue; fi
  printf '\n=== %s ===\n' "$name"
  code=0
  lake env lean --root="$stage" -o "$stage/$name.olean" "$stage/$name.lean" >"$stage/$name.log" 2>&1 || code=$?
  cat "$stage/$name.log"
  printf 'Exit %s: %s\n' "$name" "$code"
  if [ "$code" != 0 ] || rg -q 'sorryAx|error:|Lean.ofReduceBool' "$stage/$name.log"; then failed=1; fi
  if [ -f "$stage/$name.olean" ]; then sha256sum "$stage/$name.olean"; fi
done
exit "$failed"
