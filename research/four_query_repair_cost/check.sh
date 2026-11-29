#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
math=$(cd "${1:?pass pinned Mathlib checkout}" && pwd)
expected=f897ebcf72cd16f89ab4577d0c826cd14afaafc7
test "$(git -C "$math" rev-parse HEAD)" = "$expected"
src="$root/research/four_query_repair_cost"
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cp "$root/research/a2_curvature_gaussian/Curvature.lean" "$stage/"
cp "$root/research/a2_curvature_gaussian/Gaussian.lean" "$stage/"
cp "$root/research/cache_observation_computation/TwoReads.lean" "$stage/"
cp "$root/research/one_read_continuum/Grid.lean" "$stage/"
cp "$root/research/one_read_continuum/QueryArithmetic.lean" "$stage/"
cp "$root/research/four_query_rigidity/AliasPair.lean" "$stage/"
cp "$root/research/four_query_rigidity/Repair.lean" "$stage/"
cp "$src"/*.lean "$stage/"
cd "$math"
mapfile -t deps < <(awk '/^import Mathlib\./ {sub(/\r$/, "", $2); gsub(/\./,"/",$2); print $2 ".lean"}' "$stage"/*.lean | sort -u)
lake exe cache get "${deps[@]}"
lake env lean --version
printf 'Mathlib %s\n' "$(git rev-parse HEAD)"
cat lake-manifest.json
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
failed=0
for name in Curvature.lean Gaussian.lean TwoReads.lean Grid.lean QueryArithmetic.lean AliasPair.lean Repair.lean $(find "$src" -maxdepth 1 -name '*.lean' -printf '%f\n' | sort); do
  printf '\n=== %s ===\n' "$name"
  if ! lake env lean --root="$stage" -o "$stage/${name%.lean}.olean" "$stage/$name" >"$stage/$name.log" 2>&1; then failed=1; fi
  cat "$stage/$name.log"
  if grep -Fq 'sorryAx' "$stage/$name.log"; then failed=1; fi
  if [ -f "$stage/${name%.lean}.olean" ]; then sha256sum "$stage/${name%.lean}.olean"; fi
done
exit "$failed"
