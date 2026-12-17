#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
math=$(cd "${1:?pass pinned Mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
src="$root/research/sensor_bin_certificates"
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cp "$root/research/continuum_risk/GaussianPair.lean" "$stage/"
cp "$root/research/continuum_risk/PairBudget.lean" "$stage/"
cp "$src"/*.lean "$stage/"
cd "$math"
mapfile -t deps < <(awk '/^import Mathlib\./ {sub(/\r$/, "", $2); gsub(/\./,"/",$2); print $2 ".lean"}' "$stage"/*.lean | sort -u)
lake exe cache get "${deps[@]}"
lake env lean --version
printf 'Mathlib %s\n' "$(git rev-parse HEAD)"
cat lake-manifest.json
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
failed=0
for name in GaussianPair PairBudget ProductCoupling BinCertificates GridConcentration PosteriorRisk AverageQueries; do
  test -f "$stage/$name.lean" || continue
  printf '\n=== %s ===\n' "$name"
  if ! lake env lean --root="$stage" -o "$stage/$name.olean" "$stage/$name.lean" >"$stage/$name.log" 2>&1; then failed=1; fi
  cat "$stage/$name.log"
  if grep -Fq 'sorryAx' "$stage/$name.log"; then failed=1; fi
  if [ -f "$stage/$name.olean" ]; then sha256sum "$stage/$name.olean"; fi
done
exit "$failed"
