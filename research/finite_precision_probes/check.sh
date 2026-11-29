#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
math=$(cd "${1:?pass pinned Mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
src="$root/research/finite_precision_probes"
stage=$(mktemp -d)
if [ "${KEEP_STAGE:-0}" = 1 ]; then printf 'Preserved build stage: %s\n' "$stage"; else trap 'rm -rf -- "$stage"' EXIT; fi
cp "$root/research/a2_curvature_gaussian/Curvature.lean" "$stage/"
cp "$root/research/quadratic_readout/"*.lean "$stage/"
cp "$root/research/polynomial_address_degree/"*.lean "$stage/"
cp "$root/research/joint_cache_degree/"*.lean "$stage/"
cp "$src/"*.lean "$stage/"
cd "$math"
mapfile -t deps < <(awk '/^import Mathlib\./ {sub(/\r$/, "", $2); gsub(/\./,"/",$2); print $2 ".lean"}' "$stage/"*.lean | sort -u)
lake exe cache get "${deps[@]}"
lake env lean --version
printf 'Mathlib %s\n' "$(git rev-parse HEAD)"
cat lake-manifest.json
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
failed=0
for name in Curvature QuadraticGaussian QuadraticCapacity DegreeCost GaussianApproximation AddressUpper OrbitLower JointDegree TiltedCapacity UniversalDegree Precision Machine Probe; do
  test -f "$stage/$name.lean" || continue
  printf '\n=== %s ===\n' "$name"
  if ! lake env lean --root="$stage" -o "$stage/$name.olean" "$stage/$name.lean" >"$stage/$name.log" 2>&1; then failed=1; fi
  cat "$stage/$name.log"
  if grep -Fq 'sorryAx' "$stage/$name.log"; then failed=1; fi
  if [ -f "$stage/$name.olean" ]; then sha256sum "$stage/$name.olean"; fi
done
exit "$failed"
