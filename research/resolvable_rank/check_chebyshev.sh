#!/usr/bin/env bash
set -euo pipefail
root=$(git rev-parse --show-toplevel)
math=$(cd "${1:?pass pinned Mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
stage=$(mktemp -d)
if [ "${KEEP_STAGE:-0}" = 1 ]; then printf 'Preserved stage: %s\n' "$stage"; else trap 'rm -rf -- "$stage"' EXIT; fi
cp "$root/research/resolvable_rank/Chebyshev.lean" "$stage/"
cd "$math"
mapfile -t deps < <(awk '/^import Mathlib\./ {gsub(/\./,"/",$2); print $2 ".lean"}' "$stage/Chebyshev.lean")
lake exe cache get "${deps[@]}"
lake env lean --version
printf 'Mathlib %s\n' "$(git rev-parse HEAD)"
cat lake-manifest.json
code=0
lake env lean --root="$stage" -o "$stage/Chebyshev.olean" "$stage/Chebyshev.lean" >"$stage/compile.log" 2>&1 || code=$?
cat "$stage/compile.log"
printf 'Exit Chebyshev: %s\n' "$code"
if [ "$code" != 0 ] || rg -q 'sorryAx|error:|Lean.ofReduceBool' "$stage/compile.log"; then exit 1; fi
sha256sum "$stage/Chebyshev.olean"
