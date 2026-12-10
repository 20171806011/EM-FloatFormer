#!/usr/bin/env bash
set -euo pipefail

: "${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned, built mathlib checkout; see lean/README.md.}"
math_dir=$(cd "$MATHLIB_DIR" && pwd)
cd "$(dirname "$0")"
revision=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$math_dir" rev-parse HEAD)" = "$revision"
version=$(lean --version)
case "$version" in
  *"version 4.36.0,"*"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"*) ;;
  *) echo "Expected Lean v4.36.0; got $version" >&2; exit 2 ;;
esac
printf '%s\nmathlib %s\n' "$version" "$revision"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
paths="$out:$math_dir/.lake/build/lib/lean"
for dir in "$math_dir"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then paths="$paths:$dir"; fi
done
export LEAN_PATH="$paths"
for module in Clock Pebbles Certificate; do
  lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
  leanchecker -v "$module"
done
