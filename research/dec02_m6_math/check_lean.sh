#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean_bin="${LEAN:-lean}"
version="$("$lean_bin" --version)"
case "$version" in
  'Lean (version 4.24.0, '*) ;;
  *) echo "This proof bundle pins Lean 4.24.0. Found $version" >&2; exit 1 ;;
esac
printf '%s\n' "$version"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
modules=(ThresholdLower Capacity ThresholdUpper OrderedADC PairCacheLower PairCacheUpper PairFrontier FourCodes OutputWord)
for mod in "${modules[@]}"; do
  printf '\n$ lean -DwarningAsError=true -o <build>/%s.olean %s.lean\n' "$mod" "$mod"
  "$lean_bin" -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean" 2>&1 | tee "$build/$mod.log"
  if grep -Eq '(sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|Lean\.ofReduceNat|^.*warning:)' "$build/$mod.log"; then
    echo "Unexpected warning or proof dependency in $mod" >&2
    exit 1
  fi
done
printf '\nPASS. Checked %s modules from source.\n' "${#modules[@]}"
