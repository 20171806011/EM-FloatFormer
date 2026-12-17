#!/usr/bin/env bash
# Run in a disposable copy with absolute paths to the compiled mathlib checkout.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:$LEAN_PATH"
lean --version
for m in Receipt Load Compact Bridge UniformRisk; do
  echo "+ lean -j2 --trust=0 -DwarningAsError=true -o $m.olean $m.lean"
  lean -j2 --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean"
  echo "+ leanchecker $m"
  leanchecker "$m"
  echo "$m: checked"
done
