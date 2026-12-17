#!/usr/bin/env bash
set -euo pipefail
# Run from this directory with Lean 4.36.0 and its compatible built Mathlib on LEAN_PATH.
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for mod in Deficiency RouteRealization CellCapacity ThreeAddresses; do
  echo "+ lean -j2 --trust=0 -DwarningAsError=true -o $mod.olean $mod.lean"
  lean -j2 --trust=0 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  echo "+ leanchecker $mod"
  leanchecker "$mod"
  echo "$mod: checked"
done
