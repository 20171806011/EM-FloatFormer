#!/usr/bin/env bash
set -euo pipefail
# Use matching Lean and built Mathlib. Run in a disposable copy.
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for mod in SuffixFrontier SeedFrontier Probe; do
  echo "+ lean -j2 --trust=0 -DwarningAsError=true -o $mod.olean $mod.lean"
  lean -j2 --trust=0 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  echo "+ leanchecker $mod"
  leanchecker "$mod"
  echo "$mod: checked"
done
