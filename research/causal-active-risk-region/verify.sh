#!/usr/bin/env bash
# Run in a fresh copy, with the pinned mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:$LEAN_PATH"
lean --version
for m in RowDual SoftPaths Cuts ChargedRead; do
    echo "+ lean -j2 --trust=0 -DwarningAsError=true -o $m.olean $m.lean"
    lean -j2 --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean"
    echo "+ leanchecker $m"
    leanchecker "$m"
    echo "$m: checked"
done
