#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
run=$(mktemp -d)
trap 'rm -rf "$run"' EXIT
prev=$(printenv LEAN_PATH || true)
export LEAN_PATH="$run" PYTHONDONTWRITEBYTECODE=1
if [[ -n "$prev" ]]; then export LEAN_PATH="$run:$prev"; fi
lean --version
echo 'mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
for mod in Score Design Quota Coupling; do
    echo "building $mod"
    lean -DwarningAsError=true -o "$run/$mod.olean" "$mod.lean"
    leanchecker -v "$mod"
done
python3 verify.py | diff -u CHECK.json -
echo 'rare overrides, quota risks and paired-claim fixtures byte-match'
