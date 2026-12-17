#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
run=$(mktemp -d)
trap 'rm -rf "$run"' EXIT
export LEAN_PATH="$run${LEAN_PATH:+:$LEAN_PATH}"
export PYTHONDONTWRITEBYTECODE=1
lean --version
echo "mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
for mod in OldNoise RingWitness; do
  echo "building $mod"
  lean -DwarningAsError=true -o "$run/$mod.olean" "$mod.lean"
  leanchecker -v "$mod"
done
python3 verify.py | diff -u CHECK.json -
python3 planner.py examples.json | diff -u EXAMPLE_RESULT.json -
echo 'CPU verifier and examples byte-match'
