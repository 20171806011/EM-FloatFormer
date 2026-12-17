#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set absolute paths to built mathlib and its dependencies}"
sha256sum -c SHA256SUMS
export PYTHONDONTWRITEBYTECODE=1
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
python3 clock_holdout_corrected.py > "$dir/EXACT.json"
python3 audit.py > "$dir/AUDIT.json"
cmp EXACT.json "$dir/EXACT.json"
cmp AUDIT.json "$dir/AUDIT.json"
lean --trust=0 -DwarningAsError=true -o "$dir/CappedBootstrap.olean" CappedBootstrap.lean > "$dir/AXIOMS.txt"
cmp AXIOMS.txt "$dir/AXIOMS.txt"
(cd "$dir"; LEAN_PATH=".:$LEAN_PATH" leanchecker CappedBootstrap)
echo 'Exact Python outputs and independent CappedBootstrap kernel replay match.'
