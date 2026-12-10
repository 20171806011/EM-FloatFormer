#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src"
sha256sum --check SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B verify.py > "$tmp/cpu"
cmp CPU.json "$tmp/cpu"
cp Capacity.lean "$tmp/"
(cd "$tmp"; lean --trust=0 -o Capacity.olean Capacity.lean > axioms
cmp "$src/AXIOMS.txt" axioms
LEAN_PATH=".:$LEAN_PATH" leanchecker Capacity)
printf '%s\n' 'Exact CPU checks, kernel axiom log and independent leanchecker reproduced.'
