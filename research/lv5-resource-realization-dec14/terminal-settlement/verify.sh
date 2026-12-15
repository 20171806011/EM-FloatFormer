#!/bin/sh
set -eu
d=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH=. LEAN_NUM_THREADS=1
cp "$d/Terminal.lean" .
lean --version
lean -j1 --trust=0 -DwarningAsError=true -o Terminal.olean Terminal.lean
leanchecker -v Terminal
leanchecker --fresh -v Terminal
python3 -B "$d/exact.py" | cmp - "$d/EXACT.json"
printf 'PASS: Lean arithmetic and exact rational replay\n'
