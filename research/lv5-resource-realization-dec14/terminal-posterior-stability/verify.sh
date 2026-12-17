#!/bin/sh
set -eu
d=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH=. LEAN_NUM_THREADS=1
cp "$d/Stability.lean" .
lean --version
lean -j1 --trust=0 -DwarningAsError=true -o Stability.olean Stability.lean
leanchecker -v Stability
leanchecker --fresh -v Stability
python3 -B "$d/replay.py" | cmp - "$d/EXACT.json"
printf 'PASS: integer scan and exact CPU replay\n'
