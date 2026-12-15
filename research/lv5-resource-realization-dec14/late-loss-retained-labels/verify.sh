#!/bin/sh
set -eu
d=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH=. LEAN_NUM_THREADS=1
cp "$d/LateLossMemory.lean" .
lean --version
lean -j1 --trust=0 -DwarningAsError=true -o LateLossMemory.olean LateLossMemory.lean
leanchecker -v LateLossMemory
leanchecker --fresh -v LateLossMemory
python3 -B "$d/replay.py" | cmp - "$d/EXACT.json"
printf 'PASS: finite greedy/capacity spine and exact CPU replay\n'
