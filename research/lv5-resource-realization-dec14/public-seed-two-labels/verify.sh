#!/bin/sh
set -eu
d=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export LEAN_PATH=. LEAN_NUM_THREADS=1
cp "$d/PublicSeed.lean" .
lean --version
lean -j1 --trust=0 -DwarningAsError=true -o PublicSeed.olean PublicSeed.lean
leanchecker -v PublicSeed
leanchecker --fresh -v PublicSeed
python3 -B "$d/replay.py" | cmp - "$d/EXACT.json"
printf 'PASS: public-seed finite algebra and exact CPU certificates\n'
