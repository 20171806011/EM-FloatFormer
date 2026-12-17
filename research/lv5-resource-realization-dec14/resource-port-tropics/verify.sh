#!/bin/sh
set -eu
src=$(realpath "$(dirname "$0")")
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
cp "$src"/Port.lean .
export LEAN_NUM_THREADS=1 LEAN_PATH=.
lean --version
lean -j1 --trust=0 -DwarningAsError=true -o Port.olean Port.lean
leanchecker -v Port
leanchecker --fresh -v Port
echo PASS
