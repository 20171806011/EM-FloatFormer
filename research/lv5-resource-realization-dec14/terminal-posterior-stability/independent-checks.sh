#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here/experiments"
python3 -B replay.py | cmp - EXACT.json
python3 -B loss_lp.py | cmp - LOSS-EXACT.json
python3 -B grid_replay.py | cmp - GRID-EXACT.json
echo 'PASS: positive-meter, loss-polytope and finite-grid rational oracles'
