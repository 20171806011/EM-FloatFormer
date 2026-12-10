#!/bin/sh
set -eu
export LC_ALL=C OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
case "$1" in /*) zip=$1;; *) zip=$PWD/$1;; esac
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$dir"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python -B replay.py fit "$zip" > "$tmp/calibration.json"
cmp "$tmp/calibration.json" CALIBRATION.json
python -B replay.py score "$zip" "$tmp/calibration.json" > "$tmp/score.json"
cmp "$tmp/score.json" EXACT.json
echo 'PASS: calibrated and scored under the frozen phase and timing rules'
