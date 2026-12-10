#!/bin/sh
set -eu
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$base"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B extract.py visible "$d" >&2
python3 -B predict.py "$d/visible.json" "$d/predictions.json" >&2
cmp PREDICTIONS.json "$d/predictions.json"
lock=$(sha256sum "$d/predictions.json" | cut -d' ' -f1)
python3 -B extract.py scorer "$d" >&2
python3 -B score.py "$d" --prediction-digest "$lock"
