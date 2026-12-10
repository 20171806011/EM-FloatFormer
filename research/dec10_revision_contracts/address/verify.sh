#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
"$LEAN" --version
"$LEAN" --trust=0 -DwarningAsError=true Scope.lean
"$LEAN" --trust=0 -DwarningAsError=true Mantel.lean
python3 replay.py
