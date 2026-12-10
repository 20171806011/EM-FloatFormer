#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_DIR:?Specify a built pinned mathlib checkout and use Lean 4.36.0}"
lib=$(cd "$MATHLIB_DIR" && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$lib" rev-parse HEAD)" = "$pin"
lean --version | grep -F 'version 4.36.0'
echo "mathlib $pin"
python3 -B census.py | cmp - census.json
echo 'signed unequal-gain grid, strict upper schedules and setup ledger reproduce'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mp=$(cd "$lib" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export LEAN_PATH="$tmp:$mp"
lean -DwarningAsError=true -o "$tmp/FixedPilot.olean" FixedPilot.lean
leanchecker -v FixedPilot
echo 'thirteen audited mathematical declarations'

