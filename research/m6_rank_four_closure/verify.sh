#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_DIR:?Set MATHLIB_DIR to built mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842; put Lean 4.36.0 on PATH}"
mathlib=$(cd "$MATHLIB_DIR" && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$mathlib" rev-parse HEAD)" = "$pin"
lean --version | grep -F 'version 4.36.0'
echo "mathlib $pin"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 -B census.py --lean-data | cmp - Packed.lean
python3 -B census.py | cmp - census.json
echo 'CPU canonical certificate, full hit census and example tables match'
mp=$(cd "$mathlib" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export LEAN_PATH="$tmp:$mp"
for m in Packed Leaf Census Four; do
    echo "building $m"
    lean -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean"
    leanchecker -v "$m"
done
echo 'checked four modules, nineteen printed mathematical declarations'

