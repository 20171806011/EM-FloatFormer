#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the built pinned mathlib checkout and put Lean 4.36 on PATH}"
lib=$(cd "$MATHLIB_DIR" && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$lib" rev-parse HEAD)" = "$pin"
lean --version | grep -F 'version 4.36.0'
echo "mathlib $pin"
python3 -B census.py | cmp - census.json
echo 'independent CPU label, local pass, false-global, and zero-root checks match'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mp=$(cd "$lib" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export LEAN_PATH="$tmp:$mp"
for m in Root Witness; do
    echo "building $m"
    lean -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean"
    leanchecker -v "$m"
done
echo 'two modules, fifteen audited declarations'

