#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_DIR:?Set to a built pinned mathlib checkout and put Lean 4.36.0 on PATH}"
lib=$(cd "$MATHLIB_DIR" && pwd)
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$lib" rev-parse HEAD)" = "$pin"
lean --version | grep -F 'version 4.36.0'
echo "mathlib $pin"
python3 -B census.py | cmp - result.json
echo 'exact two- and three-task contingency replay and full selected-log fixtures match'
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
p=$(cd "$lib" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export LEAN_PATH="$t:$p"
lean -DwarningAsError=true -o "$t/Harm.olean" Harm.lean
leanchecker -v Harm
echo 'eleven audited mathematical declarations'

