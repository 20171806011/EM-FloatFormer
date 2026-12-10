#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
python3 -B verify.py | cmp - CPU.txt
cp Geometry.lean "$t"/
(cd "$t"; lean --trust=0 -o Geometry.olean Geometry.lean > AXIOMS.txt)
cmp "$t"/AXIOMS.txt AXIOMS.txt
(cd "$t"; LEAN_PATH=".:$LEAN_PATH" leanchecker Geometry)
