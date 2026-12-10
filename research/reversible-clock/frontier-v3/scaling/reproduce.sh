#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf -- "$d"' EXIT
cp Scaling.lean "$d"
python3 -B check_scale.py | cmp - CPU.txt
python3 -B check_precedent.py | cmp - PRECEDENT_CPU.txt
(cd "$d"; lean --trust=0 -o Scaling.olean Scaling.lean > AXIOMS.txt)
cmp AXIOMS.txt "$d"/AXIOMS.txt
(cd "$d"; LEAN_PATH=".:$LEAN_PATH" leanchecker Scaling)
