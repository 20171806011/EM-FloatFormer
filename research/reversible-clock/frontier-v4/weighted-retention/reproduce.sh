#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf -- "$d"' EXIT
python3 -B verify.py | cmp - CPU.txt
cp Weighted.lean "$d"
(cd "$d"; lean --trust=0 -o Weighted.olean Weighted.lean > AXIOMS.txt)
cmp AXIOMS.txt "$d"/AXIOMS.txt
(cd "$d"; LEAN_PATH=".:$LEAN_PATH" leanchecker Weighted)
