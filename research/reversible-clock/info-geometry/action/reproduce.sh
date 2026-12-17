#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf -- "$d"' EXIT
cp Action.lean "$d"
python3 -B verify.py | cmp - CPU.txt
(cd "$d"; lean --trust=0 -o Action.olean Action.lean > AXIOMS.txt)
cmp AXIOMS.txt "$d"/AXIOMS.txt
(cd "$d"; LEAN_PATH=".:$LEAN_PATH" leanchecker Action)
