#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf -- "$d"' EXIT
sha256sum -c SHA256SUMS
python3 -B check.py | cmp - CPU.txt
cp Portal.lean "$d/"
(cd "$d"; lean --trust=0 -o Portal.olean Portal.lean > axioms.txt; LEAN_PATH=".:$LEAN_PATH" leanchecker Portal)
cmp "$d/axioms.txt" AXIOMS.txt
