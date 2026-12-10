#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 -B check.py > "$tmp/cpu"
cmp CPU.txt "$tmp/cpu"
cp EraseStair.lean "$tmp/"
(cd "$tmp"; lean --trust=0 -o EraseStair.olean EraseStair.lean > axioms; LEAN_PATH=".:$LEAN_PATH" leanchecker EraseStair)
cmp AXIOMS.txt "$tmp/axioms"
echo "CPU certificates, Lean axioms and leanchecker verified."

