#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 -B check.py > "$tmp/cpu"
cmp CPU.txt "$tmp/cpu"
cp InfoReset.lean "$tmp/"
(cd "$tmp"; lean --trust=0 -o InfoReset.olean InfoReset.lean > axioms; LEAN_PATH=".:$LEAN_PATH" leanchecker InfoReset)
cmp AXIOMS.txt "$tmp/axioms"
echo "Exact CPU ledgers, Lean axioms and leanchecker verified."

