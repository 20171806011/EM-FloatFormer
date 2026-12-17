#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
sha256sum -c SHA256SUMS
python3 verify.py > "$t/check.json"
cmp check.json "$t/check.json"
for module in JointStream JointCover ThreeTicks; do
  lean --trust=0 -DwarningAsError=true -o "$t/$module.olean" "$module.lean" >> "$t/LEAN.txt"
  (cd "$t"; LEAN_PATH=".:$LEAN_PATH" leanchecker "$module")
done
cmp LEAN.txt "$t/LEAN.txt"
echo "Exact rational tests, recorded axioms and all B modules passed."
