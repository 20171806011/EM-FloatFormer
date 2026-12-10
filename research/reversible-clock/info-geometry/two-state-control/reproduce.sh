#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "$src"; sha256sum -c SHA256SUMS
tmp="$(mktemp -d)"; trap 'rm -rf -- "$tmp"' EXIT
python3 -B check.py > "$tmp/cpu"; cmp CPU.txt "$tmp/cpu"
cp BitGeometry.lean "$tmp/"
cd "$tmp"; lean --trust=0 -o BitGeometry.olean BitGeometry.lean > axioms
cmp "$src/AXIOMS.txt" axioms
LEAN_PATH=".:$LEAN_PATH" leanchecker BitGeometry
