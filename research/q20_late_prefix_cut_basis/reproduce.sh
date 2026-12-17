#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
: "${PHYSICAL_REF:?point this at the frozen physical.py next to its SOURCE_MANIFEST.json}"
export PHYSICAL_REF="$(realpath "$PHYSICAL_REF")"
cd "$src"
sha256sum -c SHA256SUMS
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
PYTHONDONTWRITEBYTECODE=1 python3 verify.py > "$tmp/CPU.json"
cmp CPU.json "$tmp/CPU.json"
cp CutBasis.lean "$tmp/"
(
  cd "$tmp"
  lean --trust=0 -o CutBasis.olean CutBasis.lean > AXIOMS.txt
  cmp "$src/AXIOMS.txt" AXIOMS.txt
  LEAN_PATH=".:$LEAN_PATH" leanchecker CutBasis
)
printf '%s\n' 'CPU, Lean axioms and leanchecker verified.'
