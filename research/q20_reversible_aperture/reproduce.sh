#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${PHYSICAL_REF:?Set PHYSICAL_REF to the unmodified pinned Q20 physical.py}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
python3 -B verify_aperture.py --physical "$PHYSICAL_REF" > "$out/CPU.json"
cmp CPU.json "$out/CPU.json"
lean --version
lean --trust=0 -DwarningAsError=true -o "$out/Aperture.olean" Aperture.lean > "$out/AXIOMS.txt"
cmp AXIOMS.txt "$out/AXIOMS.txt"
LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}" leanchecker -v Aperture
echo 'Pinned Q20 exact wire, reversible register accounting, and Lean kernel replay passed.'
