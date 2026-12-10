#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
(cd "$src"; sha256sum -c SHA256SUMS)
d="$(mktemp -d)"; trap 'rm -rf "$d"' EXIT
python3 -B "$src/verify.py" > "$d/CPU.txt"
cmp "$d/CPU.txt" "$src/CPU.txt"
cp "$src/Profiles.lean" "$d/"
(cd "$d"; lean --trust=0 -o Profiles.olean Profiles.lean > AXIOMS.txt; cmp AXIOMS.txt "$src/AXIOMS.txt"; LEAN_PATH=".:$LEAN_PATH" leanchecker Profiles)
printf '%s\n' 'Exact CPU, axiom transcript and Lean kernel replay verified.'
