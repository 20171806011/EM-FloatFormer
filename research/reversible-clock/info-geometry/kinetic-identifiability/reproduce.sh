#!/usr/bin/env bash
set -euo pipefail
s="$(cd "$(dirname "$0")" && pwd)"
(cd "$s"; sha256sum -c SHA256SUMS)
d="$(mktemp -d)"; trap 'rm -rf "$d"' EXIT
python3 -B "$s/verify.py" >"$d/CPU.txt"
cmp "$d/CPU.txt" "$s/CPU.txt"
cp "$s/Kinetics.lean" "$d/"
(cd "$d"; lean --trust=0 -o Kinetics.olean Kinetics.lean >AXIOMS.txt; cmp AXIOMS.txt "$s/AXIOMS.txt"; LEAN_PATH=".:$LEAN_PATH" leanchecker Kinetics)
printf '%s\n' 'Exact CPU, axiom transcript and Lean kernel replay verified.'
