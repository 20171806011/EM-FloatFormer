#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d="$(mktemp -d)"
trap 'rm -rf -- "$d"' EXIT
sha256sum -c SHA256SUMS
python3 -B cpu.py | cmp - CPU.txt
cp Metric.lean "$d/"
(cd "$d"; lean --trust=0 -o Metric.olean Metric.lean > axioms.txt; LEAN_PATH=".:$LEAN_PATH" leanchecker Metric)
cmp "$d/axioms.txt" AXIOMS.txt
