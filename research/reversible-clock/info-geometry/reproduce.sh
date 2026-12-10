#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
for part in action macroedge kinetic-identifiability two-state-control erasure-ledger resource-frontier quotient; do
  printf '\n=== %s ===\n' "$part"
  (cd "$part"; bash reproduce.sh)
done
