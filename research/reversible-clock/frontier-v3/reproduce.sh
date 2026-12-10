#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
for part in scaling last-slot sqrt-capacity linear-cap finite-frontier erasure-staircase fixed-cap-erase; do
  printf '\n=== %s ===\n' "$part"
  (cd "$part"; bash reproduce.sh)
done
