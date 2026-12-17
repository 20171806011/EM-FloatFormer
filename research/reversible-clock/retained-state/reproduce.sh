#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
for part in late-targets sealed-portals; do
  printf '\n=== %s ===\n' "$part"
  (cd "$part"; bash reproduce.sh)
done
