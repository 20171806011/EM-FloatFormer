#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" SeedSupport.lean
else
  lake env lean SeedSupport.lean
fi
python3 verify.py
