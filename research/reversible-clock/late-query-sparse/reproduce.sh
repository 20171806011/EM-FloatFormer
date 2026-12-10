#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" Rare.lean
else
  lake env lean Rare.lean
fi
python3 verify.py
