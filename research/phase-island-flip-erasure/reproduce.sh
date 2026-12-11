#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" Cuts.lean
else
  lake env lean Cuts.lean
fi
python3 verify.py
