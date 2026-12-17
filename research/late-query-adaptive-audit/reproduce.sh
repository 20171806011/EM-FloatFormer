#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" Adaptive.lean
else
  lake env lean Adaptive.lean
fi
python3 verify.py
