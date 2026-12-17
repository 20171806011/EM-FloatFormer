#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" Audit.lean
else
  lake env lean Audit.lean
fi
python3 verify.py
