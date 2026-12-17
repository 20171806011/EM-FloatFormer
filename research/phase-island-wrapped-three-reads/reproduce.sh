#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" Wrap.lean
else
  lake env lean Wrap.lean
fi
python3 verify.py
