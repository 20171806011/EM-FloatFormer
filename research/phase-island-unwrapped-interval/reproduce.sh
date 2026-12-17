#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" Interval.lean
else
  lake env lean Interval.lean
fi
python3 verify.py
