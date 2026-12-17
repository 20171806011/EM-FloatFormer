#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
if [[ -n "${LEAN_BIN:-}" ]]; then
  "$LEAN_BIN" SelectorOrder.lean
else
  lake env lean SelectorOrder.lean
fi
python3 verify.py
