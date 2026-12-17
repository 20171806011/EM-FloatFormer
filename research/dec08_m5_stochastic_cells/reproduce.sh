#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
{
  "${LEAN:-lean}" --version
  "${LEAN:-lean}" --trust=0 -DwarningAsError=true Obstruction.lean
  python3 check.py
} > "$tmp"
diff -u evidence.txt "$tmp"
cat "$tmp"
