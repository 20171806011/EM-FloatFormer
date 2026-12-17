#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean --version
LEAN_PATH="$out" lean -DwarningAsError=true -o "$out/TagLedger.olean" TagLedger.lean
LEAN_PATH="$out" leanchecker -v TagLedger
