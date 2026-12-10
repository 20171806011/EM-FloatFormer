#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
echo 'mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
lean -DwarningAsError=true -o "$out/TernaryCertificate.olean" TernaryCertificate.lean
leanchecker -v TernaryCertificate
