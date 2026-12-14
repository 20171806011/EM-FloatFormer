#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d)
trap 'rm -f "$B"/Calibration.{olean,olean.private,olean.server,ir}; rmdir "$B"' EXIT
export LEAN_PATH=$B
lean --version
lean -j2 --trust=0 -DwarningAsError=true --root=src -o "$B"/Calibration.olean src/Calibration.lean
leanchecker -v Calibration
leanchecker --fresh -v Calibration
printf '%s\n' 'PASS: Calibration.lean, 7 arithmetic statements including controls.'

