#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true ErasureBridge.lean
python3 verify.py
