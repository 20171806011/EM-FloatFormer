#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN_BIN=${LEAN_BIN:-lean}
export LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}"
"$LEAN_BIN" -t 0 -o SafeTree.olean SafeTree.lean
"$LEAN_BIN" -t 0 -o XorBasis.olean XorBasis.lean
"$LEAN_BIN" --version
"$LEAN_BIN" -t 0 MatrixChain.lean
python3 candidate.py | cmp candidate.json -
