#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -B audit.py | cmp - result.json
lean --version
lean --trust=0 -DwarningAsError=true -o "$t/Scope.olean" Scope.lean | cmp - LEAN_CHECK.txt
LEAN_PATH="$t${LEAN_PATH:+:$LEAN_PATH}" leanchecker -v Scope
echo "Exact path audit, energy signs, 9 kernel declarations and leanchecker passed."
