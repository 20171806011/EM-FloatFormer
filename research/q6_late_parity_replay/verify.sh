#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
run=$(mktemp -d)
trap 'rm -rf "$run"' EXIT
prev=$(printenv LEAN_PATH || true)
export LEAN_PATH="$run"
if [[ -n "$prev" ]]; then export LEAN_PATH="$run:$prev"; fi
export PYTHONDONTWRITEBYTECODE=1
lean --version
echo 'mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
lean -DwarningAsError=true -o "$run/ParityCache.olean" ParityCache.lean
leanchecker -v ParityCache
python3 exact.py | diff -u EXACT.json -
echo 'independent exact code and LP check byte-matches'
sha256sum -c PREREAD_SCRIPTS.sha256
if (($#)); then
    python3 replay.py partition "$1" "$run/rv"
    python3 replay.py prepare "$run/rv/prefix/visible.json" "$run/rv/precommit.json" | diff -u PREREAD_PAYLOAD.sha256 -
    python3 replay.py score "$run/rv/prefix/visible.json" "$run/rv/precommit.json" \
      "$run/rv/scorer/sealed-suffix.json" "$run/rv/results.json" "$(cat PREREAD_PAYLOAD.sha256)"
    diff -u RESULTS.json "$run/rv/results.json"
    python3 test_isolation.py "$run/rv"
    echo 'RSS real and synthetic labels replay byte-matches'
fi
