#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
# Re-run in a directory with trusted Lean 4.36.0 and the matching mathlib build
# available on PATH / LEAN_PATH (or invoke inside the corresponding lake env).
python3 -B verify.py > "$tmp/EXACT.txt"
python3 -B probes.py > "$tmp/PROBES.txt"
cmp EXACT.txt "$tmp/EXACT.txt"
cmp PROBES.txt "$tmp/PROBES.txt"
for row in "SealedAlignment LEAN.txt REPLAY.txt" "ProbeRun PROBE_LEAN.txt PROBE_REPLAY.txt"; do
  read -r mod ax re <<< "$row"
  lean --trust=0 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$ax"
  LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" leanchecker -v "$mod" > "$tmp/$re" 2>&1
  cmp "$ax" "$tmp/$ax"
  cmp "$re" "$tmp/$re"
done
sha256sum -c SHA256SUMS

