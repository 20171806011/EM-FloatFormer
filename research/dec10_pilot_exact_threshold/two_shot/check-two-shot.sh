#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -f "$t/lean" "$t/replay"; rmdir "$t"' EXIT
L=${LEAN:-lean}
"$L" --version > "$t/lean"
"$L" --trust=0 -DwarningAsError=true TwoShot.lean >> "$t/lean"
diff -u two-shot-lean.log "$t/lean"
python3 two_shot_replay.py > "$t/replay"
diff -u two-shot-replay.log "$t/replay"
cat "$t/lean" "$t/replay"
