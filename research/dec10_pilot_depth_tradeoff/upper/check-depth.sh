#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -f "$t/lean" "$t/replay"; rmdir "$t"' EXIT
L=${LEAN:-lean}
"$L" --version > "$t/lean"
"$L" --trust=0 -DwarningAsError=true DepthBonus.lean >> "$t/lean"
diff -u depth-lean.log "$t/lean"
python3 depth_replay.py > "$t/replay"
diff -u depth-replay.log "$t/replay"
cat "$t/lean" "$t/replay"
