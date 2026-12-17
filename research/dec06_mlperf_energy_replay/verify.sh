#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
data=$(realpath "${1:?Usage: verify.sh DATA_DIR}")
(cd "$data"; sha256sum -c "$here/inputs.sha256")
tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT
python3 "$here/audit.py" "$data" > "$tmp"
diff -u "$here/results.json" "$tmp"
