#!/bin/sh
set -eu
cd "$(dirname "$0")"
RUN=$(mktemp -d)
trap 'rm -rf "$RUN"' EXIT
python3 -B bench.py fixture "$RUN"
COMMIT=$(python3 -B bench.py commit "$RUN/cal.json" "$RUN/blind.json" "$RUN/commit.json")
cat "$RUN/commit.json"
python3 -B bench.py audit "$RUN/blind.json" "$RUN/audit.json" "$RUN/commit.json" "$COMMIT"
