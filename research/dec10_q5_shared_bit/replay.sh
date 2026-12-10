#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c protocol.sha256 >&2
if [ "$#" -gt 0 ]; then
  mkdir -p "$1"; run=$(CDPATH= cd -- "$1" && pwd)
else
  run=$(mktemp -d); trap 'rm -rf "$run"' EXIT
fi
python3 -B prepare.py "$run" >&2
seal=$(python3 -B encode.py "$run")
printf 'FROZEN %s\n' "$seal" >&2
python3 -B truth.py "$run" --seal "$seal" >&2
python3 -B score.py "$run" --seal "$seal"
