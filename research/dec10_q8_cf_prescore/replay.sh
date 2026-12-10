#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c protocol.sha256 >&2
if [ "${1:-}" != "" ]; then
  mkdir -p "$1"
  run=$(CDPATH= cd -- "$1" && pwd)
else
  run=$(mktemp -d)
  trap 'rm -rf "$run"' EXIT
fi
PYTHONDONTWRITEBYTECODE=1; export PYTHONDONTWRITEBYTECODE
python3 extract.py blind "$run" >&2
commit=$(python3 predict.py "$run")
printf 'FORECAST_COMMIT %s\n' "$commit" >&2
python3 extract.py candidates "$run" --commit "$commit" >&2
python3 extract.py truth "$run" --commit "$commit" >&2
python3 score.py "$run" --commit "$commit"
