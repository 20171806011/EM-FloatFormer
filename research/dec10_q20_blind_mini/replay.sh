#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c protocol.sha256 >&2
if [ "$#" -gt 0 ]; then
  mkdir -p "$1"; run=$(CDPATH= cd -- "$1" && pwd)
else
  run=$(mktemp -d); trap 'rm -rf "$run"' EXIT
fi
python3 -B stage.py prepare "$run" >&2
python3 -B stage.py encode "$run" >&2
python3 -B stage.py first "$run" >&2
pre=$(sha256sum "$run/first.json" | cut -d' ' -f1)
python3 -B stage.py broker "$run" --seal "$pre" >&2
python3 -B stage.py finish "$run" >&2
fin=$(sha256sum "$run/final.json" | cut -d' ' -f1)
python3 -B stage.py judge "$run" --seal "$fin" >&2
python3 -B grade.py "$run"
