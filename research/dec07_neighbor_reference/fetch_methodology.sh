#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dest="${1:?directory for public archives}"
mkdir -p "$dest"
dest="$(realpath "$dest")"
origin=https://data.4tu.nl/file/48e1331b-91df-4e1a-906b-b0a0e9d16c74
curl -fsSL --retry 3 --max-time 90 --max-filesize 10000000 "$origin/8bc92a10-dca9-45c4-aedf-55da0bdb020e" -o "$dest/methodology.zip"
(cd "$dest"; sha256sum -c -) < input.sha256
