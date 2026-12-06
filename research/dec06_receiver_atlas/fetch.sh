#!/usr/bin/env bash
set -euo pipefail
dest="${1:?output directory}"
mkdir -p "$dest"
url=https://data.4tu.nl/file/48e1331b-91df-4e1a-906b-b0a0e9d16c74
curl -fsSL --max-time 30 --max-filesize 620000 "$url/1cc7f8b6-34f0-4dd0-8b85-d9cce253d2df" -o "$dest/single_scs_results.zip"
raw="$url/746f1fed-7727-4246-9f7c-299cfc64e9dd"
curl -fsSL --max-time 30 --max-filesize 300000 -D "$dest/front.headers" -r 0-275001 "$raw" -o "$dest/front"
curl -fsSL --max-time 30 --max-filesize 131072 -D "$dest/back.headers" -r -65536 "$raw" -o "$dest/back"
