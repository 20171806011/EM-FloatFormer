#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p source
pids=()
while IFS=$'\t' read -r fn rev path; do
  curl -fsSL --max-time 30 --retry 1 --max-filesize 200000 \
    "https://raw.githubusercontent.com/20171806011/EM-FloatFormer/$rev/$path" -o "source/$fn" &
  pids+=("$!")
done < sources.tsv
for pid in "${pids[@]}"; do wait "$pid"; done
if [[ -f source.sha256 ]]; then sha256sum -c source.sha256; fi
