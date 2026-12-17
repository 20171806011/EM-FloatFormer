#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p source
while IFS=$'\t' read -r localpath rev path; do
  [[ "$localpath" != \#* ]] || continue
  curl -fsSL --max-time 30 --retry 1 \
    "https://raw.githubusercontent.com/20171806011/EM-FloatFormer/$rev/$path" -o "$localpath"
done < sources.tsv
sha256sum -c source.sha256
