#!/usr/bin/env bash
set -euo pipefail
dest="${1:?local directory; no data redistribution}"
mkdir -p "$dest"
base='https://iis-people.ee.ethz.ch/~iisdatasets/iip/caez/wifi/csi_features/ofdm_domain_absolutes'
for w in 1 2; do
  if [[ $w == 1 ]]; then range=3995335595-4006070318; else range=5030915874-5041586955; fi
  u="$base/caez-wifi-office-week$w.npz"
  curl -fsSL --max-time 35 --max-filesize 12000000 -r "$range" -D "$dest/time-$w.hdr" "$u" -o "$dest/time-$w"
  curl -fsSL --max-time 30 --max-filesize 2097152 -r -2097152 -D "$dest/meta-$w.hdr" "$u" -o "$dest/meta-$w"
done
