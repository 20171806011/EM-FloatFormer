#!/usr/bin/env bash
set -euo pipefail
dest="${1:?local directory; do not redistribute downloaded files}"
mkdir -p "$dest"
base='https://iis-people.ee.ethz.ch/~iisdatasets/iip/caez/wifi/csi_features/ofdm_domain_absolutes'
for w in 1 2; do
  u="$base/caez-wifi-office-week$w.npz"
  curl -fsSL --max-time 75 --max-filesize 100663296 -r 0-100663295 -D "$dest/prefix-$w.hdr" "$u" -o "$dest/prefix-$w"
  curl -fsSL --max-time 30 --max-filesize 2097152 -r -2097152 -D "$dest/meta-$w.hdr" "$u" -o "$dest/meta-$w"
done
