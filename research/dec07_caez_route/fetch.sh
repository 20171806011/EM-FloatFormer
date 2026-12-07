#!/usr/bin/env bash
set -euo pipefail
dest="${1:?local directory; no raw redistribution}"
mkdir -p "$dest"
base='https://iis-people.ee.ethz.ch/~iisdatasets/iip/caez/wifi/csi_features/ofdm_domain_absolutes'
for w in 1 2; do
  if [[ $w == 1 ]]; then n=335544320; else n=471859200; fi
  u="$base/caez-wifi-office-week$w.npz"
  curl -fsSL --max-time 150 --max-filesize "$n" -r "0-$((n-1))" -D "$dest/prefix-$w.hdr" "$u" -o "$dest/prefix-$w"
  curl -fsSL --max-time 30 --max-filesize 2097152 -r -2097152 -D "$dest/meta-$w.hdr" "$u" -o "$dest/meta-$w"
done
curl -fsSL --max-time 120 --max-filesize 262144000 -r 471859200-734003199 -D "$dest/extension-2.hdr" "$base/caez-wifi-office-week2.npz" -o "$dest/extension-2"
