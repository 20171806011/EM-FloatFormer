#!/usr/bin/env bash
set -euo pipefail
dest="${1:?local directory on a filesystem with 1.4 GB free; no redistribution}"
mkdir -p "$dest"
base='https://iis-people.ee.ethz.ch/~iisdatasets/iip/caez/wifi/csi_features/ofdm_domain_absolutes'
for w in 1 2; do
  if [[ $w == 1 ]]; then n=335544320; else n=471859200; fi
  u="$base/caez-wifi-office-week$w.npz"
  curl -fsSL --max-time 150 --max-filesize "$n" -r "0-$((n-1))" -D "$dest/prefix-$w.hdr" "$u" -o "$dest/prefix-$w"
  curl -fsSL --max-time 30 --max-filesize 2097152 -r -2097152 -D "$dest/meta-$w.hdr" "$u" -o "$dest/meta-$w"
done
u="$base/caez-wifi-office-week2.npz"
curl -fsSL --max-time 150 --max-filesize 262144000 -r 471859200-734003199 -D "$dest/extension-2.hdr" "$u" -o "$dest/extension-2"
curl -fsSL --max-time 150 --max-filesize 262144000 -r 734003200-996147199 -D "$dest/extension-last.hdr" "$u" -o "$dest/extension-last"
curl -fsSL --max-time 35 --max-filesize 12000000 -r 5030915874-5041586955 -D "$dest/time-2.hdr" "$u" -o "$dest/time-2"
