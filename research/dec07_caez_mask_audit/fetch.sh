#!/usr/bin/env bash
set -euo pipefail
dest="${1:?local directory, not shared or rehosted}"
mkdir -p "$dest"
base='https://iis-people.ee.ethz.ch/~iisdatasets/iip/caez/wifi/csi_features/ofdm_domain_absolutes'
for week in 1 2; do
    curl -fsSL --max-time 25 --max-filesize 2097152 -r -2097152 \
        -D "$dest/meta-$week.hdr" "$base/caez-wifi-office-week$week.npz" -o "$dest/meta-$week"
done
(cd "$dest"; sha256sum -c -) <<'SHAS'
feb10f7c2df0a505748853237597614570902dcf659b35c423119f2768c3ba7d  meta-1
1ebd4287fa3baefd6311c7f26b90d885cb5ed3af8c907f3b89e2ba245f01b6e7  meta-2
SHAS
