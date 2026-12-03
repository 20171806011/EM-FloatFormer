#!/usr/bin/env bash
# Rehydrate just the public Stage 9A source files consumed by routing_data.py.
set -euo pipefail
root=${1:?data-cache destination required}
mkdir -p "$root"/{ofdm,pluto,cttc/work/{data,sources}}
get() { curl --fail --show-error --silent --location --retry 4 --retry-all-errors "$@"; }
echo 'Downloading OFDM grid'
get https://raw.githubusercontent.com/rikluost/sdr_ofdm_dataset_v1/6f9821d6390d212884fea3d6621267ebe70c7246/ofdm_valset_4_8_sdr.pth -o "$root/ofdm/ofdm_valset_4_8_sdr.pth"
echo 'Downloading Pluto recording'
get https://data.mendeley.com/public-files/datasets/k72b4pnc5g/files/b494a472-ab2e-4d39-99ca-86866b76f159/file_downloaded -o "$root/pluto/QPSKlink.mat"
for fold in sources f{2450,433,708}_snr{0,10,20}_QPSK; do
    echo "Downloading and extracting $fold"
    if [[ $fold == sources ]]; then
        basename=source_QPSK.dat
        destination="$root/cttc/work/sources"
    else
        basename=file_2.dat
        destination="$root/cttc/work/data/$fold"
    fi
    mkdir -p "$destination"
    archive="$root/$fold.tar.gz"
    get "https://zenodo.org/records/4895133/files/$fold.tar.gz?download=1" -o "$archive"
    member=$(tar -tzf "$archive" | awk -F/ -v name="$basename" '$NF==name{print}')
    [[ -n "$member" && "$member" != *$'\n'* ]]
    tar -xOzf "$archive" "$member" > "$destination/$basename"
    rm "$archive"
done
