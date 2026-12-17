#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dst="${1:-inputs}"; mkdir -p "$dst"
cd "$dst"
base='https://darus.uni-stuttgart.de/api/access/datafile/:persistentId?persistentId=doi:10.18419/DARUS-3831'
pids=()
for row in '31 12 2025009854' '32 13 2359973890' '33 14 9113856898' '34 15 5181967140'; do
 (read -r run id n <<<"$row"
  for k in $(seq 1 12); do
   a=$((n*k/13)); z=$((a+2097151)); f=$(printf 'dc%s-%02d' "$run" "$k")
   if [[ $(stat -c %s "$f.bin" 2>/dev/null || echo 0) == 2097152 ]] && grep -qi "^content-range: bytes $a-$z/$n" "$f.h"; then continue; fi
   curl -fsSL --retry 1 --max-time 25 --max-filesize 2097152 -r "$a-$z" -D "$f.h" "$base/$id" -o "$f.bin"
   grep -qi "^content-range: bytes $a-$z/$n" "$f.h"
  done) & pids+=("$!")
done
for i in "${pids[@]}"; do wait "$i"; done
