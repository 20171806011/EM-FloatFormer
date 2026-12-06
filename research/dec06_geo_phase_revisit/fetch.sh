#!/usr/bin/env bash
set -euo pipefail
dest="${1:-inputs}"
mkdir -p "$dest"
cd "$dest"
base='https://darus.uni-stuttgart.de/api/access/datafile'
for row in '51 68529 5865209484' '52 68574 6837229021' '53 68593 6412544992' '54 68594 5750174478' '55 68595 6148332170' '56 68614 5832117222' '57 68615 5822924927'; do
 read -r run id size <<<"$row"
 pids=()
 for q in 1 2 3; do
  a=$((size*q/4)); z=$((a+16777215))
  (curl -fsSL --retry 2 --max-time 60 --max-filesize 16777216 -r "$a-$z" -D "r$run-$q.h" "$base/$id" -o "r$run-$q.bin" &&
   grep -qi "^content-range: bytes $a-$z/$size" "r$run-$q.h") &
  pids+=("$!")
 done
 for pid in "${pids[@]}"; do wait "$pid"; done
done
curl -fsSL --retry 2 --max-time 30 "$base/68616" -o spec.json
