#!/usr/bin/env bash
set -euo pipefail
base='https://darus.uni-stuttgart.de/api/access/datafile'
for row in '51 68529 5865209484' '52 68574 6837229021' '53 68593 6412544992'; do
 read -r run id size <<<"$row"
 for q in 1 2 3; do
  a=$((size*q/4)); z=$((a+16777215))
  (curl -fsSL --retry 2 --max-time 60 --max-filesize 16777216 -r "$a-$z" -D "r$run-$q.h" "$base/$id" -o "r$run-$q.bin" &&
   grep -qi "^content-range: bytes $a-$z/$size" "r$run-$q.h") &
  pids+=("$!")
 done
done
for pid in "${pids[@]}"; do wait "$pid"; done
curl -fsSL --retry 2 --max-time 30 "$base/68616" -o spec.json
