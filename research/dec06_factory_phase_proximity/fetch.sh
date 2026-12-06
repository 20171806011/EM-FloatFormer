#!/usr/bin/env bash
set -euo pipefail
dest="${1:-inputs}"
mkdir -p "$dest/cal"
cd "$dest"
base=https://darus.uni-stuttgart.de/api/access/datafile
cal=https://dichasus.github.io/datasets/data/dichasus-adxx
for row in 'ad10 664452' 'ad11 664453' 'ad12 664454' 'ad13 664455' 'ad21 664462' 'ad23 664464' 'ad27 664468'; do
 (read -r run id <<< "$row"
  curl -fsSL --max-time 25 --max-filesize 32 -r 0-31 -D "$run.head" "$base/$id" -o "$run.first"
  size=$(tr -d '\r' < "$run.head"| sed -nE 's@^[Cc]ontent-[Rr]ange: bytes 0-31/([0-9]+)$@\1@p')
  test -n "$size"
  for q in $(seq 1 16); do
    a=$((size*q/17)); z=$((a+2097151)); f=$(printf '%s-%02d' "$run" "$q")
    if [[ $(stat -c %s "$f.bin" 2>/dev/null || echo 0) == 2097152 ]] && grep -qi "^content-range: bytes $a-$z/$size" "$f.h"; then continue; fi
    curl -fsSL --retry 2 --max-time 30 --max-filesize 2097152 -r "$a-$z" -D "$f.h" "$base/$id" -o "$f.bin"
    grep -qi "^content-range: bytes $a-$z/$size" "$f.h"
  done
  curl -fsSL --max-time 25 --retry 2 "$cal/reftx-offsets-dichasus-$run.json" -o "cal/$run.json"
 ) &
 pids+=("$!")
 if (( ${#pids[@]} == 3 )); then
   for p in "${pids[@]}"; do wait "$p"; done
   pids=()
 fi
done
for p in "${pids[@]}"; do wait "$p"; done
