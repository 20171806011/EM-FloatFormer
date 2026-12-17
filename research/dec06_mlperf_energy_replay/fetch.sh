#!/usr/bin/env bash
set -euo pipefail
base='https://raw.githubusercontent.com/mlcommons/inference_results_v5.1/5ea4f62ef62536e6bf4d78a9b440fb9035ddfb4a/closed/Lenovo/results/SR680a_V3_B200SXMx8_TRT'
pids=()
for q in 99 99.9; do
 for s in Offline Server; do
  for p in performance/run_1/spl.txt performance/run_1/mlperf_log_summary.txt performance/run_1/mlperf_log_detail.txt accuracy/accuracy.txt; do
    local_name="$q-$s-${p##*/}"
    (curl -fsSL --retry 1 --max-time 40 --max-filesize 18000000 "$base/llama2-70b-$q/$s/$p" -o "$local_name") &
    pids+=("$!")
  done
 done
done
for i in "${pids[@]}"; do wait "$i"; done
curl -fsSL --retry 1 --max-time 20 'https://raw.githubusercontent.com/mlcommons/inference_results_v5.1/5ea4f62ef62536e6bf4d78a9b440fb9035ddfb4a/closed/Lenovo/systems/SR680a_V3_B200SXMx8_TRT.json' -o system.json
