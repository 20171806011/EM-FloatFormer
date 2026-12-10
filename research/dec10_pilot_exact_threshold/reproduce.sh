#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
run="$(mktemp -d)"
trap 'rm -rf "$run"' EXIT
lean --version
for pair in 'Optimization.lean optimization-axioms.txt' 'Termination.lean termination-axioms.txt' 'threshold/Threshold.lean threshold/audit.log'; do
  read -r input expected <<<"$pair"
  lean --trust=0 -DwarningAsError=true "$input" > "$run/stdout"
  cmp "$expected" "$run/stdout"
done
lean --version > "$run/stdout"
lean --trust=0 -DwarningAsError=true two_shot/TwoShot.lean >> "$run/stdout"
cmp two_shot/two-shot-lean.log "$run/stdout"
for pair in 'verify_budget.py budget.tsv' 'threshold/verify_threshold.py threshold/threshold_replay.tsv' 'two_shot/two_shot_replay.py two_shot/two-shot-replay.log'; do
  read -r input expected <<<"$pair"
  python3 "$input" > "$run/stdout"
  cmp "$expected" "$run/stdout"
done
sha256sum -c SHA256SUMS.txt
