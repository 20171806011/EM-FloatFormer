#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
run="$(mktemp -d)"
trap 'rm -rf "$run"' EXIT
lean --version
bash upper/check-depth.sh > "$run/upper"
lean --trust=0 -DwarningAsError=true lower/PilotRoundTradeoff.lean > "$run/lower"
cmp lower/loop-audit.log "$run/lower"
python3 lower/verify_round_tradeoff.py > "$run/lower-replay"
cmp lower/loop-replay.tsv "$run/lower-replay"
python3 verify_rank_budget.py > "$run/rank"
cmp rank-budget.tsv "$run/rank"
python3 verify_chain_cube.py > "$run/chain"
cmp chain-cube.tsv "$run/chain"
sha256sum -c SHA256SUMS.txt
