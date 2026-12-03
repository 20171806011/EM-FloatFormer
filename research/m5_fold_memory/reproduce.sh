#!/usr/bin/env bash
set -euo pipefail
# Re-run this branch's latest cloud audit on its original commit.
repo=20171806011/EM-FloatFormer
branch=research/dec03-m5-closure
read -r id status < <(gh run list -R "$repo" -b "$branch" -L 1 \
  --json databaseId,status --jq '.[0] | [.databaseId,.status] | @tsv')
if [[ "$status" == completed ]]; then
  gh run rerun "$id" -R "$repo"
fi
exec gh run watch "$id" -R "$repo" --exit-status
