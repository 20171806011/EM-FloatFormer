#!/bin/sh
set -eu
cd "$(dirname "$0")"
r=$(mktemp -d)
trap 'rm -rf "$r"' EXIT
for xi in 0 1/8; do
  for profile in rare_loud spread_soft; do
    w="$r/$xi/$profile"
    python3 -B audit.py fixture "$w" --profile="$profile" --xi="$xi"
    commit=$(python3 -B audit.py commit "$w/plan.json" "$w/blind.json" "$w/commit.json")
    cat "$w/commit.json"
    python3 -B audit.py adjudicate "$w/plan.json" "$w/blind.json" "$w/commit.json" "$w/sealed.json" "$commit"
  done
done
