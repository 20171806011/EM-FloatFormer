#!/bin/sh
# Run inside this directory, with sufficient scratch space; do not give this script real data.
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
sha256sum -c FREEZE.sha256
work=$(mktemp -d)
printf 'New temporary synthetic output: %s\n' "$work"
p=python3
stamp=a84e5e45f11083fb2b5ad40b8671eb490dc578d2c3fc3226f7623b1c5f7cb19b
$p -B checks.py > "$work/checks.json"
cmp expected/checks.json "$work/checks.json"
$p -B challenge.py create "$work/journal" > "$work/seals.json"
cmp expected/seals.json "$work/seals.json"
$p -B challenge.py measure "$work/journal" > "$work/scored.json"
cmp expected/scored.json "$work/scored.json"
$p -B challenge.py reveal "$work/journal" --receipt "$stamp" > "$work/journal/summary.json"
cmp expected/summary.json "$work/journal/summary.json"
for f in expected/set*.score.json expected/labels.json; do
    cmp "$f" "$work/journal/$(basename "$f")"
done
$p -B recount.py "$work/journal" "$stamp" > "$work/recount.json"
cmp expected/recount.json "$work/recount.json"
$p -B guard.py "$work/journal" --receipt "$stamp" > "$work/negative.json"
cmp expected/negative.json "$work/negative.json"
$p -B score.py "$work/journal/set02" --seal 22a830acbc732d8e8747a4f58986b7cdbf4bfd1712e1ceb83a0743f6151dddf5 > "$work/cli.json"
cmp expected/set02.score.json "$work/cli.json"
rc=0
$p -B score.py "$work/journal/set02" --seal invalid > "$work/cli-negative.json" || rc=$?
test "$rc" -eq 2
cmp expected/cli-negative.json "$work/cli-negative.json"
printf 'Exact replay: 6/6 synthetic scenarios, independent recount, 38/38 structural rejections, CLI checks. No physical verdict.\n'
