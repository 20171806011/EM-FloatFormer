#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$dir"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B fixture.py "$tmp/fixture"
mkdir "$tmp/allowed_delivery"
for f in wire.json delivery.json frozen.json; do
    cp "$tmp/fixture/$f" "$tmp/allowed_delivery/$f"
done
python3 -B run.py "$tmp/allowed_delivery" "$tmp/prescore"
run_grade() {
    python3 -B grade.py "$tmp/fixture" "$tmp/prescore"
}
run_grade > "$tmp/result"
# The same JSON after an uncommitted whitespace change must fail inspection.
for f in fixture/sealed_truth.json prescore/scoped.jsonl; do
    cp "$tmp/$f" "$tmp/original"
    printf ' ' >> "$tmp/$f"
    if run_grade > "$tmp/unwanted_score" 2> "$tmp/guard_error"; then
        echo "changed committed file was accepted: $f" >&2
        exit 1
    fi
    grep -q 'AssertionError' "$tmp/guard_error"
    mv "$tmp/original" "$tmp/$f"
done
cat "$tmp/result"
