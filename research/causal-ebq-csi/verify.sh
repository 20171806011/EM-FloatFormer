#!/usr/bin/env bash
set -euo pipefail
umask 077
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 LC_ALL=C
if [ "$#" -ne 1 ]; then echo 'usage: bash verify.sh /path/to/subset' >&2; exit 2; fi
data="$(cd -- "$1" && pwd -P)"
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256 ORIGINAL.sha256 ORDER.sha256
python3 -I -B check.py
tmp="$(mktemp -d)"
trap 'rm -f "$tmp/out" "$tmp/err"; rmdir "$tmp"' EXIT
rc=0
python3 -I -B run.py "$data" > "$tmp/out" 2> "$tmp/err" || rc=$?
test "$rc" = 1 && test ! -s "$tmp/out" || { echo "wrong primary outcome"; exit 1; }
test "$(tail -1 "$tmp/err")" = 'ValueError: clock'
echo 'Reproduced original stop: exit 1, no primary score, ValueError: clock'
python3 -I -B diagnose.py "$data" | cmp - expected.json
python3 -I -B order.py "$data" | cmp - expected-shifted.json
python3 -I -B support.py "$data" | cmp - expected-support.json
echo 'Both diagnostics and conditional support certificate reproduced. NO_GO_REFERENCE unchanged.'

