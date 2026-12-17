#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
cp SideInfo.lean "$tmp"
python3 -B verify.py | cmp - CPU.txt
(cd "$tmp"; lean --trust=0 -o SideInfo.olean SideInfo.lean > AXIOMS.txt)
cmp AXIOMS.txt "$tmp"/AXIOMS.txt
(cd "$tmp"; LEAN_PATH=".:$LEAN_PATH" leanchecker SideInfo)
