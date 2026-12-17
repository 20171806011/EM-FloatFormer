#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set absolute paths to the built Mathlib and dependencies}"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
cleanup() {
  rm -f "$d/Records.lean" "$d/Records.olean" "$d/AXIOMS.txt"
  rmdir "$d"
}
trap cleanup EXIT
cp Records.lean "$d/"
(cd "$d"
 export LEAN_PATH=".:$LEAN_PATH"
 lean --trust=0 -DwarningAsError=true -o Records.olean Records.lean > AXIOMS.txt
 leanchecker Records)
cmp AXIOMS.txt "$d/AXIOMS.txt"
echo "Records: compilation and independent kernel replay passed."
