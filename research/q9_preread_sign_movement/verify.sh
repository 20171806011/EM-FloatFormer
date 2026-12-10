#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
archive=${1:-"$out/movement.zip"}
if [ "$#" -eq 0 ]; then python3 -B experiment.py fetch "$archive"; fi
python3 -B experiment.py partition "$archive" "$out/split"
# No scorer path or source archive is supplied to any chooser.
for group in 3 1 2; do
  python3 -B experiment.py prepare "$out/split/held$group/chooser" "$out/commit$group" > "$out/receipt$group.json"
done
python3 -B - "$out" <<'PY'
from pathlib import Path
import sys,json
o=Path(sys.argv[1]); records=[json.loads((o/f"receipt{g}.json").read_text()) for g in [3,1,2]]
(o/"REGISTERED.json").write_text(json.dumps(records,sort_keys=True,indent=2)+"\n")
PY
cmp "$out/REGISTERED.json" REGISTERED.json
# Opening held suffixes requires the registered digest of the existing commitments.
for group in 3 1 2; do
  h=$(python3 -c "import json; print(json.load(open('$out/receipt$group.json'))['commit_sha256'])")
  python3 -B experiment.py score "$out/split/held$group/chooser/prefix.json" "$out/split/held$group/scorer/offered-hidden.json" "$out/commit$group" "$h" > "$out/score$group.json"
done
python3 -B summary.py "$out" | cmp - RESULTS.json
echo 'PASS: all three commitments and held scores reproduced.'
