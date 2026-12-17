#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
raw="$(realpath "$1")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 replay.py develop "$raw" "$out/model.json"
cmp MODEL.json "$out/model.json"
python3 replay.py prepare "$raw" "$out/model.json" "$out/old.json" "$out/vault.json"
python3 replay.py commit "$out/model.json" "$out/old.json" "$out/commit.json"
(
  cd "$out"
  sha256sum --check <<'LOCK'
046d20437ac73c6d2d29e22f5ee833db21daa1bd420915a0dd7ad490a0dfa821  model.json
fd104f459f94c41019ba27d29d4f2384cf8ada933a4511246e31b4c3bd50e7a3  old.json
db2251d61d52b0ca428841b71f5e23e6908eff599b2d13597c64da96eb676d2d  commit.json
LOCK
)
python3 replay.py score "$raw" "$out/model.json" "$out/old.json" "$out/commit.json" "$out/vault.json" "$out/score.json"
cmp RESULTS.json "$out/score.json"
export PYTHONDONTWRITEBYTECODE=1
python3 audit.py "$raw" "$out/provenance.json"
cmp PROVENANCE.json "$out/provenance.json"
echo 'held UWB receiver results byte-match'
