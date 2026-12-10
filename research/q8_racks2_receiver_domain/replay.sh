#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base="$(realpath "$1")"; raw="$(realpath "$2")"; grid="$(realpath "$3")"; out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
sha256sum --check LOCK_SHA256.txt
python3 trial.py broker "$base" "$raw" "$out"
python3 trial.py lock "$base" "$out/old.json" "$out/actions.json"
(cd "$out"; sha256sum --check <<'SEALED'
47a62c67a28b3a62de946960ee93f8537e50f302ef503f6c1e637bdffc180c21  old.json
f8f90ef96a95cd29ed89ae10f45714d001f2fdfc7521f2541ede3e0c9f6e8abb  actions.json
SEALED
)
python3 trial.py score "$base" "$raw" "$out" "$out/results.json"
cmp RESULTS.json "$out/results.json"
python3 audit_literal.py "$base" "$raw" "$out" "$grid" "$out/audit.json"
cmp AUDIT.json "$out/audit.json"
python3 propagation.py "$base" "$raw" "$out" "$grid" "$out/path.json"
cmp PATH_AUDIT.json "$out/path.json"
echo "PASS: old-only locks, all held scores and post-score numerical audit reproduce."
