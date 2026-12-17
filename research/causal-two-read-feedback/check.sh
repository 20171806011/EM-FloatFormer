#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
case "$#" in
    0) mode=full ;;
    1) [[ "$1" == --cpu ]] || { echo 'Usage: bash check.sh [--cpu]' >&2; exit 2; }; mode=cpu ;;
    *) echo 'Usage: bash check.sh [--cpu]' >&2; exit 2 ;;
esac
python3 -B - <<'PY'
from pathlib import Path
import re
import sys
if sys.flags.optimize or sys.version_info < (3, 10):
    raise RuntimeError("Use Python >= 3.10 with assert enabled")
lines = Path('SHA256SUMS').read_text().splitlines()
if not all(re.fullmatch(r'[0-9a-f]{64}  [A-Za-z0-9_.\-/]+', r) for r in lines):
    raise ValueError("Malformed fingerprint")
files = [r.split('  ')[1] for r in lines]
tree = [p for p in Path('.').rglob('*') if '.git' not in p.parts and '__pycache__' not in p.parts]
if any(p.is_symlink() for p in tree):
    raise ValueError("Refusing symlinks")
if files != sorted(str(p) for p in tree if p.is_file() and str(p) != 'SHA256SUMS'):
    raise ValueError("Incomplete or reordered inventory")
print("PASS inventory:",len(files),"payloads")
PY
if [[ "$mode" == cpu ]]; then
    bash verify.sh --cpu
else
    bash verify.sh
fi
python3 -B check_recovery.py
python3 -B recovery_exact.py | cmp records/extended.json -
python3 -B joint_recheck.py | cmp records/joint.json -
echo "PASS additional exact suites and independent joint check"
if [[ "$mode" == cpu ]]; then
    echo "CPU only: replayed exact arithmetic and checked the archived proof record; no new Lean build."
else
    echo "PASS full source, CPU and fresh Lean checks."
fi
