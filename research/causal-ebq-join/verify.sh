#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
umask 077
case "$#:${1:-}" in
    1:--fixture) ;;
    2:--archive) snapshot="$(cd -- "$2" && pwd -P)" ;;
    *) echo "Usage: bash verify.sh --fixture | --archive SNAPSHOT" >&2; exit 2 ;;
esac
cd -- "$(dirname -- "$0")"
sha256sum -c PREREG.sha256
sha256sum -c SHA256SUMS
python3 -I -B test_fixture.py | cmp - fixtures.json
echo "Synthetic pair-table identity, triple discrepancy, malformed-record rejections: verified."
if [[ $1 == --archive ]]; then
    python3 -I -B audit.py --snapshot "$snapshot" | cmp - inventory.json
    python3 -I -B - "$snapshot" <<'PY'
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory
sys.path.insert(0,str(Path.cwd()))
import audit
# Read just the allowlist. Corrupt an ephemeral copy, never the source.
files = audit.read_snapshot(sys.argv[1])
with TemporaryDirectory() as work:
    for key, raw in files.items():
        f = Path(work)/key
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(raw + (b' ' if key==audit.PRED['A3'] else b''))
    p = subprocess.run([sys.executable,'-I','-B','audit.py','--snapshot',work],
                       capture_output=True,check=False)
    if p.returncode != 2 or p.stderr or audit.load(p.stdout) != dict(
            error='GIT_BLOB_MISMATCH',score=None):
        raise SystemExit('Failed to block corrupted archive')
PY
    echo "18 public paths (17 unique Git blobs) + 13 declared predictions verified; bad copy rejected."
    echo "Joint score is NOT_IDENTIFIABLE_FROM_AUDITED_FILES (not a model result)."
else
    echo "No production archive read; inventory not independently reproduced by this run."
fi
