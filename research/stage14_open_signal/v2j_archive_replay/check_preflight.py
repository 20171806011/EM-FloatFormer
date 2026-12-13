"""Smoke tests for the read-only preflight. Synthetic bytes, no model imports."""
from pathlib import Path
import tempfile
from unittest.mock import patch
import json
import os
import subprocess
import sys

import phase2_v2j_preflight as pf

stage = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    cache = Path(tmp) / "cache"
    other = Path(tmp) / "stage"
    (other / ".git").mkdir(parents=True)
    expected = {arm: pf.sha(arm.encode()) for arm in pf.FILES}
    with patch.dict(os.environ, {"STAGE14_PUBLIC_CACHE_DIR": str(cache)}):
        checks = pf.checkpoint_status(other, expected)
        assert checks["verified_count"] == 0 and not cache.exists()
        for arm, name in pf.FILES.items():
            path = cache / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(arm.encode())
        assert pf.checkpoint_status(other, expected)["verified_count"] == 4
        files = [cache / i for i in pf.FILES.values()]
        files[0].write_bytes(b"broken")
        files[1].unlink()
        files[1].symlink_to(files[2])
        files[2].unlink()
        files[2].mkdir()
        check = pf.checkpoint_status(other, expected)
        assert [r["status"] for r in check["files"].values()] == [
            "MISMATCH", "UNSAFE_PATH", "NOT_REGULAR", "VERIFIED"]
        assert pf.checkpoint_status(cache, expected)["verified_count"] == 0
    results = other / pf.RESULTS
    results.mkdir(parents=True)
    blob = b'{"status":"COMPLETE","protocol":{"fit_seed":2241900}}\n'
    (results / "test.json").write_bytes(blob.replace(b"\n", b"\r\n"))
    assert pf.read_archive(other, "test.json", pf.sha(blob))[0]["status"] == "COMPLETE"
    try:
        pf.read_archive(other, "test.json", "0" * 64)
    except ValueError:
        pass
    else:
        raise RuntimeError("modified archive accepted")
    (results / pf.ARCHIVES["screen"][0]).write_bytes(b"broken")
    bad = subprocess.run([sys.executable, "-B", pf.__file__, "--stage-dir", str(other)],
                         capture_output=True, check=False)
    assert bad.returncode == 1 and not bad.stdout and b"mismatch" in bad.stderr
report = json.loads((stage / "phase2_v2j_preflight.json").read_bytes())
assert [v["minimum_pairs"] for v in report["timing_frequency"].values()] == [
    400, 402, 502, 502, 392, 389, 465, 465, 502, 502, 444, 444, 512, 512]
assert report["historical_comparisons_matched"] == 56
assert report["historical_s3_failures"] == 8
assert not report["torch_imported"] and "torch" not in sys.modules
print("PASS: missing, verified, mismatch, symlink, directory, in-repo, CRLF fallback, invalid archive, thresholds, no torch")
