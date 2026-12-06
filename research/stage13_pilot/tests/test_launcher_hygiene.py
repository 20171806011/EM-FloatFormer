"""Hygiene & launcher tests for Stage 13 M1."""
from __future__ import annotations

import json
import re
from pathlib import Path
from types import SimpleNamespace

from research.stage10.common import contracts
from research.stage13_pilot import launch_colab_stage13 as launcher


def test_launcher_zero_drive_paths_and_cli_phases(repo_root: Path, tmp_path: Path, monkeypatch) -> None:
    src = (repo_root / "research" / "stage13_pilot" / "launch_colab_stage13.py").read_text(encoding="utf-8")
    drive_re = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:[/\\]")
    assert not drive_re.search(src.replace("\\", "/"))
    assert launcher.EXIT_BF16_UNAVAILABLE == 75
    assert all("T4" not in pool[0] for pool in launcher.BF16_POOLS)

    exe = launcher.resolve_colab_exe()
    assert isinstance(exe, str) and len(exe) > 0

    for ph in (1, 2, 3):
        drv = launcher.render_remote_driver(
            phase=ph,
            seed=12001,
            budget_minutes=45.0,
            micro_batch_size=16,
            eval_bucket_bs=32,
            gate0_decode_steps=8,
        )
        assert f'"--phase", "{ph}"' in drv

    manifest_p1 = launcher._build_upload_manifest(repo_root, phase=1)
    assert all(local_p.is_file() for local_p, _ in manifest_p1)

    # Mock colab CLI to test exit 75 + finally Active assignments: 0 + repo-relative POSIX out_dir
    calls: list[list[str]] = []

    def _fake_run_cmd(cmd: list[str], **_kw):
        calls.append(list(cmd))
        sub = cmd[1] if len(cmd) > 1 else ""
        if sub == "usage":
            return SimpleNamespace(returncode=0, stdout="Usage rate: 0.00/hr\nActive assignments: 0\n")
        if sub == "new":
            return SimpleNamespace(returncode=1, stdout="Unavailable")
        return SimpleNamespace(returncode=0, stdout="")

    monkeypatch.setattr(launcher, "run_cmd", _fake_run_cmd)
    rc = launcher.main(["--repo-root", str(repo_root), "--phase", "1", "--out-dir", str(tmp_path / "out")])
    assert rc == 75
    assert any("usage" in c for c in calls)

    rel_out = launcher._repo_rel_posix(repo_root / "research" / "stage13_pilot" / "results_phase1_seed1", repo_root)
    assert rel_out == "research/stage13_pilot/results_phase1_seed1"

    ext_out = launcher._repo_rel_posix(tmp_path / "ext_run", repo_root)
    assert ext_out.startswith("<EXTERNAL_OUT_DIR>/")
    meta_file = tmp_path / "launcher_meta.json"
    meta_file.write_text(json.dumps({"out_dir": ext_out}, indent=2) + "\n", encoding="utf-8")
    hyg = contracts.check_hygiene([meta_file])
    assert hyg["hygiene_hits"] == 0, hyg["hits"]


def test_stage13_tree_hygiene_zero_hits(repo_root: Path) -> None:
    s13_dir = repo_root / "research" / "stage13_pilot"
    files = [
        p
        for p in sorted(s13_dir.rglob("*"))
        if p.is_file()
        and "__pycache__" not in p.parts
        and ".pytest_cache" not in p.parts
        and p.suffix.lower() not in {".pyc", ".pyo", ".pt", ".log"}
    ]
    res = contracts.check_hygiene(files, repo_root=repo_root)
    assert res["hygiene_hits"] == 0, f"Hygiene violations found: {json.dumps(res['hits'], indent=2)}"
