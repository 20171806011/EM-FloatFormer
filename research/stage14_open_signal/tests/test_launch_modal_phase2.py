"""CPU-only ($0.00 GPU) unit tests for Phase 2 Modal NVIDIA L4 BF16 launcher."""
from __future__ import annotations

import base64
import contextlib
import hashlib
import json
import os
import pickletools
import subprocess
import sys
import types
from pathlib import Path
from typing import Any, Sequence

import pytest
import torch

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import launch_modal_phase2 as modal_p2
from research.stage14_open_signal import phase2_eval as p2_eval
from research.stage14_open_signal import phase2_ssl_pretrain as p2_pre
from scripts.ci import verify_manifests_and_hygiene as ci_hyg

_REPO_ROOT = Path(__file__).resolve().parents[3]


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class _InMemoryFakeModalVolume:
    """In-memory + disk-backed fake modal.Volume for $0.00-GPU sync & commit tests."""

    def __init__(self, root_dir: Path) -> None:
        self.root = Path(root_dir)
        self.root.mkdir(parents=True, exist_ok=True)
        self.commit_calls = 0
        self.reload_calls = 0
        self.uploaded_files: list[str] = []

    def listdir(self, path: str = "/", *, recursive: bool = False) -> list[Any]:
        rel_root = path.lstrip("/")
        base = self.root / rel_root if rel_root else self.root
        if not base.exists():
            return []
        entries: list[Any] = []
        it = base.rglob("*") if recursive else base.iterdir()
        for p in sorted(it):
            rel = p.relative_to(self.root).as_posix()
            if p.is_file():
                entries.append(types.SimpleNamespace(path=rel, size=int(p.stat().st_size), type=1))
            elif p.is_dir():
                entries.append(types.SimpleNamespace(path=rel, size=0, type=2))
        return entries

    def read_file(self, path: str):
        p = self.root / path.lstrip("/")
        if not p.is_file():
            raise FileNotFoundError(path)
        yield p.read_bytes()

    def read_file_into_fileobj(self, path: str, fileobj: Any) -> int:
        p = self.root / path.lstrip("/")
        if not p.is_file():
            raise FileNotFoundError(path)
        data = p.read_bytes()
        fileobj.write(data)
        return len(data)

    def batch_upload(self, force: bool = False):
        parent = self

        class _Batch:
            def __enter__(self):
                return self

            def __exit__(self, exc_type, exc, tb):
                return False

            def put_file(self, local_path: str, remote_path: str) -> None:
                dest = parent.root / remote_path.lstrip("/")
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(Path(local_path).read_bytes())
                parent.uploaded_files.append(remote_path.lstrip("/"))

        return _Batch()

    def reload(self) -> None:
        self.reload_calls += 1

    def commit(self) -> None:
        self.commit_calls += 1


class _SpyModalImage:
    def __init__(self, ops_log: list[tuple[str, Any]] | None = None) -> None:
        self.ops = ops_log if ops_log is not None else []

    @classmethod
    def debian_slim(cls, *, python_version: str) -> "_SpyModalImage":
        inst = cls([])
        inst.ops.append(("debian_slim", python_version))
        return inst

    def apt_install(self, *pkgs: str) -> "_SpyModalImage":
        self.ops.append(("apt_install", list(pkgs)))
        return self

    def pip_install(self, *pkgs: str, index_url: str | None = None, extra_options: str = "") -> "_SpyModalImage":
        self.ops.append(("pip_install", {"pkgs": list(pkgs), "index_url": index_url, "extra_options": extra_options}))
        return self

    def env(self, env_dict: dict[str, str]) -> "_SpyModalImage":
        self.ops.append(("env", dict(env_dict)))
        return self

    def add_local_dir(
        self,
        local_path: Path,
        remote_path: str,
        *,
        copy: bool = False,
        ignore: Sequence[str] = (),
    ) -> "_SpyModalImage":
        self.ops.append(
            (
                "add_local_dir",
                {
                    "local_path": Path(local_path),
                    "remote_path": remote_path,
                    "copy": copy,
                    "ignore": list(ignore),
                },
            )
        )
        return self


class _SpyModalApp:
    def __init__(self, name: str, handler: Any, recorded_fn_kwargs: list[dict[str, Any]] | None = None) -> None:
        self.name = name
        self._handler = handler
        self._recorded_fn_kwargs = recorded_fn_kwargs

    def function(self, **kwargs: Any):
        if self._recorded_fn_kwargs is not None:
            self._recorded_fn_kwargs.append(dict(kwargs))
        handler = self._handler

        def _dec(fn: Any):
            return types.SimpleNamespace(remote=lambda arg: handler(fn, kwargs, arg))

        return _dec

    def run(self):
        return contextlib.nullcontext()


# ---------------------------------------------------------------------------
# 1. --dry-run (All Sub-Actions, Zero Modal Import, Zero Files) & CLI Guards
# ---------------------------------------------------------------------------


def test_modal_phase2_dry_run_all_sub_actions_and_cli_rejections(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(
        modal_p2,
        "_import_modal",
        lambda: (_ for _ in ()).throw(AssertionError("_import_modal must NOT run during --dry-run")),
    )

    dry_out = tmp_path / "modal_phase2_dry_out"
    for sub_act in modal_p2.PHASE2_SUB_ACTIONS:
        argv = ["--dry-run", "--sub-action", sub_act, "--out-dir", str(dry_out), "--repo-root", str(_REPO_ROOT)]
        if sub_act == "full_pipeline":
            argv.append("--resume")
        rc = modal_p2.main(argv)
        assert rc == 0
        assert not dry_out.exists()
        plan = json.loads(capsys.readouterr().out)
        assert plan["schema"] == "phase2_modal_dry_run_v1"
        assert plan["sub_action"] == sub_act
        assert plan["gpu"] == "L4"
        assert plan["allowed_gpus"] == ["L4"]
        assert plan["delta_cap_usd"] <= 1.50
        assert plan["est_max_cost_usd"] <= plan["delta_cap_usd"] + 1e-6
        assert plan["llm_mounted"] is False
        assert plan["hf_volume_mounted"] is False
        assert plan["work_volume"] == "stage15-open-signal-work"
        assert plan["allowed_sync_suffixes"] == [".json", ".md"]
        assert plan["container_env_locks"]["OMP_NUM_THREADS"] == "1"
        assert plan["container_env_locks"]["MKL_NUM_THREADS"] == "1"
        assert plan["retries"] == 0
        assert plan["max_containers"] == 1
        assert plan["single_use_containers"] is True
        assert plan["serialized"] is False
        assert plan["include_source"] is False
        assert "budget_ledger_preview" in plan
        assert plan["gpu_launched"] is False

    # Rejections (rc == 2): forbidden GPUs, delta cap out of bounds, timeout out of bounds,
    # forbidden work volumes, billing cap > 27.50 or <= 0, skip-billing on live GPU, empty sha256 on live GPU
    for bad_gpu in ("T4", "A100-40GB", "L40S", "H100"):
        assert modal_p2.main(["--gpu", bad_gpu]) == 2
    assert modal_p2.main(["--delta-cap-usd", "1.51"]) == 2
    assert modal_p2.main(["--delta-cap-usd", "0.05"]) == 2
    assert modal_p2.main(["--delta-cap-usd", "0.06"]) == 2
    assert modal_p2.main(["--delta-cap-usd", "0.50", "--timeout-s", "3000"]) == 2
    assert modal_p2.main(["--timeout-s", "6101"]) == 2
    assert modal_p2.main(["--timeout-s", "59"]) == 2
    for bad_vol in ("stage4-results", "stage3d-results", "neural-compiler-results", "qwen3-model-cache", ""):
        assert modal_p2.main(["--work-volume", bad_vol]) == 2
    assert modal_p2.main(["--billing-cap-usd", "27.51"]) == 2
    assert modal_p2.main(["--billing-cap-usd", "0.0"]) == 2
    assert modal_p2.main(["--billing-cap-usd", "-1.0"]) == 2
    assert modal_p2.main(["--sub-action", "full_pipeline", "--skip-billing-check"]) == 2
    assert modal_p2.main(["--sub-action", "step1", "--skip-billing-check"]) == 2
    assert modal_p2.main(["--sub-action", "full_pipeline", "--expected-stage14b-sha256", ""]) == 2
    assert modal_p2.main(["--sub-action", "step1", "--expected-stage14b-sha256", "   "]) == 2

    # Dry-run with empty expected sha256 still succeeds
    assert (
        modal_p2.main(
            ["--dry-run", "--sub-action", "step1", "--expected-stage14b-sha256", "", "--out-dir", str(dry_out), "--repo-root", str(_REPO_ROOT)]
        )
        == 0
    )
    capsys.readouterr()


# ---------------------------------------------------------------------------
# 2. Cached Image Layer Parity, Ignore Patterns & In-Container L4/TF32 Guard
# ---------------------------------------------------------------------------


def test_modal_phase2_cached_image_layers_and_l4_bf16_tf32_guard(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    fake_modal = types.SimpleNamespace(Image=_SpyModalImage)
    img = modal_p2._build_modal_image(_REPO_ROOT, modal_mod=fake_modal)
    ops = img.ops
    op_names = [o[0] for o in ops]
    assert op_names == [
        "debian_slim",
        "apt_install",
        "pip_install",
        "pip_install",
        "pip_install",
        "env",
        "add_local_dir",
        "add_local_dir",
    ]
    assert ops[0][1] == "3.13"
    assert ops[1][1] == ["gcc", "libc6-dev"]
    assert ops[2][1]["pkgs"] == ["torch==2.14.1+cu130"]
    assert ops[2][1]["index_url"] == "https://download.pytorch.org/whl/cu130"
    assert "transformers==5.24.0" in ops[3][1]["pkgs"]
    assert ops[4][1]["pkgs"] == ["fla-core==0.6.1", "flash-linear-attention==0.6.1"]
    assert ops[4][1]["extra_options"] == "--only-binary :all: --no-deps"

    env_map = ops[5][1]
    assert env_map["HF_HOME"] == "/vol_hf"
    assert env_map["HF_HUB_CACHE"] == "/vol_hf/hub"
    assert env_map["STAGE14_PUBLIC_CACHE_DIR"] == "/vol_work"
    assert env_map["TOKENIZERS_PARALLELISM"] == "false"
    assert env_map["PYTORCH_CUDA_ALLOC_CONF"] == "expandable_segments:True"
    assert env_map["PYTHONPATH"] == "/root/work"
    assert env_map["PYTHONUTF8"] == "1"
    assert env_map["PYTHONIOENCODING"] == "utf-8"

    for _, add_kw in ops[6:]:
        assert add_kw["copy"] is False
        for pat in (
            "__pycache__",
            ".pytest_cache",
            "results_phase2",
            "results_phase2/**",
            "results_phase2*",
            "results_phase2*/**",
            "results_phase1*",
            "results_stage*",
            "*.pyc",
            "*.pyo",
            "*.pt",
            "**/*.pt",
            "*.pth",
            "**/*.pth",
            "*.ckpt",
            "**/*.ckpt",
            "*.log",
            "**/*.log",
        ):
            assert pat in add_kw["ignore"]
    from modal.file_pattern_matcher import FilePatternMatcher

    matcher = FilePatternMatcher(*modal_p2.MODAL_IMAGE_IGNORE_PATTERNS)
    assert matcher(Path("results_phase2_extra/foo.json")) is True
    assert matcher(Path("checkpoints/model.pt")) is True
    assert matcher(Path("checkpoints/model.pth")) is True
    assert matcher(Path("checkpoints/model.ckpt")) is True
    assert matcher(Path("logs/run.log")) is True
    assert matcher(Path("launch_modal_phase2.py")) is False
    mounted_remotes = [val["remote_path"] for name, val in ops if name == "add_local_dir"]
    assert mounted_remotes == [
        "/root/work/research/stage14_open_signal",
        "/root/work/research/stage10/common",
    ]

    # Container L4 BF16 + TF32 guard checks
    monkeypatch.setattr(torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(
        torch.cuda,
        "get_device_properties",
        lambda _idx=0: types.SimpleNamespace(major=8, minor=9, total_memory=24 * 1024**3),
    )
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: True)

    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA L40S")
    with pytest.raises(RuntimeError, match="NVIDIA L4"):
        modal_p2._assert_container_l4_bf16_gpu(out_dir=tmp_path, action_tag="test_l40s")

    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "Tesla T4")
    with pytest.raises(RuntimeError, match="NVIDIA L4"):
        modal_p2._assert_container_l4_bf16_gpu(out_dir=tmp_path, action_tag="test_t4")

    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA L4")
    monkeypatch.setattr(torch.backends.cuda.matmul, "allow_tf32", False)
    monkeypatch.setattr(torch.backends.cudnn, "allow_tf32", False)
    monkeypatch.setenv("OMP_NUM_THREADS", "1")
    monkeypatch.setenv("MKL_NUM_THREADS", "1")
    monkeypatch.setenv("STAGE14_PUBLIC_CACHE_DIR", "/vol_work")

    info = modal_p2._assert_container_l4_bf16_gpu(out_dir=tmp_path, action_tag="test_l4")
    assert info["gpu_name"] == "NVIDIA L4"
    assert info["bf16_native"] is True
    assert info["tf32_disabled"] is True
    assert info["omp_num_threads"] == "1"
    assert info["mkl_num_threads"] == "1"
    assert (tmp_path / "gpu_info_phase2_test_l4.json").is_file()


# ---------------------------------------------------------------------------
# 3. BudgetLedger Pre-Step Halt, Incremental Commits & --resume Continuation
# ---------------------------------------------------------------------------


def test_modal_phase2_budget_ledger_pre_step_halt_and_resume(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    s14b_bytes = b"fake-stage14b-ckpt-for-budget-test"
    s14b_sha = _sha256_bytes(s14b_bytes)
    (vol_root / "inputs" / "stage14b_full_final.pt").write_bytes(s14b_bytes)

    monkeypatch.setattr(torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA L4")
    monkeypatch.setattr(
        torch.cuda,
        "get_device_properties",
        lambda _idx=0: types.SimpleNamespace(major=8, minor=9, total_memory=24 * 1024**3),
    )
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: True)
    monkeypatch.setattr(torch.backends.cuda.matmul, "allow_tf32", False)
    monkeypatch.setattr(torch.backends.cudnn, "allow_tf32", False)

    ckpt_dir = vol_root / "checkpoints" / "phase2_ssl"
    out_dir = vol_root / "results_phase2"
    cfg_path = _REPO_ROOT / "research" / "stage14_open_signal" / "configs" / "phase2_ssl_screen.json"
    cfg_obj = json.loads(cfg_path.read_text(encoding="utf-8"))
    total_steps = int(cfg_obj["training"]["total_steps"])

    invoked_pretrain_steps: list[str] = []
    invoked_eval_stems: list[str] = []
    sim_clock = [1000.0]
    monkeypatch.setattr(modal_p2.time, "monotonic", lambda: sim_clock[0])

    def _write_fake_ckpt(arm: str, seed_v: int, *, write_summary: bool) -> Path:
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        exp_p = ckpt_dir / f"phase2_{arm}_s{seed_v}_exported.pt"
        exp_p.write_bytes(f"ckpt:{arm}:{seed_v}".encode("utf-8"))
        if write_summary:
            res_p = ckpt_dir / f"phase2_{arm}_s{seed_v}_resume.pt"
            res_p.write_bytes(f"resume:{arm}:{seed_v}".encode("utf-8"))
            p2_pre.write_phase2_sanitized_json(
                out_dir / f"train_summary_{arm}_s{seed_v}.json",
                {
                    "arm_name": arm,
                    "total_steps": total_steps,
                    "exported_checkpoint": exp_p.name,
                },
            )
        return exp_p

    def _fake_pretrain_main(argv: Sequence[str] | None = None) -> int:
        av = list(argv or [])
        step_v = av[av.index("--step") + 1]
        invoked_pretrain_steps.append(step_v)
        if step_v == "step1":
            for ctrl in ("qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch"):
                _write_fake_ckpt(ctrl, 24101, write_summary=False)
            _write_fake_ckpt("global_recon_only", 24101, write_summary=True)
            sim_clock[0] += 450.0
        elif step_v == "step2":
            _write_fake_ckpt("global_recon_plus_op", 24101, write_summary=True)
            sim_clock[0] += 800.0
        elif step_v == "step3":
            _write_fake_ckpt("local_only_winning_obj", 24101, write_summary=True)
            sim_clock[0] += 450.0
        elif step_v == "step4":
            _write_fake_ckpt("winning_mixed_80_20_real", 24101, write_summary=True)
            sim_clock[0] += 450.0
        elif step_v == "seed2":
            _write_fake_ckpt("winner_seed2", 24202, write_summary=True)
            sim_clock[0] += 450.0
        return 0

    def _fake_eval_main(argv: Sequence[str] | None = None) -> int:
        av = list(argv or [])
        stem = av[av.index("--report-stem") + 1]
        ev_split = av[av.index("--eval-split") + 1]
        skip_s2 = "--skip-seed2" in av
        do_dev = "--eval-dev-real-transfer" in av
        invoked_eval_stems.append(stem)
        sim_clock[0] += 250.0

        cand1_p = Path(av[av.index("--candidate-ckpt") + 1])
        primary_arm = cand1_p.name.split("_s")[0].replace("phase2_", "")
        shas = {"__stage14b__": s14b_sha, primary_arm: modal_p2._sha256_file(cand1_p)}
        arms_list = [primary_arm]
        if "--candidate-seed2-ckpt" in av:
            cand2_p = Path(av[av.index("--candidate-seed2-ckpt") + 1])
            shas[f"{primary_arm}__seed2"] = modal_p2._sha256_file(cand2_p)
        if "--extra-candidate-ckpts" in av:
            idx = av.index("--extra-candidate-ckpts") + 1
            while idx < len(av) and not av[idx].startswith("--"):
                a_n, p_s = av[idx].split("=", 1)
                arms_list.append(a_n)
                shas[a_n] = modal_p2._sha256_file(Path(p_s))
                idx += 1

        pp_name = f"{stem}_per_pair_records.json"
        (out_dir / pp_name).write_text("{}", encoding="utf-8")
        (out_dir / f"{stem}.md").write_text("# Fake Eval Report\n", encoding="utf-8")
        rep = {
            "schema": "phase2_promotion_report_v1",
            "eval_split": ev_split,
            "report_stem": stem,
            "verdict": "SINGLE_SEED_SCREEN_ONLY" if skip_s2 else "PROMOTE_TO_PHASE3",
            "primary_arm": primary_arm,
            "selected_arm": None if skip_s2 else primary_arm,
            "seed1_recommended_arm": primary_arm,
            "seed2_skipped": skip_s2,
            "evaluated_ckpt_sha256s": shas,
            "per_pair_records_file": pp_name,
            "arm_results": {a: {"single_seed_passed": True} for a in arms_list},
        }
        if do_dev:
            rep["dev_real_transfer"] = {"status": "ok"}
        p2_eval.write_phase1_sanitized_json(out_dir / f"{stem}.json", rep)
        return 0

    monkeypatch.setattr(p2_pre, "main", _fake_pretrain_main)
    monkeypatch.setattr(p2_eval, "main", _fake_eval_main)

    # First run: tight budget (delta_cap_usd=0.90 -> max ~3559s @ 0.000236/s + 0.06 overhead):
    # step1 (2200s -> $0.5792) + step2 (450 + 3100s -> $0.8978) pass,
    # step12_eval (1250 + 2400 = 3650s -> $0.9214 > $0.90) MUST halt!
    run1_payload = {
        "sub_action": "full_pipeline",
        "action_tag": "phase2_full_pipeline_r1",
        "resume": False,
        "work_volume": "stage15-open-signal-work",
        "code_root": str(_REPO_ROOT),
        "work_root": str(vol_root),
        "cfg_remote_path": str(cfg_path),
        "stage14b_remote_path": str(vol_root / "inputs" / "stage14b_full_final.pt"),
        "expected_sha256": s14b_sha,
        "delta_cap_usd": 0.90,
        "rate_usd_per_s": modal_p2.EFFECTIVE_RATE_USD_PER_S,
        "overhead_usd": modal_p2.OVERHEAD_USD,
        "wall_cap_s": 5000.0,
    }
    res1 = modal_p2._execute_remote_phase2_impl(run1_payload, work_vol=fake_vol)
    assert res1["overall_rc"] == 0
    assert res1["budget_halted_resumable"] is True
    assert res1["halted_before_stage"] == "step12_eval"
    assert res1["completed_stages"] == ["step1", "step2"]
    assert invoked_pretrain_steps == ["step1", "step2"]
    assert invoked_eval_stems == []
    assert fake_vol.commit_calls >= 3
    assert os.environ["OMP_NUM_THREADS"] == "1"
    assert os.environ["MKL_NUM_THREADS"] == "1"
    assert (out_dir / "phase2_modal_run_state.json").is_file()
    state1 = json.loads((out_dir / "phase2_modal_run_state.json").read_text(encoding="utf-8"))
    assert state1["budget_halted_resumable"] is True
    assert state1["halted_before_stage"] == "step12_eval"
    assert "step12_eval" in state1["remaining_stages"]

    # Second run with resume=True and $1.50 cap: MUST skip step1 & step2 and finish all remaining stages!
    invoked_pretrain_steps.clear()
    invoked_eval_stems.clear()
    run2_payload = {
        **run1_payload,
        "action_tag": "phase2_full_pipeline_r2",
        "resume": True,
        "delta_cap_usd": 1.50,
        "wall_cap_s": 5700.0,
    }
    res2 = modal_p2._execute_remote_phase2_impl(run2_payload, work_vol=fake_vol)
    assert res2["overall_rc"] == 0
    assert res2["budget_halted_resumable"] is False
    assert res2["halted_before_stage"] is None
    assert "step1" in res2["skipped_resume_stages"]
    assert "step2" in res2["skipped_resume_stages"]
    assert invoked_pretrain_steps == ["step3", "step4", "seed2"]
    assert len(invoked_eval_stems) == 6
    assert (out_dir / "phase2_full_pipeline_summary.json").is_file()
    # Logs stored ONLY under checkpoints/phase2_ssl/logs, NOT results_phase2/
    assert (ckpt_dir / "logs" / "phase2_phase2_full_pipeline_r1.log").is_file()
    assert not any(p.suffix == ".log" for p in out_dir.rglob("*"))


# ---------------------------------------------------------------------------
# 4. Billing Headroom, Asset Reuse, Sync Filter & Spy Modal E2E Failures
# ---------------------------------------------------------------------------


def test_modal_phase2_billing_asset_reuse_sync_filter_and_spy_e2e(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # Billing headroom: 26.00 + 1.50 = 27.50 -> FAIL; 25.99 + 1.50 = 27.49 -> PASS
    monkeypatch.setattr(modal_p2, "_run_modal_cli_json", lambda *_a, **_kw: {"metered_cost": 25.99, "billed_cost": 0.0})
    assert modal_p2._check_modal_phase2_billing_guardrail("modal", cap_usd=27.50, delta_cap_usd=1.50)["within_cap"] is True

    monkeypatch.setattr(modal_p2, "_run_modal_cli_json", lambda *_a, **_kw: {"metered_cost": 26.00, "billed_cost": 0.0})
    with pytest.raises(RuntimeError, match="headroom"):
        modal_p2._check_modal_phase2_billing_guardrail("modal", cap_usd=27.50, delta_cap_usd=1.50)

    # Asset reuse via existing meta/phase1_assets_manifest.json (zero re-upload)
    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    ckpt_bytes = b"reused-stage14b-phase2-ckpt"
    ckpt_sha = _sha256_bytes(ckpt_bytes)
    local_ckpt = tmp_path / "stage14b_full_final.pt"
    local_ckpt.write_bytes(ckpt_bytes)

    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    (vol_root / "inputs" / "stage14b_full_final.pt").write_bytes(ckpt_bytes)
    (vol_root / "meta").mkdir(parents=True, exist_ok=True)
    (vol_root / "meta" / "phase1_assets_manifest.json").write_text(
        json.dumps({"assets": [{"remote_rel": "inputs/stage14b_full_final.pt", "sha256": ckpt_sha}]}),
        encoding="utf-8",
    )

    spec = [
        {
            "key": "stage14b_full_final",
            "local_path": local_ckpt,
            "remote_rel": "inputs/stage14b_full_final.pt",
            "sha256": ckpt_sha,
            "size_bytes": len(ckpt_bytes),
        }
    ]
    sync_res = modal_p2._sync_assets_to_volume(work_vol=fake_vol, asset_specs=spec, remote_verify_fn=None)
    assert sync_res["uploaded_count"] == 0
    assert sync_res["skipped_count"] == 1

    # Output sync filtering: keeps .json/.md <= max_file_bytes, skips _logs/, _tmp_* (top & nested), .log, .pt, .pth, .ckpt, > max_file_bytes
    rem_out = vol_root / "results_phase2"
    (rem_out / "_logs").mkdir(parents=True, exist_ok=True)
    (rem_out / "_logs" / "phase2.log").write_text("log", encoding="utf-8")
    (rem_out / "_tmp_top.json").write_text("{}", encoding="utf-8")
    (rem_out / "sub").mkdir(parents=True, exist_ok=True)
    (rem_out / "sub" / "_tmp_nested.json").write_text("{}", encoding="utf-8")
    (rem_out / "ignore.log").write_text("log", encoding="utf-8")
    (rem_out / "ignore.pt").write_bytes(b"pt")
    (rem_out / "ignore.pth").write_bytes(b"pth")
    (rem_out / "ignore.ckpt").write_bytes(b"ckpt")
    (rem_out / "oversize.json").write_text("{" + " " * 250 + "}", encoding="utf-8")
    dirty_mail = "researcher" + "@" + "example.org"
    (rem_out / "phase2_promotion_report.json").write_text(json.dumps({"contact": dirty_mail}), encoding="utf-8")
    (rem_out / "phase2_promotion_report.md").write_text("# Phase 2 Report\n", encoding="utf-8")

    dl_dir = tmp_path / "dl_results"
    dl_res = modal_p2._sync_outputs_from_volume(work_vol=fake_vol, out_dir=dl_dir, max_file_bytes=120)
    assert set(dl_res["downloaded_results"]) == {"phase2_promotion_report.json", "phase2_promotion_report.md"}
    assert dirty_mail not in (dl_dir / "phase2_promotion_report.json").read_text(encoding="utf-8")
    assert not (dl_dir / "_tmp_top.json").exists()
    assert not (dl_dir / "sub" / "_tmp_nested.json").exists()
    assert "_tmp_top.json" in dl_res["skipped_files"]
    assert "sub/_tmp_nested.json" in dl_res["skipped_files"]
    assert not (dl_dir / "ignore.log").exists()
    assert not (dl_dir / "ignore.pt").exists()
    assert not (dl_dir / "oversize.json").exists()

    # Checkpoint sync routes .pt & logs strictly to ext_ckpt_dir (not results_phase2)
    (vol_root / "checkpoints" / "phase2_ssl" / "logs").mkdir(parents=True, exist_ok=True)
    (vol_root / "checkpoints" / "phase2_ssl" / "phase2_global_recon_only_s24101_exported.pt").write_bytes(b"exp")
    (vol_root / "checkpoints" / "phase2_ssl" / "phase2_global_recon_only_s24101_resume.pt").write_bytes(b"res")
    (vol_root / "checkpoints" / "phase2_ssl" / "logs" / "phase2_step1.log").write_text(f"contact {dirty_mail}\n", encoding="utf-8")
    ext_ckpt_out = tmp_path / "ext_cache" / "checkpoints" / "phase2_ssl"
    ckpt_sync = modal_p2._sync_checkpoints_from_volume(work_vol=fake_vol, ext_ckpt_dir=ext_ckpt_out, sync_logs=True)
    assert len(ckpt_sync["synced_checkpoints"]) == 2
    assert (ext_ckpt_out / "phase2_global_recon_only_s24101_exported.pt").is_file()
    assert (ext_ckpt_out / "phase2_global_recon_only_s24101_resume.pt").is_file()
    assert (ext_ckpt_out / "logs" / "phase2_step1.log").is_file()
    assert dirty_mail not in (ext_ckpt_out / "logs" / "phase2_step1.log").read_text(encoding="utf-8")

    # Spy E2E: verify single volume mount (NO qwen3-model-cache), post-run delta > $1.50 -> rc == 1
    recorded_fn_kwargs: list[dict[str, Any]] = []
    handler_calls = [0]

    def _spy_handler(_fn: Any, _kw: dict[str, Any], _arg: Any) -> dict[str, Any]:
        handler_calls[0] += 1
        return {"overall_rc": 0}

    spy_mod = types.SimpleNamespace(
        Image=_SpyModalImage,
        Volume=types.SimpleNamespace(from_name=lambda *_a, **_kw: fake_vol),
        App=lambda name: _SpyModalApp(name, _spy_handler, recorded_fn_kwargs),
        enable_output=contextlib.nullcontext,
    )
    monkeypatch.setattr(modal_p2, "_import_modal", lambda: spy_mod)
    monkeypatch.setattr(modal_p2, "resolve_modal_exe", lambda: "modal")
    monkeypatch.setattr(modal_p2, "default_external_cache_dir", lambda *_a, **_kw: tmp_path / "ext_cache")

    billing_over_seq = iter(
        [
            {"metered_cost": 20.72, "billed_cost": 0.0},  # before
            [],  # container list (clean)
            [{"description": modal_p2.DEFAULT_APP_NAME, "state": "stopped", "tasks": 0}],  # app list (clean)
            {"metered_cost": 22.30, "billed_cost": 0.0},  # after: +$1.58 > $1.50!
        ]
    )
    monkeypatch.setattr(modal_p2, "_run_modal_cli_json", lambda *_a, **_kw: next(billing_over_seq))
    out_run_over = tmp_path / "spy_run_over"
    handler_calls[0] = 0
    rc_over = modal_p2.main(
        [
            "--sub-action", "step1",
            "--checkpoint", str(local_ckpt),
            "--expected-stage14b-sha256", ckpt_sha,
            "--out-dir", str(out_run_over),
            "--repo-root", str(_REPO_ROOT),
        ]
    )
    assert rc_over == 1
    assert handler_calls[0] >= 1
    assert len(recorded_fn_kwargs) == 1
    assert list(recorded_fn_kwargs[0]["volumes"].keys()) == ["/vol_work"]
    assert recorded_fn_kwargs[0]["retries"] == 0
    assert recorded_fn_kwargs[0]["max_containers"] == 1
    assert recorded_fn_kwargs[0]["single_use_containers"] is True
    assert recorded_fn_kwargs[0]["serialized"] is False
    assert recorded_fn_kwargs[0]["include_source"] is False
    meta_over = json.loads((out_run_over / "launcher_meta_modal_phase2_step1.json").read_text(encoding="utf-8"))
    assert meta_over["remote_exception"] is None
    assert meta_over["remote_rc"] == 0
    assert meta_over["all_ok"] is False
    assert meta_over["llm_mounted"] is False
    assert meta_over["delta_within_cap"] is False
    assert meta_over["compute_delta_usd"] == pytest.approx(1.58)

    # Spy E2E: lingering container -> rc == 1 even when delta <= $1.50
    lingering_seq = iter(
        [
            {"metered_cost": 20.72, "billed_cost": 0.0},  # before
            [{"id": "ta-lingering"}],  # container list NOT empty!
            [],  # app list
            {"metered_cost": 20.80, "billed_cost": 0.0},  # after: +$0.08 <= $1.50
        ]
    )
    monkeypatch.setattr(modal_p2, "_run_modal_cli_json", lambda *_a, **_kw: next(lingering_seq))
    out_run_leak = tmp_path / "spy_run_leak"
    handler_calls[0] = 0
    rc_leak = modal_p2.main(
        [
            "--sub-action", "step1",
            "--checkpoint", str(local_ckpt),
            "--expected-stage14b-sha256", ckpt_sha,
            "--out-dir", str(out_run_leak),
            "--repo-root", str(_REPO_ROOT),
        ]
    )
    assert rc_leak == 1
    assert handler_calls[0] >= 1
    meta_leak = json.loads((out_run_leak / "launcher_meta_modal_phase2_step1.json").read_text(encoding="utf-8"))
    assert meta_leak["remote_exception"] is None
    assert meta_leak["remote_rc"] == 0
    assert meta_leak["all_ok"] is False
    assert meta_leak["container_check"]["clean"] is False


def test_modal_phase2_spy_e2e_happy_path_and_remote_rc_propagation(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    ckpt_bytes = b"spy-e2e-happy-ckpt"
    ckpt_sha = _sha256_bytes(ckpt_bytes)
    local_ckpt = tmp_path / "stage14b_full_final.pt"
    local_ckpt.write_bytes(ckpt_bytes)

    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    (vol_root / "inputs" / "stage14b_full_final.pt").write_bytes(ckpt_bytes)
    (vol_root / "meta").mkdir(parents=True, exist_ok=True)
    (vol_root / "meta" / "phase2_assets_manifest.json").write_text(
        json.dumps({"assets": [{"remote_rel": "inputs/stage14b_full_final.pt", "sha256": ckpt_sha}]}),
        encoding="utf-8",
    )

    recorded_fn_kwargs: list[dict[str, Any]] = []
    handler_calls = [0]
    remote_rc_value = [0]

    def _spy_handler(_fn: Any, _kw: dict[str, Any], _arg: Any) -> dict[str, Any]:
        handler_calls[0] += 1
        return {"overall_rc": remote_rc_value[0]}

    spy_mod = types.SimpleNamespace(
        Image=_SpyModalImage,
        Volume=types.SimpleNamespace(from_name=lambda *_a, **_kw: fake_vol),
        App=lambda name: _SpyModalApp(name, _spy_handler, recorded_fn_kwargs),
        enable_output=contextlib.nullcontext,
    )
    monkeypatch.setattr(modal_p2, "_import_modal", lambda: spy_mod)
    monkeypatch.setattr(modal_p2, "resolve_modal_exe", lambda: "modal")
    monkeypatch.setattr(modal_p2, "default_external_cache_dir", lambda *_a, **_kw: tmp_path / "ext_cache")

    # Happy path: remote_rc == 0, clean billing (+$0.08 <= $1.50, < $27.50), zero lingering containers -> rc == 0
    happy_seq = iter(
        [
            {"metered_cost": 20.72, "billed_cost": 0.0},
            [],
            [{"description": modal_p2.DEFAULT_APP_NAME, "state": "stopped", "tasks": 0}],
            {"metered_cost": 20.80, "billed_cost": 0.0},
        ]
    )
    monkeypatch.setattr(modal_p2, "_run_modal_cli_json", lambda *_a, **_kw: next(happy_seq))
    out_happy = tmp_path / "spy_run_happy"
    handler_calls[0] = 0
    remote_rc_value[0] = 0
    rc_happy = modal_p2.main(
        [
            "--sub-action", "step1",
            "--checkpoint", str(local_ckpt),
            "--expected-stage14b-sha256", ckpt_sha,
            "--out-dir", str(out_happy),
            "--repo-root", str(_REPO_ROOT),
        ]
    )
    assert rc_happy == 0
    assert handler_calls[0] == 1
    meta_happy = json.loads((out_happy / "launcher_meta_modal_phase2_step1.json").read_text(encoding="utf-8"))
    assert meta_happy["remote_exception"] is None
    assert meta_happy["remote_rc"] == 0
    assert meta_happy["all_ok"] is True
    assert meta_happy["launcher_rc"] == 0
    assert meta_happy["delta_within_cap"] is True
    assert meta_happy["billing_after_within_cap"] is True
    assert meta_happy["container_check"]["clean"] is True

    # Remote rc == 1 propagation: clean billing & clean containers -> rc == 1 with remote_rc == 1
    rc1_seq = iter(
        [
            {"metered_cost": 20.80, "billed_cost": 0.0},
            [],
            [{"description": modal_p2.DEFAULT_APP_NAME, "state": "stopped", "tasks": 0}],
            {"metered_cost": 20.88, "billed_cost": 0.0},
        ]
    )
    monkeypatch.setattr(modal_p2, "_run_modal_cli_json", lambda *_a, **_kw: next(rc1_seq))
    out_rc1 = tmp_path / "spy_run_rc1"
    handler_calls[0] = 0
    remote_rc_value[0] = 1
    rc_prop = modal_p2.main(
        [
            "--sub-action", "step1",
            "--checkpoint", str(local_ckpt),
            "--expected-stage14b-sha256", ckpt_sha,
            "--out-dir", str(out_rc1),
            "--repo-root", str(_REPO_ROOT),
        ]
    )
    assert rc_prop == 1
    assert handler_calls[0] == 1
    meta_rc1 = json.loads((out_rc1 / "launcher_meta_modal_phase2_step1.json").read_text(encoding="utf-8"))
    assert meta_rc1["remote_rc"] == 1
    assert meta_rc1["remote_exception"] is None
    assert meta_rc1["all_ok"] is False
    assert meta_rc1["launcher_rc"] == 1


def test_modal_phase2_wall_halt_incremental_commit_and_public_dataset_reuse(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    s14b_bytes = b"stage14b-wall-halt"
    s14b_sha = _sha256_bytes(s14b_bytes)
    (vol_root / "inputs" / "stage14b_full_final.pt").write_bytes(s14b_bytes)

    # Public dataset size-matched reuse without prior manifest entry -> 0 uploads + remote verify manifest
    pub_bytes = b"camras-part-bytes"
    pub_sha = _sha256_bytes(pub_bytes)
    (vol_root / "public_datasets").mkdir(parents=True, exist_ok=True)
    (vol_root / "public_datasets" / "camras_iq_10138296.raw.part_4194304").write_bytes(pub_bytes)
    (vol_root / "meta").mkdir(parents=True, exist_ok=True)
    (vol_root / "meta" / "phase1_assets_manifest.json").write_text(
        json.dumps({"assets": [{"remote_rel": "inputs/stage14b_full_final.pt", "sha256": s14b_sha}]}),
        encoding="utf-8",
    )
    local_s14b = tmp_path / "stage14b_full_final.pt"
    local_s14b.write_bytes(s14b_bytes)
    local_pub = tmp_path / "camras_iq_10138296.raw.part_4194304"
    local_pub.write_bytes(pub_bytes)
    specs = [
        {"key": "stage14b", "local_path": local_s14b, "remote_rel": "inputs/stage14b_full_final.pt", "sha256": s14b_sha, "size_bytes": len(s14b_bytes)},
        {"key": "pub0", "local_path": local_pub, "remote_rel": "public_datasets/camras_iq_10138296.raw.part_4194304", "sha256": pub_sha, "size_bytes": len(pub_bytes)},
    ]

    verify_calls = [0]

    def _fake_remote_verify(entries: list[dict[str, Any]]) -> dict[str, Any]:
        verify_calls[0] += 1
        mf = {"schema": "phase2_modal_assets_manifest_v1", "assets": entries}
        (vol_root / "meta" / "phase2_assets_manifest.json").write_text(json.dumps(mf), encoding="utf-8")
        return mf

    reuse_res = modal_p2._sync_assets_to_volume(work_vol=fake_vol, asset_specs=specs, remote_verify_fn=_fake_remote_verify)
    assert reuse_res["uploaded_count"] == 0
    assert reuse_res["skipped_count"] == 2
    assert verify_calls[0] == 1

    # Wall-time halt (wall_cap_s=1000.0 even with delta_cap_usd=1.50) + incremental torch.save commit & hook restore
    monkeypatch.setattr(torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA L4")
    monkeypatch.setattr(torch.cuda, "get_device_properties", lambda _idx=0: types.SimpleNamespace(major=8, minor=9, total_memory=24 * 1024**3))
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: True)
    monkeypatch.setattr(torch.backends.cuda.matmul, "allow_tf32", False)
    monkeypatch.setattr(torch.backends.cudnn, "allow_tf32", False)

    sim_clock = [2000.0]
    monkeypatch.setattr(modal_p2.time, "monotonic", lambda: sim_clock[0])

    orig_save_ref = p2_pre.torch.save
    commits_seen_in_step1: list[int] = []
    ckpt_dir = vol_root / "checkpoints" / "phase2_ssl"
    out_dir = vol_root / "results_phase2"

    def _fake_step1_with_save(argv: Sequence[str] | None = None) -> int:
        ckpt_dir.mkdir(parents=True, exist_ok=True)
        out_dir.mkdir(parents=True, exist_ok=True)
        c0 = fake_vol.commit_calls
        p2_pre.torch.save({"step": 512}, ckpt_dir / "phase2_global_recon_only_s24101_resume.pt")
        commits_seen_in_step1.append(fake_vol.commit_calls - c0)
        p2_pre.write_phase2_sanitized_json(out_dir / "train_summary_global_recon_only_s24101.json", {"total_steps": 2048})
        sim_clock[0] += 450.0
        return 0

    monkeypatch.setattr(p2_pre, "main", _fake_step1_with_save)
    cfg_path = _REPO_ROOT / "research" / "stage14_open_signal" / "configs" / "phase2_ssl_screen.json"
    res = modal_p2._execute_remote_phase2_impl(
        {
            "sub_action": "full_pipeline",
            "action_tag": "phase2_wall_halt",
            "resume": False,
            "work_volume": "stage15-open-signal-work",
            "code_root": str(_REPO_ROOT),
            "work_root": str(vol_root),
            "cfg_remote_path": str(cfg_path),
            "stage14b_remote_path": str(vol_root / "inputs" / "stage14b_full_final.pt"),
            "expected_sha256": s14b_sha,
            "delta_cap_usd": 1.50,
            "rate_usd_per_s": modal_p2.EFFECTIVE_RATE_USD_PER_S,
            "overhead_usd": modal_p2.OVERHEAD_USD,
            "wall_cap_s": 3000.0,
        },
        work_vol=fake_vol,
    )
    assert commits_seen_in_step1 == [1]
    assert p2_pre.torch.save is orig_save_ref
    assert res["overall_rc"] == 0
    assert res["budget_halted_resumable"] is True
    assert res["halted_before_stage"] == "step2"


def test_modal_phase2_calibrated_stage_estimates_and_arm_commit_hook(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    expected_estimates = {
        "step1": 2200.0,
        "step2": 3100.0,
        "step12_eval": 2400.0,
        "step3_recon": 2200.0,
        "step3_op": 3100.0,
        "step3_eval": 1200.0,
        "step4_recon": 2200.0,
        "step4_op": 3100.0,
        "step4_eval": 1300.0,
        "seed2_recon": 2200.0,
        "seed2_op": 3100.0,
        "final_eval_phase2_promotion": 1200.0,
        "final_eval_phase2_heldout_tpl": 2600.0,
        "final_eval_phase2_ssl_eval_proxy": 2600.0,
    }
    assert modal_p2.STAGE_EST_BATCH_S == expected_estimates
    assert modal_p2.DEFAULT_TIMEOUT_S == 6000
    assert modal_p2.MAX_TIMEOUT_S == 6100
    assert modal_p2.MAX_DELTA_CAP_USD == 1.50
    assert modal_p2.DEFAULT_BILLING_CAP_USD == 27.50
    assert modal_p2.ALLOWED_GPUS == ("L4",)

    # BudgetLedger halts cleanly before wall_cap_s=5880s when step12_eval (2400s) starts late
    from research.stage14_open_signal.phase1_5_host_spa import BudgetLedger

    ledger = BudgetLedger(
        max_budget_usd=1.50,
        rate_usd_per_s=modal_p2.EFFECTIVE_RATE_USD_PER_S,
        overhead_usd=modal_p2.OVERHEAD_USD,
        max_wall_time_s=5880.0,
    )
    allowed, _proj = ledger.can_start_batch(
        "step12_eval",
        elapsed_s=3600.0,
        est_batch_s=modal_p2.STAGE_EST_BATCH_S["step12_eval"],
    )
    assert allowed is False

    # _build_eval_cli_argv passes --arm-cache-dir and --resume
    argv = modal_p2._build_eval_cli_argv(
        cand_s1=tmp_path / "c1.pt",
        cand_s2=None,
        s14b_ckpt="/vol_work/inputs/stage14b_full_final.pt",
        expected_sha256="a" * 64,
        out_dir=tmp_path / "results_phase2",
        public_cache_dir=tmp_path / "public_cache",
        extra_arms=[],
        eval_split="phase2_promotion",
        report_stem="phase2_step12_screen_report",
        skip_seed2=True,
        arm_cache_dir=tmp_path / "results_phase2" / "_tmp_phase2_eval_cache",
        resume=True,
    )
    assert "--arm-cache-dir" in argv
    assert str(tmp_path / "results_phase2" / "_tmp_phase2_eval_cache") in argv
    assert "--resume" in argv

    # Per-arm on_arm_complete hook triggers work_vol.commit() and is restored in finally
    import research.stage14_open_signal.phase2_eval as p2_eval

    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    ckpt_dir = vol_root / "checkpoints" / "phase2_ssl"
    out_dir = vol_root / "results_phase2"
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    out_dir.mkdir(parents=True, exist_ok=True)
    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    s14b_bytes = b"stage14b-arm-hook"
    s14b_sha = _sha256_bytes(s14b_bytes)
    (vol_root / "inputs" / "stage14b_full_final.pt").write_bytes(s14b_bytes)

    for arm in ("global_recon_only", "qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch", "global_recon_plus_op"):
        (ckpt_dir / f"phase2_{arm}_s24101_exported.pt").write_bytes(f"ckpt-{arm}".encode("utf-8"))

    monkeypatch.setattr(torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA L4")
    monkeypatch.setattr(
        torch.cuda,
        "get_device_properties",
        lambda _idx=0: types.SimpleNamespace(major=8, minor=9, total_memory=24 * 1024**3),
    )
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: True)
    monkeypatch.setattr(torch.backends.cuda.matmul, "allow_tf32", False)
    monkeypatch.setattr(torch.backends.cudnn, "allow_tf32", False)

    seen_eval_argv: list[str] = []
    commits_during_arms: list[int] = []
    orig_hook_ref = p2_eval.on_arm_complete

    def _fake_eval_with_arm_hook(ev_argv: Sequence[str] | None = None) -> int:
        seen_eval_argv.extend(list(ev_argv or []))
        for idx in range(2):
            c0 = fake_vol.commit_calls
            if callable(p2_eval.on_arm_complete):
                p2_eval.on_arm_complete({"arm_idx": idx})
            commits_during_arms.append(fake_vol.commit_calls - c0)
        return 0

    monkeypatch.setattr(p2_eval, "main", _fake_eval_with_arm_hook)
    cfg_path = _REPO_ROOT / "research" / "stage14_open_signal" / "configs" / "phase2_ssl_screen.json"
    res = modal_p2._execute_remote_phase2_impl(
        {
            "sub_action": "step12_eval",
            "action_tag": "phase2_step12_hook_test",
            "resume": True,
            "work_volume": "stage15-open-signal-work",
            "code_root": str(_REPO_ROOT),
            "work_root": str(vol_root),
            "cfg_remote_path": str(cfg_path),
            "stage14b_remote_path": str(vol_root / "inputs" / "stage14b_full_final.pt"),
            "expected_sha256": s14b_sha,
            "delta_cap_usd": 1.50,
            "rate_usd_per_s": modal_p2.EFFECTIVE_RATE_USD_PER_S,
            "overhead_usd": modal_p2.OVERHEAD_USD,
            "wall_cap_s": 5880.0,
        },
        work_vol=fake_vol,
    )
    assert res["overall_rc"] == 0
    assert commits_during_arms == [1, 1]
    assert "--arm-cache-dir" in seen_eval_argv
    assert str(out_dir / "_tmp_phase2_eval_cache") in seen_eval_argv
    assert "--resume" in seen_eval_argv
    assert p2_eval.on_arm_complete is orig_hook_ref


# ---------------------------------------------------------------------------
# 5. Modal FunctionSourceInfo PACKAGE Check, Pickle Audit & Repo Hygiene
# ---------------------------------------------------------------------------


def test_modal_phase2_package_resolution_pickle_and_hygiene(tmp_path: Path) -> None:
    from modal._serialization import serialize
    from modal._utils.function_utils import FunctionSourceInfo, FunctionSourceInfoType

    info = FunctionSourceInfo(modal_p2._modal_gpu_entry, serialized=False, name_override="_modal_gpu_entry")
    assert info._type == FunctionSourceInfoType.PACKAGE
    assert info.module_name == "research.stage14_open_signal.launch_modal_phase2"

    verify_fn = modal_p2._make_modal_verify_assets_callable("stage15-open-signal-work", "/vol_work")
    payload = serialize(verify_fn)

    # Inspect GLOBAL, INST, and STACK_GLOBAL opcodes (cloudpickle protocol 4 uses STACK_GLOBAL)
    stack: list[Any] = []
    memo: dict[int, Any] = {}
    globals_seen: list[tuple[str, str]] = []
    for op, arg, _pos in pickletools.genops(payload):
        if op.name in ("SHORT_BINUNICODE", "BINUNICODE", "UNICODE", "SHORT_BINSTRING", "BINSTRING", "STRING"):
            stack.append(arg)
        elif op.name == "MEMOIZE":
            if stack:
                memo[len(memo)] = stack[-1]
        elif op.name in ("BINGET", "LONG_BINGET", "GET"):
            stack.append(memo.get(arg))
        elif op.name in ("BINPUT", "LONG_BINPUT", "PUT"):
            if stack:
                memo[arg] = stack[-1]
        elif op.name == "STACK_GLOBAL":
            g_name = stack.pop() if stack else None
            g_mod = stack.pop() if stack else None
            target = f"{g_mod}.{g_name}"
            globals_seen.append(("STACK_GLOBAL", target))
            stack.append(f"<GLOBAL:{target}>")
        elif op.name in ("GLOBAL", "INST"):
            globals_seen.append((op.name, str(arg)))
            stack.append(f"<GLOBAL:{arg}>")
        elif op.name in ("EMPTY_TUPLE", "EMPTY_LIST", "EMPTY_DICT"):
            stack.append(None)
        elif op.name in ("NEWTRUE", "NEWFALSE", "NONE", "BININT", "BININT1", "BININT2", "INT"):
            stack.append(arg)

    assert len(globals_seen) >= 1
    for op_name, g_target in globals_seen:
        assert "research" not in g_target, f"Unexpected research.* {op_name} pickle global: {g_target!r}"
        assert g_target.startswith(("modal._vendor.cloudpickle.", "builtins.")), (
            f"Unexpected {op_name} target in serialized verify_fn: {g_target!r}"
        )

    # Verify zero "research." string constants/names inside verify_fn bytecode itself
    def _walk_code_strings(code_obj: Any) -> list[str]:
        out: list[str] = [str(n) for n in getattr(code_obj, "co_names", ())]
        for c in getattr(code_obj, "co_consts", ()):
            if isinstance(c, str):
                out.append(c)
            elif hasattr(c, "co_consts"):
                out.extend(_walk_code_strings(c))
        return out

    code_strings = _walk_code_strings(verify_fn.__code__)
    assert not any("research." in s for s in code_strings), f"Found research.* string in verify_fn bytecode: {code_strings!r}"

    # Isolated subprocess deserialization without repo root on sys.path / PYTHONPATH and without research in sys.modules
    b64_payload = base64.b64encode(payload).decode("ascii")
    iso_script = (
        "import base64, sys\n"
        f"repo = {str(_REPO_ROOT)!r}\n"
        "sys.path = [p for p in sys.path if repo.lower() not in str(p).lower() and 'em-floatformer' not in str(p).lower()]\n"
        "from modal._serialization import deserialize\n"
        f"fn = deserialize(base64.b64decode({b64_payload!r}), None)\n"
        "assert callable(fn)\n"
        "assert set(fn.__globals__.keys()) <= {'__builtins__', '__file__', '__name__', '__package__'}\n"
        "assert not any(k == 'research' or k.startswith('research.') for k in sys.modules)\n"
    )
    iso_env = {k: v for k, v in os.environ.items() if k.upper() != "PYTHONPATH"}
    cp = subprocess.run(
        [sys.executable, "-c", iso_script],
        cwd=str(tmp_path),
        env=iso_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp.returncode == 0, f"Isolated deserialization failed: stdout={cp.stdout!r}, stderr={cp.stderr!r}"

    files = [
        _REPO_ROOT / "research" / "stage14_open_signal" / "launch_modal_phase2.py",
        _REPO_ROOT / "research" / "stage14_open_signal" / "tests" / "test_launch_modal_phase2.py",
    ]
    hyg = check_hygiene(files, repo_root=_REPO_ROOT)
    assert hyg["hygiene_hits"] == 0, hyg
    for fp in files:
        ci_hyg.scan_file_hygiene(_REPO_ROOT, fp.relative_to(_REPO_ROOT).as_posix())
