"""CPU-safe unit tests for Stage 15 Pilot v2 Modal BF16 launcher (M3B.2b / M3B.2c)."""
from __future__ import annotations

import contextlib
import hashlib
import importlib.metadata
import io
import json
import sys
import types
from pathlib import Path
from typing import Any

import pytest

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import launch_modal_stage15 as modal_launcher
from research.stage14_open_signal import stage15_train as s15_mod
from research.stage14_open_signal.structured_eval import STAGE14B_PRIMARY_FAMILIES
from scripts.ci import verify_manifests_and_hygiene as ci_hyg


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _make_fake_pilot_v2_ext_cache(
    ext_cache: Path,
    cfg: dict[str, Any],
    *,
    create_pub: bool = True,
) -> dict[str, str]:
    s14b_dir = ext_cache / "checkpoints" / "stage14b"
    s14b_dir.mkdir(parents=True, exist_ok=True)
    s14b_bytes = b"fake-stage14b-full-checkpoint-modal"
    (s14b_dir / "stage14b_full_final.pt").write_bytes(s14b_bytes)
    s14b_sha = _sha256_bytes(s14b_bytes)

    v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    v2_dir.mkdir(parents=True, exist_ok=True)
    init_bytes = b"fake-shared-lora-init-modal"
    pilot_bytes = b"fake-pilot-stream-modal"
    bridge_bytes = b"fake-bridge-stream-modal"
    (v2_dir / "stage15_pilot_v2_shared_init.pt").write_bytes(init_bytes)
    (v2_dir / "m3b_pretokenized_stream_manifest.pt").write_bytes(pilot_bytes)
    (v2_dir / "m3b_bridge_pretokenized_stream.pt").write_bytes(bridge_bytes)

    cfg.setdefault("pretrain_artifacts", {})
    cfg["pretrain_artifacts"]["shared_lora_init"] = {
        "filename": "stage15_pilot_v2_shared_init.pt",
        "file_sha256": _sha256_bytes(init_bytes),
    }
    cfg["pretrain_artifacts"]["pilot_stream_manifest"] = {
        "filename": "m3b_pretokenized_stream_manifest.pt",
        "file_sha256": _sha256_bytes(pilot_bytes),
    }
    cfg["pretrain_artifacts"]["bridge_stream_manifest"] = {
        "filename": "m3b_bridge_pretokenized_stream.pt",
        "file_sha256": _sha256_bytes(bridge_bytes),
    }

    if create_pub:
        pub_dir = ext_cache / "public_datasets"
        pub_dir.mkdir(parents=True, exist_ok=True)
        audit_assets = []
        for aid in cfg["training"]["real_iq_train_assets"]:
            fname = modal_launcher._expected_public_asset_filename(str(aid))
            raw = f"asset:{aid}".encode("utf-8")
            (pub_dir / fname).write_bytes(raw)
            audit_assets.append({"asset_id": str(aid), "sha256": _sha256_bytes(raw)})
        m_rep_p = ext_cache / "test_manifests_report.json"
        m_rep_p.write_text(json.dumps({"prefetch_iq_audit": {"assets": audit_assets}}), encoding="utf-8")
        cfg["pretrain_artifacts"]["manifests_report"] = str(m_rep_p)

    return {"s14b_sha": s14b_sha}


class _InMemoryFakeModalVolume:
    """In-memory + disk-backed fake modal.Volume for unit testing idempotent sync & commit."""

    def __init__(self, root_dir: Path) -> None:
        self.root = root_dir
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
        data = p.read_bytes()
        yield data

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


def test_cli_parsing_gpu_validation_timeout_bounds_and_utf8(monkeypatch: pytest.MonkeyPatch) -> None:
    # 1. --sub-action is strictly required
    with pytest.raises(SystemExit):
        modal_launcher.parse_and_validate_args([])

    # 2. All 9 sub-actions parse cleanly with expected defaults
    for sa in modal_launcher.MODAL_SUB_ACTIONS:
        args = modal_launcher.parse_and_validate_args(["--sub-action", sa])
        assert args.mode == "pilot_v2"
        assert args.sub_action == sa
        assert args.gpu == "A100-40GB"
        assert args.timeout_s == 43200
        assert args.save_every_updates == 25
        assert args.pilot_max_wall_s is None
        assert args.out_dir == "research/stage14_open_signal/results_stage15"
        assert args.work_volume == "stage15-open-signal-work"
        assert args.hf_volume == "qwen3-model-cache"
        assert args.app_name == "em-floatformer-stage15-pilot-v2"
        assert args.billing_cap_usd == pytest.approx(27.50)

    assert modal_launcher.parse_and_validate_args(["--sub-action", "select_curve"]).doses is None
    assert modal_launcher.parse_and_validate_args(["--sub-action", "eval_curve"]).doses == "250000,500000,750000"
    assert modal_launcher.parse_and_validate_args(["--sub-action", "diagnostic"]).target_tokens == 250000
    assert modal_launcher.parse_and_validate_args(["--sub-action", "train_arm"]).arm == "arm_a"
    assert modal_launcher.parse_and_validate_args(["--sub-action", "train_arm"]).target_tokens == 750000

    # 3. GPU validation: strictly allow BF16 GPUs, strictly forbid T4 or unknown GPUs
    for good_gpu in ("A100-40GB", "L4", "L40S", "A100-80GB", "H100"):
        a_g = modal_launcher.parse_and_validate_args(["--sub-action", "frozen_baseline", "--gpu", good_gpu])
        assert a_g.gpu == good_gpu
    for bad_gpu in ("T4", "V100", "K80", "a100-40gb"):
        with pytest.raises(SystemExit):
            modal_launcher.parse_and_validate_args(["--sub-action", "frozen_baseline", "--gpu", bad_gpu])
        with pytest.raises(ValueError):
            modal_launcher._validate_gpu_choice(bad_gpu)

    # 4. Timeout bounds: strictly enforce 60 <= timeout_s <= 86400
    assert modal_launcher.parse_and_validate_args(["--sub-action", "frozen_baseline", "--timeout-s", "60"]).timeout_s == 60
    assert modal_launcher.parse_and_validate_args(["--sub-action", "frozen_baseline", "--timeout-s", "86400"]).timeout_s == 86400
    for bad_t in (0, -1, 59, 86401):
        with pytest.raises(ValueError, match="timeout-s"):
            modal_launcher.parse_and_validate_args(["--sub-action", "frozen_baseline", "--timeout-s", str(bad_t)])

    # 5. Legacy volumes rejected
    for leg_vol in ("stage4-results", "stage3d-results", "neural-compiler-results"):
        with pytest.raises(ValueError, match="legacy volume"):
            modal_launcher.parse_and_validate_args(["--sub-action", "frozen_baseline", "--work-volume", leg_vol])
        with pytest.raises(ValueError, match="legacy volume"):
            modal_launcher.parse_and_validate_args(["--sub-action", "frozen_baseline", "--hf-volume", leg_vol])

    # 6. Windows UTF-8 reconfiguration & subprocess env
    raw_out = io.BytesIO()
    gbk_out = io.TextIOWrapper(raw_out, encoding="gbk", errors="strict")
    raw_err = io.BytesIO()
    gbk_err = io.TextIOWrapper(raw_err, encoding="gbk", errors="strict")
    monkeypatch.setattr(sys, "stdout", gbk_out)
    monkeypatch.setattr(sys, "stderr", gbk_err)
    modal_launcher._configure_windows_utf8()
    assert gbk_out.encoding.lower() == "utf-8"
    assert gbk_err.encoding.lower() == "utf-8"
    gbk_out.write("\u2713 modal utf8 ok\n")
    gbk_out.flush()
    assert "\u2713 modal utf8 ok".encode("utf-8") in raw_out.getvalue()
    sub_env = modal_launcher._modal_subprocess_env()
    assert sub_env["PYTHONUTF8"] == "1"
    assert sub_env["PYTHONIOENCODING"] == "utf-8"
    assert sub_env["PYTHONUNBUFFERED"] == "1"


def test_modal_action_tags_and_stage15_argv_mapping() -> None:
    assert modal_launcher._modal_action_tag("sync_assets") == "sync_assets"
    assert modal_launcher._modal_action_tag("frozen_baseline") == "frozen_baseline"
    assert modal_launcher._modal_action_tag("train_arm", arm="arm_a", target_tokens=750000) == "train_arm_arm_a_tok750000"
    assert modal_launcher._modal_action_tag("train_arm", arm="arm_a", target_tokens=1500000) == "train_arm_arm_a_tok1500000"
    assert modal_launcher._modal_action_tag("eval_curve", arm="arm_a", doses="250000") == "eval_curve_arm_a_d250000"
    assert (
        modal_launcher._modal_action_tag("eval_curve", arm="arm_b", doses="750000,250000,500000")
        == "eval_curve_arm_b_d250000_500000_750000"
    )
    assert modal_launcher._modal_action_tag("eval_qual", arm="arm_b", target_tokens=1000000) == "eval_qual_arm_b_tok1000000"
    assert modal_launcher._modal_action_tag("train_bridge", target_tokens=1000000) == "train_bridge_tok1000000"
    assert modal_launcher._modal_action_tag("diagnostic", target_tokens=250000) == "diagnostic_tok250000"

    cfg_remote = "/root/work/research/stage14_open_signal/configs/stage15_pilot_v2.json"
    argv_tr = modal_launcher._build_modal_stage15_argv(
        sub_action="train_arm",
        cfg_remote_path=cfg_remote,
        arm="arm_b",
        target_tokens=750000,
        doses=None,
        pilot_max_wall_s=None,
        save_every_updates=25,
        resume_remote_path="/vol_work/checkpoints/stage15_pilot_v2/stage15_m3b_arm_b_s15002_tok250000.pt",
    )
    assert argv_tr[argv_tr.index("--mode") + 1] == "m3b_train_arm"
    assert argv_tr[argv_tr.index("--config") + 1] == cfg_remote
    assert argv_tr[argv_tr.index("--stage14b-checkpoint") + 1] == "/vol_work/inputs/stage14b_full_final.pt"
    assert argv_tr[argv_tr.index("--output-dir") + 1] == "/vol_work/results_stage15"
    assert argv_tr[argv_tr.index("--checkpoint-dir") + 1] == "/vol_work/checkpoints/stage15_pilot_v2"
    assert argv_tr[argv_tr.index("--public-cache-dir") + 1] == "/vol_work/public_datasets"
    assert argv_tr[argv_tr.index("--shared-lora-init-path") + 1] == "/vol_work/shared_artifacts/stage15_pilot_v2_shared_init.pt"
    assert argv_tr[argv_tr.index("--stream-manifest-path") + 1] == "/vol_work/shared_artifacts/m3b_pretokenized_stream_manifest.pt"
    assert argv_tr[argv_tr.index("--max-wall-s") + 1] == "none"
    assert argv_tr[argv_tr.index("--save-every-updates") + 1] == "25"
    assert "--resume-checkpoint" in argv_tr

    argv_ec = modal_launcher._build_modal_stage15_argv(
        sub_action="eval_curve",
        cfg_remote_path=cfg_remote,
        arm="arm_a",
        target_tokens=750000,
        doses="250000,500000,750000",
        pilot_max_wall_s=None,
        save_every_updates=25,
        frozen_baseline_remote_path="/vol_work/results_stage15/m3b_frozen_baseline.json",
    )
    assert argv_ec[argv_ec.index("--mode") + 1] == "m3b_eval_curve"
    assert argv_ec[argv_ec.index("--frozen-baseline-json") + 1] == "/vol_work/results_stage15/m3b_frozen_baseline.json"

    argv_br = modal_launcher._build_modal_stage15_argv(
        sub_action="train_bridge",
        cfg_remote_path=cfg_remote,
        arm="arm_b",
        target_tokens=1000000,
        doses=None,
        pilot_max_wall_s=None,
        save_every_updates=25,
        arm_b_remote_path="/vol_work/checkpoints/stage15_pilot_v2/stage15_m3b_arm_b_s15002_tok1000000.pt",
        curve_selection_remote_path="/vol_work/results_stage15/pilot_v2_curve_selection.json",
    )
    assert argv_br[argv_br.index("--mode") + 1] == "m3b_train_bridge"
    assert argv_br[argv_br.index("--bridge-manifest-path") + 1] == "/vol_work/shared_artifacts/m3b_bridge_pretokenized_stream.pt"
    assert argv_br[argv_br.index("--curve-selection-json") + 1] == "/vol_work/results_stage15/pilot_v2_curve_selection.json"


def test_preflight_dry_run_select_curve_and_one_shot_panel_guard(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    real_repo = Path(__file__).resolve().parents[3]
    repo = tmp_path / "repo"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    cfg_src = real_repo / "research" / "stage14_open_signal" / "configs" / "stage15_pilot_v2.json"
    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg = json.loads(cfg_src.read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg, create_pub=True)
    cfg_p.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

    monkeypatch.setattr(modal_launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(modal_launcher, "default_external_cache_dir", lambda _r=None: ext_cache)
    monkeypatch.setattr(
        modal_launcher,
        "_import_modal",
        lambda: (_ for _ in ()).throw(AssertionError("Modal SDK must not be called in dry-run or CPU select_curve")),
    )

    # 1. --dry-run exits 0 for frozen_baseline and sync_assets with zero Modal calls
    rc_dry = modal_launcher.main([
        "--sub-action", "frozen_baseline",
        "--dry-run",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ])
    assert rc_dry == 0
    dry_out = json.loads(capsys.readouterr().out)
    assert dry_out["schema"] == "stage15_modal_dry_run_v1"
    assert dry_out["sub_action"] == "frozen_baseline"
    assert dry_out["gpu"] == "A100-40GB"

    rc_dry_sync = modal_launcher.main([
        "--sub-action", "sync_assets",
        "--dry-run",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ])
    assert rc_dry_sync == 0
    sync_out = json.loads(capsys.readouterr().out)
    assert sync_out["total_assets"] == 38

    # 2. select_curve runs locally on CPU and merges Phase 1 + Phase 2 when doses omitted
    res_out = s14_dir / "results_stage15"
    res_out.mkdir(parents=True, exist_ok=True)
    for dose, acc_a, acc_b in (
        (250_000, 0.30, 0.30),
        (500_000, 0.40, 0.40),
        (750_000, 0.55, 0.50),
        (1_000_000, 0.40, 0.85),
    ):
        for arm_name, acc in (("arm_a", acc_a), ("arm_b", acc_b)):
            n_p = 20
            ok_cnt = int(round(acc * n_p))
            fam_scores = {
                fam: {
                    "both_correct_acc": acc,
                    "evidence_swap_acc": 0.10,
                    "frozen_14b_both_correct_acc": 0.20,
                    "frozen_b_current_both_correct_acc": 0.20 if arm_name == "arm_b" else None,
                    "pair_ids": [f"{fam}_{i}" for i in range(n_p)],
                    "stratum_ids": ["st0" if i < 10 else "st1" for i in range(n_p)],
                    "intact_pair_ok": [1 if i < ok_cnt else 0 for i in range(n_p)],
                    "swap_pair_ok": [1 if i < 2 else 0 for i in range(n_p)],
                    "frozen_14b_pair_ok": [1 if i < 4 else 0 for i in range(n_p)],
                    "frozen_b_current_pair_ok": ([1 if i < 4 else 0 for i in range(n_p)] if arm_name == "arm_b" else None),
                }
                for fam in STAGE14B_PRIMARY_FAMILIES
            }
            (res_out / f"m3b_curve_{arm_name}_tok{dose}.json").write_text(
                json.dumps({
                    "schema": "stage15_m3b_curve_dose_v1",
                    "arm": arm_name,
                    "dose_tokens": dose,
                    "family_scores": fam_scores,
                    "ebq_and_gap_probe": {"adapted_write_adapted_read_both_acc": 0.5, "gap_probe": {}},
                }),
                encoding="utf-8",
            )
    assert modal_launcher.main([
        "--sub-action", "select_curve",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ]) == 0
    sel_data = json.loads((res_out / "pilot_v2_curve_selection.json").read_text(encoding="utf-8"))
    assert sel_data["status"] == "CURVE_SELECTED"
    assert sel_data["curve_selection"]["selected_arm"] == "arm_b"
    assert sel_data["curve_selection"]["selected_dose_tokens"] == 1_000_000

    # 3. Conflict / missing / one-shot panel block guards fail loudly (rc=2)
    v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    (v2_dir / "stage15_m3b_arm_b_s15002_tok1000000.pt").write_bytes(b"b-1m")
    (v2_dir / "stage15_m3b_bridge_s15002_tok1000000.pt").write_bytes(b"br-1m")

    # Conflict with selected_arm=arm_b, selected_dose=1000000
    assert modal_launcher.main([
        "--sub-action", "eval_qual",
        "--arm", "arm_a",
        "--target-tokens", "750000",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ]) == 2

    # Already opened qual panel blocks eval_qual
    (res_out / "pilot_v2_opened_panels.json").write_text(
        json.dumps({"schema": "stage15_m3b_opened_panels_v1", "panels": {"qual": {"passed": True}}}),
        encoding="utf-8",
    )
    assert modal_launcher.main([
        "--sub-action", "eval_qual",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ]) == 2

    # Already opened qual_bridge blocks eval_qual_bridge
    (res_out / "pilot_v2_opened_panels.json").write_text(
        json.dumps({"schema": "stage15_m3b_opened_panels_v1", "panels": {"qual_bridge": {"passed": True}}}),
        encoding="utf-8",
    )
    assert modal_launcher.main([
        "--sub-action", "eval_qual_bridge",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ]) == 2

    # Missing file fails preflight
    (ext_cache / "public_datasets" / "cttc_f433_snr0_gaussian.tar.gz").unlink()
    assert modal_launcher.main([
        "--sub-action", "train_arm",
        "--arm", "arm_a",
        "--dry-run",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ]) == 2


def test_modal_image_ignore_rules_and_volume_layout_contract(tmp_path: Path) -> None:
    ops: list[tuple[str, Any]] = []

    class _FakeImage:
        def __init__(self, ops_log: list[tuple[str, Any]]) -> None:
            self._ops = ops_log

        @classmethod
        def debian_slim(cls, *, python_version: str):
            ops.append(("debian_slim", python_version))
            return cls(ops)

        def apt_install(self, *pkgs: str):
            self._ops.append(("apt_install", list(pkgs)))
            return self

        def pip_install(self, *pkgs: str, index_url: str | None = None, extra_options: str = ""):
            self._ops.append(("pip_install", {"pkgs": list(pkgs), "index_url": index_url, "extra_options": extra_options}))
            return self

        def env(self, env_dict: dict[str, str]):
            self._ops.append(("env", dict(env_dict)))
            return self

        def add_local_dir(self, local_path: Path, remote_path: str, *, copy: bool = False, ignore: Sequence[str] = ()):
            self._ops.append(
                ("add_local_dir", {"local_path": Path(local_path), "remote_path": remote_path, "copy": copy, "ignore": list(ignore)})
            )
            return self

    fake_modal = types.SimpleNamespace(Image=_FakeImage)
    repo = Path(__file__).resolve().parents[3]
    modal_launcher._build_modal_image(repo, modal_mod=fake_modal)

    op_names = [o[0] for o in ops]
    assert op_names == ["debian_slim", "apt_install", "pip_install", "pip_install", "pip_install", "env", "add_local_dir", "add_local_dir"]
    assert ops[0][1] == "3.13"
    assert ops[1][1] == ["gcc", "libc6-dev"]
    assert ops[2][1]["pkgs"] == ["torch==2.14.1+cu130"]
    assert ops[2][1]["index_url"] == "https://download.pytorch.org/whl/cu130"
    assert "transformers==5.24.0" in ops[3][1]["pkgs"]
    assert ops[4][1]["pkgs"] == ["fla-core==0.6.1", "flash-linear-attention==0.6.1"]
    assert ops[4][1]["extra_options"] == "--only-binary :all: --no-deps"
    all_pip_pkgs = [p for name, val in ops if name == "pip_install" for p in val["pkgs"]]
    assert all("causal-conv1d" not in p for p in all_pip_pkgs)

    env_map = ops[5][1]
    assert env_map["HF_HOME"] == "/vol_hf"
    assert env_map["HF_HUB_CACHE"] == "/vol_hf/hub"
    assert env_map["STAGE14_PUBLIC_CACHE_DIR"] == "/vol_work"
    assert env_map["PYTHONPATH"] == "/root/work"
    assert env_map["PYTHONUTF8"] == "1"
    assert env_map["PYTHONIOENCODING"] == "utf-8"

    for _, add_kw in ops[6:]:
        assert add_kw["copy"] is False
        for pat in ("__pycache__", ".pytest_cache", "results_stage*", "*.pt", "*.log"):
            assert pat in add_kw["ignore"]
    mounted_remotes = [val["remote_path"] for name, val in ops if name == "add_local_dir"]
    assert mounted_remotes == [
        "/root/work/research/stage14_open_signal",
        "/root/work/research/stage10/common",
    ]


def test_sync_assets_idempotency_and_sha256_verification(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    real_repo = Path(__file__).resolve().parents[3]
    repo = tmp_path / "repo"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    cfg_src = real_repo / "research" / "stage14_open_signal" / "configs" / "stage15_pilot_v2.json"
    cfg = json.loads(cfg_src.read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg, create_pub=True)
    monkeypatch.setattr(modal_launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])

    specs = modal_launcher._collect_locked_assets_spec(repo=repo, cfg=cfg, ext_cache=ext_cache)
    assert len(specs) == 38

    fake_vol = _InMemoryFakeModalVolume(tmp_path / "vol_work")

    # First sync uploads all 38 and verifies SHA-256 remotely
    rep1 = modal_launcher._sync_assets_to_volume(
        work_vol=fake_vol,
        asset_specs=specs,
        force=False,
        remote_verify_fn=lambda entries: modal_launcher._verify_remote_assets_impl(
            entries, work_vol=fake_vol, work_root=fake_vol.root
        ),
    )
    assert rep1["uploaded_count"] == 38
    assert rep1["skipped_count"] == 0
    assert rep1["remote_verified"] is True
    assert fake_vol.commit_calls == 1
    assert (fake_vol.root / "meta" / "assets_manifest.json").is_file()

    # Second sync is completely idempotent (0 uploads)
    fake_vol.uploaded_files.clear()
    rep2 = modal_launcher._sync_assets_to_volume(
        work_vol=fake_vol,
        asset_specs=specs,
        force=False,
        remote_verify_fn=lambda entries: modal_launcher._verify_remote_assets_impl(
            entries, work_vol=fake_vol, work_root=fake_vol.root
        ),
    )
    assert rep2["uploaded_count"] == 0
    assert rep2["skipped_count"] == 38

    # Mutate one remote file size -> re-uploads only that 1 file
    (fake_vol.root / "inputs" / "stage14b_full_final.pt").write_bytes(b"corrupt")
    rep3 = modal_launcher._sync_assets_to_volume(
        work_vol=fake_vol,
        asset_specs=specs,
        force=False,
        remote_verify_fn=lambda entries: modal_launcher._verify_remote_assets_impl(
            entries, work_vol=fake_vol, work_root=fake_vol.root
        ),
    )
    assert rep3["uploaded_count"] == 1
    assert rep3["uploaded"] == ["inputs/stage14b_full_final.pt"]
    assert rep3["skipped_count"] == 37

    # --force-sync-assets re-uploads all 38
    rep4 = modal_launcher._sync_assets_to_volume(
        work_vol=fake_vol,
        asset_specs=specs,
        force=True,
        remote_verify_fn=lambda entries: modal_launcher._verify_remote_assets_impl(
            entries, work_vol=fake_vol, work_root=fake_vol.root
        ),
    )
    assert rep4["uploaded_count"] == 38

    # Remote SHA mismatch raises RuntimeError
    (fake_vol.root / "inputs" / "stage14b_full_final.pt").write_bytes(b"x" * specs[0]["size_bytes"])
    with pytest.raises(RuntimeError, match="SHA-256 mismatch"):
        modal_launcher._verify_remote_assets_impl(
            [{"key": s["key"], "remote_rel": s["remote_rel"], "sha256": s["sha256"], "size_bytes": s["size_bytes"]} for s in specs],
            work_vol=fake_vol,
            work_root=fake_vol.root,
        )


def test_rolling_commit_wrapper_and_sync_back_sanitization(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import torch

    work_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(work_root)
    tmp_log_dir = tmp_path / "tmp_logs"

    # 1. T4 rejection check
    monkeypatch.setattr(torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "Tesla T4")
    monkeypatch.setattr(torch.cuda, "get_device_properties", lambda _idx=0: types.SimpleNamespace(major=7, minor=5, total_memory=16 * 1024**3))
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: False)

    t4_res = modal_launcher._execute_remote_pilot_v2_impl(
        {
            "sub_action": "frozen_baseline",
            "action_tag": "frozen_baseline",
            "cfg_remote_path": str(Path(__file__).resolve().parents[1] / "configs" / "stage15_pilot_v2.json"),
            "stage15_argv": ["--mode", "m3b_frozen_baseline"],
        },
        work_vol=fake_vol,
        work_root=work_root,
        code_root=Path(__file__).resolve().parents[3],
        tmp_log_dir=tmp_log_dir,
        skip_dispatch_probe=True,
    )
    assert t4_res["overall_rc"] == 1
    run_log_txt = (work_root / "results_stage15" / "run_frozen_baseline.log").read_text(encoding="utf-8")
    assert "non-T4" in run_log_txt

    # 2. Valid A100 BF16 + pinned stack + rolling commit wrapper on checkpoint & TimeoutError
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _idx=0: "NVIDIA A100-SXM4-80GB")
    monkeypatch.setattr(torch.cuda, "get_device_properties", lambda _idx=0: types.SimpleNamespace(major=8, minor=0, total_memory=80 * 1024**3))
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: True)
    monkeypatch.setattr(torch, "__version__", "2.14.1+cu130")
    monkeypatch.setattr(torch.version, "cuda", "13.0")

    fake_tf = types.ModuleType("transformers")
    fake_tf.__version__ = "5.24.0"
    monkeypatch.setitem(sys.modules, "transformers", fake_tf)
    monkeypatch.setattr(
        importlib.metadata,
        "version",
        lambda name: "0.6.1" if name in ("fla-core", "flash-linear-attention") else "0.0.0",
    )

    def _fake_dist(name: str):
        if name == "causal-conv1d":
            raise importlib.metadata.PackageNotFoundError(name)
        return types.SimpleNamespace(version="0.6.1")

    monkeypatch.setattr(importlib.metadata, "distribution", _fake_dist)

    ckpt_payload = b"synthetic-checkpoint-payload-for-rolling-commit"
    synthetic_leak = "LeakPath " + "Z" + ":/" + "Us" + "ers/FakeOperator/secret.txt " + "ops" + "@" + "example.org"
    orig_save = s15_mod._save_m3b_full_checkpoint
    orig_write = s15_mod._write_sanitized_json

    def _fake_save_ckpt(ckpt_p: Path, **_kw):
        ckpt_p.parent.mkdir(parents=True, exist_ok=True)
        ckpt_p.write_bytes(ckpt_payload)
        return {"filename": ckpt_p.name}

    def _fake_s15_main(argv: list[str]) -> int:
        # Exercise wrapped checkpoint save & wrapped json write, then raise TimeoutError
        s15_mod._save_m3b_full_checkpoint(work_root / "checkpoints" / "stage15_pilot_v2" / "stage15_m3b_arm_a_s15002_tok250000.pt")
        s15_mod._write_sanitized_json(work_root / "results_stage15" / "m3b_train_arm_a_tok250000.json", {"note": synthetic_leak})
        print(synthetic_leak)
        raise TimeoutError("soft wall stop")

    monkeypatch.setattr(s15_mod, "_save_m3b_full_checkpoint", _fake_save_ckpt)
    monkeypatch.setattr(s15_mod, "main", _fake_s15_main)

    cfg_local = Path(__file__).resolve().parents[1] / "configs" / "stage15_pilot_v2.json"
    fake_vol.commit_calls = 0
    res_ok = modal_launcher._execute_remote_pilot_v2_impl(
        {
            "sub_action": "train_arm",
            "action_tag": "train_arm_arm_a_tok750000",
            "cfg_remote_path": str(cfg_local),
            "stage15_argv": ["--mode", "m3b_train_arm"],
        },
        work_vol=fake_vol,
        work_root=work_root,
        code_root=Path(__file__).resolve().parents[3],
        tmp_log_dir=tmp_log_dir,
        skip_dispatch_probe=True,
    )
    assert res_ok["overall_rc"] == 124
    # Commits: wheel_info + checkpoint_saved + json_written + finally == 4
    assert fake_vol.commit_calls == 4
    assert (work_root / "meta" / "staged_ckpts_sha256.json").is_file()
    # Monkeypatches cleanly restored
    assert s15_mod._save_m3b_full_checkpoint is _fake_save_ckpt
    assert s15_mod._write_sanitized_json is orig_write

    # 3. Local sync-back verifies SHA-256 and sanitizes logs/JSONs
    local_out = tmp_path / "local_out"
    local_ext_v2 = tmp_path / "local_ext_v2"
    sync_back = modal_launcher._sync_outputs_from_volume(
        work_vol=fake_vol,
        out_dir=local_out,
        ext_v2_dir=local_ext_v2,
        action_tag="train_arm_arm_a_tok750000",
    )
    assert sync_back["manifest_present"] is True
    assert sync_back["remote_rc"] == 124
    assert len(sync_back["synced_checkpoints"]) == 1
    assert sync_back["synced_checkpoints"][0]["verified"] is True
    assert (local_ext_v2 / "stage15_m3b_arm_a_s15002_tok250000.pt").read_bytes() == ckpt_payload
    assert check_hygiene(
        [
            local_out / "run_train_arm_arm_a_tok750000.log",
            local_out / "m3b_train_arm_a_tok250000.json",
        ],
        repo_root=tmp_path,
    )["hygiene_hits"] == 0

    # Second sync skips unchanged local checkpoint
    sync_back2 = modal_launcher._sync_outputs_from_volume(
        work_vol=fake_vol,
        out_dir=local_out,
        ext_v2_dir=local_ext_v2,
        action_tag="train_arm_arm_a_tok750000",
    )
    assert sync_back2["synced_checkpoints"][0]["skipped_already_local"] is True

    # 4. End-to-end main() fails loudly (rc=1) when checkpoint-producing train_arm returns rc=0 with no checkpoints
    real_repo = Path(__file__).resolve().parents[3]
    repo = tmp_path / "repo_e2e"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    cfg_src = real_repo / "research" / "stage14_open_signal" / "configs" / "stage15_pilot_v2.json"
    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg_e2e = json.loads(cfg_src.read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache_e2e"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg_e2e, create_pub=True)
    cfg_p.write_text(json.dumps(cfg_e2e, indent=2), encoding="utf-8")

    monkeypatch.setattr(modal_launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(modal_launcher, "default_external_cache_dir", lambda _r=None: ext_cache)

    empty_vol = _InMemoryFakeModalVolume(tmp_path / "empty_vol")

    class _FakeModalModule:
        class Image:
            @classmethod
            def debian_slim(cls, **_kw):
                return cls()

            def apt_install(self, *_a, **_kw):
                return self

            def pip_install(self, *_a, **_kw):
                return self

            def env(self, *_a, **_kw):
                return self

            def add_local_dir(self, *_a, **_kw):
                return self

        class Volume:
            @staticmethod
            def from_name(name: str, **_kw):
                return empty_vol

        class App:
            def __init__(self, _name: str) -> None:
                pass

            def function(self, **_kw):
                def _dec(fn):
                    return types.SimpleNamespace(
                        remote=lambda _pay: (
                            (empty_vol.root / "results_stage15").mkdir(parents=True, exist_ok=True),
                            (empty_vol.root / "results_stage15" / "dispatch_assertion_train_arm_arm_a_tok750000.json").write_text('{"passed":true}', encoding="utf-8"),
                            (empty_vol.root / "results_stage15" / "_ckpt_sync_manifest_train_arm_arm_a_tok750000.json").write_text('{"overall_rc":0,"checkpoints":[]}', encoding="utf-8"),
                            {"overall_rc": 0},
                        )[-1]
                    )
                return _dec

            def run(self):
                return contextlib.nullcontext()

        @staticmethod
        def enable_output():
            return contextlib.nullcontext()

    monkeypatch.setattr(modal_launcher, "_import_modal", lambda: _FakeModalModule)
    monkeypatch.setattr(
        modal_launcher,
        "_run_modal_cli_json",
        lambda _exe, args, **_kw: [] if args[0] in ("container", "app") else {},
    )
    rc_empty_ckpt = modal_launcher.main([
        "--sub-action", "train_arm",
        "--arm", "arm_a",
        "--skip-billing-check",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ])
    assert rc_empty_ckpt == 1
    meta_empty = json.loads(
        (s14_dir / "results_stage15" / "launcher_meta_modal_train_arm_arm_a_tok750000.json").read_text(encoding="utf-8")
    )
    assert meta_empty["remote_rc"] == 0
    assert meta_empty["ckpt_sync_manifest_present"] is True
    assert meta_empty["nonempty_checkpoints_ok"] is False


def test_billing_guardrail_container_check_and_repo_hygiene(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # 1. Billing parser handles volume storage offset accurately
    live_sample = {
        "metered_cost": "0.87164980",
        "billed_cost": "0E-8",
        "adjustments": {"free_storage": "-0.87164980", "credits": "-0E-8"},
        "metered_cost_breakdown": {"volumes": "0.87164980", "network_egress": "0E-8", "llm_tokens": "0E-8"},
    }
    parsed_zero = modal_launcher._parse_modal_billing_summary(live_sample)
    assert parsed_zero["compute_spend_usd"] == 0.0

    monkeypatch.setattr(
        modal_launcher,
        "_run_modal_cli_json",
        lambda _exe, args, **_kw: live_sample if args[0] == "billing" else [],
    )
    ok_bill = modal_launcher._check_modal_billing_guardrail("modal", cap_usd=27.50)
    assert ok_bill["within_cap"] is True

    over_cap = {
        "metered_cost": "28.37164980",
        "billed_cost": "0E-8",
        "adjustments": {"free_storage": "-0.87164980"},
        "metered_cost_breakdown": {"volumes": "0.87164980"},
    }
    monkeypatch.setattr(modal_launcher, "_run_modal_cli_json", lambda _exe, args, **_kw: over_cap)
    with pytest.raises(RuntimeError, match="cap"):
        modal_launcher._check_modal_billing_guardrail("modal", cap_usd=27.50)

    over_billed = {
        "billed_cost": "27.50",
        "metered_cost": "0",
        "metered_cost_breakdown": {"volumes": "0"},
    }
    monkeypatch.setattr(modal_launcher, "_run_modal_cli_json", lambda _exe, args, **_kw: over_billed)
    with pytest.raises(RuntimeError, match="cap"):
        modal_launcher._check_modal_billing_guardrail("modal", cap_usd=27.50)

    # 2. Container list & app list check catches lingering containers/apps
    def _fake_cli(_exe, args, **_kw):
        if args[0] == "container":
            return [{"Container ID": "ta-123"}]
        return [{"description": "em-floatformer-stage15-pilot-v2", "state": "ephemeral", "tasks": "1"}]

    monkeypatch.setattr(modal_launcher, "_run_modal_cli_json", _fake_cli)
    c_dirty = modal_launcher._check_zero_lingering_containers("modal", app_name="em-floatformer-stage15-pilot-v2")
    assert c_dirty["clean"] is False
    assert c_dirty["lingering_containers"] == 1
    assert c_dirty["lingering_apps"] == 1

    monkeypatch.setattr(
        modal_launcher,
        "_run_modal_cli_json",
        lambda _exe, args, **_kw: [] if args[0] == "container" else [{"description": "em-floatformer-stage15-pilot-v2", "state": "stopped", "tasks": "0"}],
    )
    c_clean = modal_launcher._check_zero_lingering_containers("modal", app_name="em-floatformer-stage15-pilot-v2")
    assert c_clean["clean"] is True

    # 3. Repository hygiene & CI scan check on both new files
    repo = Path(__file__).resolve().parents[3]
    new_files = [
        repo / "research" / "stage14_open_signal" / "launch_modal_stage15.py",
        repo / "research" / "stage14_open_signal" / "tests" / "test_m3b_modal_launcher.py",
    ]
    hyg = check_hygiene(new_files, repo_root=repo)
    assert hyg["hygiene_hits"] == 0, hyg
    for fp in new_files:
        ci_hyg.scan_file_hygiene(repo, fp.relative_to(repo).as_posix())


def test_modal_serialization_function_source_info_and_isolated_sync_assets(tmp_path: Path) -> None:
    import importlib.util
    import pickletools
    import subprocess
    from modal._serialization import serialize
    from modal._utils.function_utils import FunctionSourceInfo, FunctionSourceInfoType
    from modal_proto import api_pb2

    # 1. _build_sync_image matches host Python major.minor; _build_modal_image keeps 3.13
    sync_ops: list[tuple[str, Any]] = []

    class _FakeSyncImg:
        @classmethod
        def debian_slim(cls, *, python_version: str):
            sync_ops.append(("debian_slim", python_version))
            return cls()

        def env(self, env_dict: dict[str, str]):
            sync_ops.append(("env", dict(env_dict)))
            return self

    modal_launcher._build_sync_image(Path("."), modal_mod=types.SimpleNamespace(Image=_FakeSyncImg))
    expected_py = f"{sys.version_info.major}.{sys.version_info.minor}"
    assert sync_ops[0] == ("debian_slim", expected_py)

    # 2. _modal_gpu_entry resolves as PACKAGE (zero CodeType) under both module import and __main__
    info_imp = FunctionSourceInfo(modal_launcher._modal_gpu_entry, serialized=False, name_override="_modal_gpu_entry")
    assert info_imp._type == FunctionSourceInfoType.PACKAGE
    assert info_imp.module_name == "research.stage14_open_signal.launch_modal_stage15"
    assert info_imp.implementation_name == "_modal_gpu_entry"
    assert info_imp.is_serialized() is False
    assert info_imp.get_definition_type() == api_pb2.Function.DEFINITION_TYPE_FILE

    src_p = Path(modal_launcher.__file__).resolve()
    main_mod = types.ModuleType("__main__")
    main_mod.__file__ = str(src_p)
    main_mod.__package__ = "research.stage14_open_signal"
    main_mod.__spec__ = importlib.util.find_spec("research.stage14_open_signal.launch_modal_stage15")
    orig_main = sys.modules["__main__"]
    sys.modules["__main__"] = main_mod
    try:
        src_txt = src_p.read_text(encoding="utf-8").rsplit('if __name__ == "__main__":', 1)[0]
        exec(compile(src_txt, str(src_p), "exec"), main_mod.__dict__)
        info_main = FunctionSourceInfo(main_mod._modal_gpu_entry, serialized=False, name_override="_modal_gpu_entry")
        assert info_main._type == FunctionSourceInfoType.PACKAGE
        assert info_main.module_name == "research.stage14_open_signal.launch_modal_stage15"
        assert info_main.implementation_name == "_modal_gpu_entry"
        assert info_main.is_serialized() is False
        assert info_main.get_definition_type() == api_pb2.Function.DEFINITION_TYPE_FILE
        main_verify_fn = main_mod._make_modal_verify_assets_callable("stage15-open-signal-work", str(tmp_path / "vol_work"))
        payload_main = serialize(main_verify_fn)
    finally:
        sys.modules["__main__"] = orig_main

    # 3. _make_modal_verify_assets_callable emits zero research.* import opcodes and executes in isolated python -I
    imp_verify_fn = modal_launcher._make_modal_verify_assets_callable("stage15-open-signal-work", str(tmp_path / "vol_work"))
    payload_imp = serialize(imp_verify_fn)
    for label, pay in (("imported", payload_imp), ("__main__", payload_main)):
        ops = list(pickletools.genops(pay))
        for idx, (op, arg, _pos) in enumerate(ops):
            if op.name == "STACK_GLOBAL":
                prev_strs = [str(ops[j][1]) for j in range(max(0, idx - 4), idx) if isinstance(ops[j][1], str)]
                assert not any("research" in s for s in prev_strs), f"{label} STACK_GLOBAL referenced research: {prev_strs}"
            elif op.name in ("GLOBAL", "INST"):
                assert "research" not in str(arg), f"{label} {op.name} referenced research: {arg}"

    vol_root = tmp_path / "vol_work"
    (vol_root / "inputs").mkdir(parents=True, exist_ok=True)
    asset_data = b"isolated-sync-asset-bytes"
    (vol_root / "inputs" / "sample.bin").write_bytes(asset_data)
    pkl_p = tmp_path / "sync_verify.pkl"
    pkl_p.write_bytes(payload_main)
    entries_json = json.dumps([
        {
            "key": "sample",
            "remote_rel": "inputs/sample.bin",
            "sha256": _sha256_bytes(asset_data),
            "size_bytes": len(asset_data),
        }
    ])
    iso_script = (
        "import json, sys, types; "
        "from modal._serialization import deserialize; "
        "sys.modules['modal'] = types.SimpleNamespace(Volume=types.SimpleNamespace(from_name=lambda *_a, **_kw: types.SimpleNamespace(reload=lambda: None, commit=lambda: None))); "
        f"fn = deserialize(open(r'{pkl_p}', 'rb').read(), None); "
        f"res = fn(json.loads({entries_json!r})); "
        "assert res['total_files'] == 1; "
        "print('ISOLATED_SYNC_EXEC_OK')"
    )
    cp = subprocess.run(
        [sys.executable, "-I", "-c", iso_script],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp.returncode == 0, f"Isolated -I failed: {cp.stdout}\n{cp.stderr}"
    assert "ISOLATED_SYNC_EXEC_OK" in cp.stdout
    assert (vol_root / "meta" / "assets_manifest.json").is_file()


def test_bidirectional_resume_checkpoint_pull_and_priority(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    import torch

    vol_root = tmp_path / "vol_work"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    vol_ckpt_dir = vol_root / "checkpoints" / "stage15_pilot_v2"
    vol_ckpt_dir.mkdir(parents=True, exist_ok=True)
    ext_v2_dir = tmp_path / "ext_v2"
    ext_v2_dir.mkdir(parents=True, exist_ok=True)

    vol_roll = vol_ckpt_dir / "stage15_m3b_arm_a_s15002_rolling_resume.pt"
    local_roll = ext_v2_dir / "stage15_m3b_arm_a_s15002_rolling_resume.pt"

    # Case 1: Volume rolling_resume (600k) > Local rolling_resume (300k) -> Volume overwrites local
    torch.save({"processed_student_tokens": 600_000, "tag": "vol_600k"}, vol_roll)
    torch.save({"processed_student_tokens": 300_000, "tag": "loc_300k"}, local_roll)
    pulled1 = modal_launcher._pull_newer_volume_resume_checkpoints(
        work_vol=fake_vol, ext_v2_dir=ext_v2_dir, arm_tag="arm_a", seed=15002
    )
    assert pulled1 == ["stage15_m3b_arm_a_s15002_rolling_resume.pt"]
    assert torch.load(local_roll, map_location="cpu", weights_only=False)["processed_student_tokens"] == 600_000

    # Case 2: Local rolling_resume (600k) > Volume rolling_resume (300k) -> Local is preserved!
    torch.save({"processed_student_tokens": 300_000, "tag": "vol_300k"}, vol_roll)
    torch.save({"processed_student_tokens": 600_000, "tag": "loc_600k"}, local_roll)
    pulled2 = modal_launcher._pull_newer_volume_resume_checkpoints(
        work_vol=fake_vol, ext_v2_dir=ext_v2_dir, arm_tag="arm_a", seed=15002
    )
    assert pulled2 == []
    assert torch.load(local_roll, map_location="cpu", weights_only=False)["processed_student_tokens"] == 600_000

    # Case 3: Corrupt local tok250000.pt replaced by valid Volume tok250000.pt
    vol_tok = vol_ckpt_dir / "stage15_m3b_arm_a_s15002_tok250000.pt"
    local_tok = ext_v2_dir / "stage15_m3b_arm_a_s15002_tok250000.pt"
    torch.save({"processed_student_tokens": 250_000, "tag": "valid_tok"}, vol_tok)
    local_tok.write_bytes(b"corrupt-truncated-bytes")
    pulled3 = modal_launcher._pull_newer_volume_resume_checkpoints(
        work_vol=fake_vol, ext_v2_dir=ext_v2_dir, arm_tag="arm_a", seed=15002
    )
    assert pulled3 == ["stage15_m3b_arm_a_s15002_tok250000.pt"]
    assert torch.load(local_tok, map_location="cpu", weights_only=False)["processed_student_tokens"] == 250_000

    # Case 4: Full main() --resume preserves local 600k rolling_resume.pt over Volume 300k and passes it in stage15_argv
    real_repo = Path(__file__).resolve().parents[3]
    repo = tmp_path / "repo_res"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    cfg = json.loads((real_repo / "research" / "stage14_open_signal" / "configs" / "stage15_pilot_v2.json").read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache_res"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg, create_pub=True)
    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg_p.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

    ext_cache_v2 = ext_cache / "checkpoints" / "stage15_pilot_v2"
    torch.save({"processed_student_tokens": 600_000, "tag": "loc_600k"}, ext_cache_v2 / "stage15_m3b_arm_a_s15002_rolling_resume.pt")
    captured_payloads: list[dict[str, Any]] = []

    class _FakeModalResume:
        class Image:
            @classmethod
            def debian_slim(cls, **_kw):
                return cls()
            def apt_install(self, *_a, **_kw):
                return self
            def pip_install(self, *_a, **_kw):
                return self
            def env(self, *_a, **_kw):
                return self
            def add_local_dir(self, *_a, **_kw):
                return self
        class Volume:
            @staticmethod
            def from_name(_n: str, **_kw):
                return fake_vol
        class App:
            def __init__(self, _n: str) -> None:
                pass
            def function(self, **_kw):
                def _dec(_fn):
                    def _remote(pay):
                        captured_payloads.append(pay)
                        (fake_vol.root / "results_stage15").mkdir(parents=True, exist_ok=True)
                        (fake_vol.root / "results_stage15" / "dispatch_assertion_train_arm_arm_a_tok750000.json").write_text('{"passed":true}', encoding="utf-8")
                        (fake_vol.root / "results_stage15" / "_ckpt_sync_manifest_train_arm_arm_a_tok750000.json").write_text('{"overall_rc":124,"checkpoints":[]}', encoding="utf-8")
                        return {"overall_rc": 124}
                    return types.SimpleNamespace(remote=_remote)
                return _dec
            def run(self):
                return contextlib.nullcontext()
        @staticmethod
        def enable_output():
            return contextlib.nullcontext()

    monkeypatch.setattr(modal_launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(modal_launcher, "default_external_cache_dir", lambda _r=None: ext_cache)
    monkeypatch.setattr(modal_launcher, "_import_modal", lambda: _FakeModalResume)
    monkeypatch.setattr(modal_launcher, "_run_modal_cli_json", lambda _e, a, **_kw: [] if a[0] in ("container", "app") else {})

    rc_res = modal_launcher.main([
        "--sub-action", "train_arm", "--arm", "arm_a", "--resume", "--skip-billing-check",
        "--repo-root", str(repo), "--config", str(cfg_p),
    ])
    assert rc_res == 124
    assert captured_payloads
    assert "stage15_m3b_arm_a_s15002_rolling_resume.pt" in captured_payloads[0]["stage15_argv"][captured_payloads[0]["stage15_argv"].index("--resume-checkpoint") + 1]
    assert torch.load(ext_cache_v2 / "stage15_m3b_arm_a_s15002_rolling_resume.pt", map_location="cpu", weights_only=False)["processed_student_tokens"] == 600_000


def test_staged_ckpts_sha_reuse_equal_size_json_arm_filter_tee_sync_only_and_dispatch_hook(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import torch

    # 1. meta/staged_ckpts_sha256.json reuse + equal-size modified state JSON re-upload
    vol_root = tmp_path / "vol_state"
    fake_vol = _InMemoryFakeModalVolume(vol_root)
    local_out = tmp_path / "out"
    local_out.mkdir(parents=True, exist_ok=True)
    ckpt_p = tmp_path / "stage15_m3b_arm_b_s15002_tok750000.pt"
    ckpt_p.write_bytes(b"multi-gb-placeholder-ckpt")
    sel_p = local_out / "pilot_v2_curve_selection.json"
    sel_p.write_text('{"status":"PHASE_1_FAIL","v":"AAAA"}', encoding="utf-8")

    s1 = modal_launcher._sync_local_state_to_volume(
        work_vol=fake_vol, out_dir=local_out, sub_action="diagnostic",
        stage_ckpts=[ckpt_p], curve_sel_local=sel_p,
    )
    assert "checkpoints/stage15_pilot_v2/stage15_m3b_arm_b_s15002_tok750000.pt" in s1["uploaded_paths"]
    assert "results_stage15/pilot_v2_curve_selection.json" in s1["uploaded_paths"]
    assert "meta/staged_ckpts_sha256.json" in s1["uploaded_paths"]
    assert (vol_root / "meta" / "staged_ckpts_sha256.json").is_file()

    # Second call with unchanged files uploads nothing
    s2 = modal_launcher._sync_local_state_to_volume(
        work_vol=fake_vol, out_dir=local_out, sub_action="diagnostic",
        stage_ckpts=[ckpt_p], curve_sel_local=sel_p,
    )
    assert s2["uploaded_paths"] == []

    # Modify state JSON with EXACT SAME byte length -> re-uploads ONLY the state JSON
    new_json = '{"status":"PHASE_2_PASS","v":"BBBB"}'
    assert len(new_json.encode("utf-8")) == sel_p.stat().st_size
    sel_p.write_text(new_json, encoding="utf-8")
    s3 = modal_launcher._sync_local_state_to_volume(
        work_vol=fake_vol, out_dir=local_out, sub_action="diagnostic",
        stage_ckpts=[ckpt_p], curve_sel_local=sel_p,
    )
    assert s3["uploaded_paths"] == ["results_stage15/pilot_v2_curve_selection.json"]

    # 2. _TeeTextStream.writable() & .encoding
    buf = io.StringIO()
    log_file = tmp_path / "tee.log"
    with log_file.open("w", encoding="utf-8") as lfp:
        tee = modal_launcher._TeeTextStream(buf, lfp)
        assert tee.writable() is True
        assert tee.encoding == "utf-8"
        tee.write("hello tee\n")
    assert "hello tee" in buf.getvalue()
    assert "hello tee" in log_file.read_text(encoding="utf-8")

    # 3. Mocked _run_container_dispatch_and_bypass_probe invocation inside _execute_remote_pilot_v2_impl
    monkeypatch.setattr(torch.cuda, "is_available", lambda: True)
    monkeypatch.setattr(torch.cuda, "get_device_name", lambda _i=0: "NVIDIA L4")
    monkeypatch.setattr(torch.cuda, "get_device_properties", lambda _i=0: types.SimpleNamespace(major=8, minor=9, total_memory=24 * 1024**3))
    monkeypatch.setattr(torch.cuda, "is_bf16_supported", lambda **_kw: True)
    monkeypatch.setattr(torch, "__version__", "2.14.1+cu130")
    monkeypatch.setattr(torch.version, "cuda", "13.0")
    fake_tf = types.ModuleType("transformers")
    fake_tf.__version__ = "5.24.0"
    monkeypatch.setitem(sys.modules, "transformers", fake_tf)
    monkeypatch.setattr(importlib.metadata, "version", lambda n: "0.6.1" if n in ("fla-core", "flash-linear-attention") else "0.0.0")
    monkeypatch.setattr(importlib.metadata, "distribution", lambda n: (_ for _ in ()).throw(importlib.metadata.PackageNotFoundError(n)) if n == "causal-conv1d" else types.SimpleNamespace(version="0.6.1"))

    probe_calls: list[dict[str, Any]] = []
    monkeypatch.setattr(
        modal_launcher,
        "_run_container_dispatch_and_bypass_probe",
        lambda **kw: (probe_calls.append(kw), {"schema": "stage15_modal_dispatch_assertion_v1", "passed": True})[-1],
    )
    monkeypatch.setattr(s15_mod, "main", lambda _argv: 0)
    exec_vol = _InMemoryFakeModalVolume(tmp_path / "exec_vol")
    res_probe = modal_launcher._execute_remote_pilot_v2_impl(
        {
            "sub_action": "frozen_baseline",
            "action_tag": "frozen_baseline",
            "cfg_remote_path": str(Path(__file__).resolve().parents[1] / "configs" / "stage15_pilot_v2.json"),
            "stage15_argv": ["--mode", "m3b_frozen_baseline"],
        },
        work_vol=exec_vol,
        work_root=exec_vol.root,
        code_root=Path(__file__).resolve().parents[3],
        tmp_log_dir=tmp_path / "exec_logs",
        skip_dispatch_probe=False,
    )
    assert res_probe["overall_rc"] == 0
    assert len(probe_calls) == 1
    assert probe_calls[0]["sub_action"] == "frozen_baseline"

    # 4. Arm-filtered nonempty_ckpt_ok + --sync-outputs-only
    real_repo = Path(__file__).resolve().parents[3]
    repo = tmp_path / "repo_arm_filter"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    cfg_af = json.loads((real_repo / "research" / "stage14_open_signal" / "configs" / "stage15_pilot_v2.json").read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache_af"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg_af, create_pub=True)
    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg_p.write_text(json.dumps(cfg_af, indent=2), encoding="utf-8")

    af_vol = _InMemoryFakeModalVolume(tmp_path / "af_vol")
    (af_vol.root / "checkpoints" / "stage15_pilot_v2").mkdir(parents=True, exist_ok=True)
    (af_vol.root / "checkpoints" / "stage15_pilot_v2" / "stage15_m3b_arm_a_s15002_tok250000.pt").write_bytes(b"leftover-arm-a")
    (af_vol.root / "results_stage15").mkdir(parents=True, exist_ok=True)
    (af_vol.root / "results_stage15" / "dispatch_assertion_train_arm_arm_b_tok750000.json").write_text('{"passed":true}', encoding="utf-8")
    (af_vol.root / "results_stage15" / "_ckpt_sync_manifest_train_arm_arm_b_tok750000.json").write_text('{"overall_rc":0,"checkpoints":[]}', encoding="utf-8")

    class _FakeModalAF:
        class Image:
            @classmethod
            def debian_slim(cls, **_kw):
                return cls()
            def apt_install(self, *_a, **_kw):
                return self
            def pip_install(self, *_a, **_kw):
                return self
            def env(self, *_a, **_kw):
                return self
            def add_local_dir(self, *_a, **_kw):
                return self
        class Volume:
            @staticmethod
            def from_name(_n: str, **_kw):
                return af_vol
        class App:
            def __init__(self, _n: str) -> None:
                pass
            def function(self, **_kw):
                return lambda _f: types.SimpleNamespace(remote=lambda _p: {"overall_rc": 0})
            def run(self):
                return contextlib.nullcontext()
        @staticmethod
        def enable_output():
            return contextlib.nullcontext()

    monkeypatch.setattr(modal_launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(modal_launcher, "default_external_cache_dir", lambda _r=None: ext_cache)
    monkeypatch.setattr(modal_launcher, "_import_modal", lambda: _FakeModalAF)
    monkeypatch.setattr(modal_launcher, "_run_modal_cli_json", lambda _e, a, **_kw: [] if a[0] in ("container", "app") else {})

    rc_af = modal_launcher.main([
        "--sub-action", "train_arm", "--arm", "arm_b", "--skip-billing-check",
        "--repo-root", str(repo), "--config", str(cfg_p),
    ])
    assert rc_af == 1
    meta_af = json.loads((s14_dir / "results_stage15" / "launcher_meta_modal_train_arm_arm_b_tok750000.json").read_text(encoding="utf-8"))
    assert meta_af["nonempty_checkpoints_ok"] is False

    # --sync-outputs-only succeeds without invoking App
    (af_vol.root / "results_stage15" / "m3b_frozen_baseline.json").write_text('{"ok":true}', encoding="utf-8")
    rc_sync_only = modal_launcher.main([
        "--sub-action", "frozen_baseline", "--sync-outputs-only",
        "--repo-root", str(repo), "--config", str(cfg_p),
    ])
    assert rc_sync_only == 0
    assert (s14_dir / "results_stage15" / "m3b_frozen_baseline.json").is_file()


def test_modal_gpu_scoped_frozen_baseline_tag_passthrough_and_provisioned_sku_meta(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    # 1. _modal_action_tag preserves default and supports GPU scoping for frozen_baseline
    assert modal_launcher._modal_action_tag("frozen_baseline") == "frozen_baseline"
    assert modal_launcher._modal_action_tag("frozen_baseline", gpu="L4") == "frozen_baseline_l4"
    assert modal_launcher._modal_action_tag("frozen_baseline", gpu="A100-40GB") == "frozen_baseline_a100_40gb"

    # 2. _build_modal_stage15_argv passes --output-json and --frozen-baseline-json when given
    cfg_remote = "/root/work/research/stage14_open_signal/configs/stage15_pilot_v2.json"
    argv_frz = modal_launcher._build_modal_stage15_argv(
        sub_action="frozen_baseline",
        cfg_remote_path=cfg_remote,
        arm="arm_a",
        target_tokens=750_000,
        doses=None,
        pilot_max_wall_s=None,
        save_every_updates=25,
        output_json_remote_path="/vol_work/results_stage15/m3b_frozen_baseline_custom.json",
    )
    assert argv_frz[argv_frz.index("--output-json") + 1] == "/vol_work/results_stage15/m3b_frozen_baseline_custom.json"

    # 3. End-to-end mocked run populates gpu_requested/gpu_provisioned/gpu_sm/gpu_vram_gb & frozen_baseline_l4 tag
    real_repo = Path(__file__).resolve().parents[3]
    repo = tmp_path / "repo_sku"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    cfg_sku = json.loads((real_repo / "research" / "stage14_open_signal" / "configs" / "stage15_pilot_v2.json").read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache_sku"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg_sku, create_pub=True)
    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg_p.write_text(json.dumps(cfg_sku, indent=2), encoding="utf-8")

    # Dry-run checks L4 action_tag and --frozen-baseline-json passthrough
    monkeypatch.setattr(modal_launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(modal_launcher, "default_external_cache_dir", lambda _r=None: ext_cache)
    monkeypatch.setattr(
        modal_launcher,
        "_import_modal",
        lambda: (_ for _ in ()).throw(AssertionError("Modal SDK must not be called in dry-run")),
    )
    assert modal_launcher.main([
        "--sub-action", "frozen_baseline", "--gpu", "L4", "--dry-run",
        "--repo-root", str(repo), "--config", str(cfg_p),
    ]) == 0
    dry_frz = json.loads(capsys.readouterr().out)
    assert dry_frz["action_tag"] == "frozen_baseline_l4"
    assert "--output-json" not in dry_frz["stage15_argv"]

    sku_vol = _InMemoryFakeModalVolume(tmp_path / "sku_vol")
    (sku_vol.root / "results_stage15").mkdir(parents=True, exist_ok=True)
    (sku_vol.root / "results_stage15" / "wheel_install_modal_frozen_baseline_l4.json").write_text(
        json.dumps({"gpu_name": "NVIDIA L4", "sm": "8.9", "vram_gb": 22.03}),
        encoding="utf-8",
    )
    (sku_vol.root / "results_stage15" / "dispatch_assertion_frozen_baseline_l4.json").write_text('{"passed":true}', encoding="utf-8")
    (sku_vol.root / "results_stage15" / "_ckpt_sync_manifest_frozen_baseline_l4.json").write_text('{"overall_rc":0,"checkpoints":[]}', encoding="utf-8")
    (sku_vol.root / "results_stage15" / "m3b_frozen_baseline.json").write_text('{"schema":"stage15_m3b_frozen_baseline_v1"}', encoding="utf-8")

    class _FakeModalSKU:
        class Image:
            @classmethod
            def debian_slim(cls, **_kw):
                return cls()
            def apt_install(self, *_a, **_kw):
                return self
            def pip_install(self, *_a, **_kw):
                return self
            def env(self, *_a, **_kw):
                return self
            def add_local_dir(self, *_a, **_kw):
                return self
        class Volume:
            @staticmethod
            def from_name(_n: str, **_kw):
                return sku_vol
        class App:
            def __init__(self, _n: str) -> None:
                pass
            def function(self, **_kw):
                return lambda _f: types.SimpleNamespace(remote=lambda _p: {"overall_rc": 0})
            def run(self):
                return contextlib.nullcontext()
        @staticmethod
        def enable_output():
            return contextlib.nullcontext()

    monkeypatch.setattr(modal_launcher, "_import_modal", lambda: _FakeModalSKU)
    monkeypatch.setattr(modal_launcher, "_run_modal_cli_json", lambda _e, a, **_kw: [] if a[0] in ("container", "app") else {})
    rc_sku = modal_launcher.main([
        "--sub-action", "frozen_baseline", "--gpu", "L4", "--skip-billing-check",
        "--repo-root", str(repo), "--config", str(cfg_p),
    ])
    assert rc_sku == 0
    meta_l4 = json.loads((s14_dir / "results_stage15" / "launcher_meta_modal_frozen_baseline_l4.json").read_text(encoding="utf-8"))
    assert meta_l4["gpu"] == "L4"
    assert meta_l4["gpu_requested"] == "L4"
    assert meta_l4["gpu_provisioned"] == "NVIDIA L4"
    assert meta_l4["gpu_sm"] == "8.9"
    assert meta_l4["gpu_vram_gb"] == 22.03

