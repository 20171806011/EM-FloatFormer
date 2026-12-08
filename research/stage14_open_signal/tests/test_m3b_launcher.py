"""CPU-safe unit tests for Stage 15 Pilot v2 Colab BF16 launcher, bootstrap, staging, and cleanup."""
from __future__ import annotations

import ast
import hashlib
import io
import json
import os
import tarfile
from pathlib import Path
from typing import Any

import pytest
import torch

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import launch_colab_stage15 as launcher
from research.stage14_open_signal.colab_utils import DEFAULT_BF16_POOLS, _safe_extract_tar_to_dir, _validate_bf16_pools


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
    s14b_bytes = b"fake-stage14b-full-checkpoint"
    (s14b_dir / "stage14b_full_final.pt").write_bytes(s14b_bytes)
    s14b_sha = _sha256_bytes(s14b_bytes)

    v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    v2_dir.mkdir(parents=True, exist_ok=True)
    init_bytes = b"fake-shared-lora-init"
    pilot_bytes = b"fake-pilot-stream"
    bridge_bytes = b"fake-bridge-stream"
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
            fname = launcher._expected_public_asset_filename(str(aid))
            raw = f"asset:{aid}".encode("utf-8")
            (pub_dir / fname).write_bytes(raw)
            audit_assets.append({"asset_id": str(aid), "sha256": _sha256_bytes(raw)})
        m_rep_p = ext_cache / "test_manifests_report.json"
        m_rep_p.write_text(json.dumps({"prefetch_iq_audit": {"assets": audit_assets}}), encoding="utf-8")
        cfg["pretrain_artifacts"]["manifests_report"] = str(m_rep_p)

    return {"s14b_sha": s14b_sha}


def test_launcher_backward_compatibility_and_bf16_pool_resolution(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # 1. Existing pilot_v1 and m3b_1d_q7 routing preserved
    v1_calls: list[Any] = []
    q7_calls: list[Any] = []
    v2_calls: list[Any] = []
    monkeypatch.setattr(launcher, "_run_legacy_pilot_v1", lambda a: v1_calls.append(a) or 0)
    monkeypatch.setattr(launcher, "_run_m3b_1d_q7", lambda a: q7_calls.append(a) or 0)
    monkeypatch.setattr(launcher, "_run_pilot_v2", lambda a: v2_calls.append(a) or 0)

    assert launcher.main([]) == 0
    assert len(v1_calls) == 1
    assert v1_calls[0].max_wall_s == 10000.0

    assert launcher.main(["--mode", "m3b_1d_q7"]) == 0
    assert len(q7_calls) == 1

    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "train_arm", "--arm", "arm_b"]) == 0
    assert len(v2_calls) == 1
    assert v2_calls[0].pilot_max_wall_s is None
    assert v2_calls[0].poll_timeout_s == 28800.0
    assert v2_calls[0].sub_action == "train_arm"
    assert v2_calls[0].arm == "arm_b"

    # 2. BF16 pool resolution never allows T4
    for target, expected in (
        ("l4", launcher.L4_ONLY_POOLS),
        ("a100", launcher.A100_ONLY_POOLS),
        ("both", DEFAULT_BF16_POOLS),
        ("bf16", DEFAULT_BF16_POOLS),
    ):
        pools = launcher._resolve_bf16_pools_for_target(target)
        assert pools == expected
        _validate_bf16_pools(pools)
        assert all("T4" not in p[0].upper() for p in pools)


def test_pilot_v2_driver_worker_compilation_fast_stack_and_max_wall_override() -> None:
    compile(launcher.REMOTE_PREP_SCRIPT_V2, "<remote_prep_v2>", "exec")
    assert "including_emulation=False" in launcher.REMOTE_PREP_SCRIPT_V2
    assert '"T4" in dev_name.upper()' in launcher.REMOTE_PREP_SCRIPT_V2

    argv = launcher._build_pilot_v2_stage15_argv(
        sub_action="train_arm",
        cfg_remote_path="/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot_v2.json",
        public_cache_dir="/content/public_datasets",
        arm="arm_b",
        target_tokens=750000,
        doses="250000,500000,750000",
        pilot_max_wall_s=None,
        save_every_updates=25,
        resume_remote_path="/content/pilot_v2_ckpts/stage15_m3b_arm_b_s15002_tok250000.pt",
    )
    assert "--max-wall-s" in argv
    mw_idx = argv.index("--max-wall-s")
    assert argv[mw_idx + 1] == "none"
    assert "10000.0" not in argv
    assert "--arm" in argv and argv[argv.index("--arm") + 1] == "arm_b"
    assert "--resume-checkpoint" in argv

    drv_src, wrk_src = launcher._build_pilot_v2_driver_and_worker_sources(
        hf_home="/content/hf_cache",
        public_cache_dir="/content/public_datasets",
        cfg_remote_path="/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot_v2.json",
        sub_action="train_arm",
        exp_init_sha="aa" * 32,
        exp_pilot_sha="bb" * 32,
        exp_bridge_sha="",
        needs_public_iq=True,
        stage15_argv=argv,
    )
    assert "fla-core==0.6.1" in drv_src
    assert "flash-linear-attention==0.6.1" in drv_src
    assert "probe_causal_conv1d=False" in drv_src
    assert "PackageNotFoundError" in drv_src
    assert "DispatchTraceRecorder" in wrk_src
    assert "evaluate_dispatch_trace" in wrk_src
    assert 'expected_backend="fast_stack"' in wrk_src
    assert "partial_fla_only" in wrk_src
    assert 'sub_action = "train_arm"' in wrk_src
    assert 'action_tag = "train_arm"' in wrk_src
    assert "dispatch_assertion_{action_tag}.json" in wrk_src
    for var_name in ("h_tr", "l_tr", "st_tr", "emb_layer", "probe_model", "ebq_sess"):
        assert var_name in wrk_src.split("del (", 1)[1].split("torch.cuda.empty_cache()", 1)[0]

    fp_argv = launcher._build_pilot_v2_stage15_argv(
        sub_action="full_pipeline",
        cfg_remote_path="/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot_v2.json",
        public_cache_dir="/content/public_datasets",
        arm="arm_a",
        target_tokens=750000,
        doses="250000,500000,750000",
        pilot_max_wall_s=None,
        save_every_updates=25,
    )
    assert "--bridge-manifest-path" in fp_argv
    assert fp_argv[fp_argv.index("--bridge-manifest-path") + 1].endswith("m3b_bridge_pretokenized_stream.pt")


def test_pilot_v2_artifact_preflight_resume_resolution_and_fail_loud(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = Path(__file__).resolve().parents[3]
    cfg = json.loads((repo / "research/stage14_open_signal/configs/stage15_pilot_v2.json").read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg, create_pub=True)
    monkeypatch.setattr(launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])

    v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    (v2_dir / "stage15_m3b_arm_a_s15002_tok250000.pt").write_bytes(b"ckpt-250k")
    (v2_dir / "stage15_m3b_arm_a_s15002_tok500000.pt").write_bytes(b"ckpt-500k")
    latest = launcher._resolve_latest_v2_checkpoint(v2_dir, arm_tag="arm_a", seed=15002)
    assert latest is not None and latest.name == "stage15_m3b_arm_a_s15002_tok500000.pt"

    out_dir = tmp_path / "results_stage15"
    out_dir.mkdir(parents=True)
    ver = launcher._verify_pilot_v2_local_artifacts(
        repo=repo,
        cfg=cfg,
        ext_cache=ext_cache,
        out_dir=out_dir,
        sub_action="train_arm",
        arm="arm_a",
        target_tokens=750000,
        doses=[250000, 500000, 750000],
        resume=True,
        resume_checkpoint="",
        arm_b_checkpoint="",
        bridge_checkpoint="",
        public_cache_dir_override="",
    )
    assert ver["verified_public_assets"] == 34
    assert ver["resolved_resume_p"] == latest

    # Missing asset fails loudly
    missing_pub = ext_cache / "public_datasets" / "cttc_f433_snr0_gaussian.tar.gz"
    missing_pub.unlink()
    with pytest.raises(FileNotFoundError, match="cttc_f433_snr0_gaussian.tar.gz"):
        launcher._verify_pilot_v2_local_artifacts(
            repo=repo,
            cfg=cfg,
            ext_cache=ext_cache,
            out_dir=out_dir,
            sub_action="train_arm",
            arm="arm_a",
            target_tokens=750000,
            doses=[250000, 500000, 750000],
            resume=False,
            resume_checkpoint="",
            arm_b_checkpoint="",
            bridge_checkpoint="",
            public_cache_dir_override="",
        )

    # SHA-256 mismatch on shared init fails loudly
    (v2_dir / "stage15_pilot_v2_shared_init.pt").write_bytes(b"corrupted-init")
    with pytest.raises(RuntimeError, match="shared_init SHA-256 mismatch"):
        launcher._verify_pilot_v2_local_artifacts(
            repo=repo,
            cfg=cfg,
            ext_cache=ext_cache,
            out_dir=out_dir,
            sub_action="train_arm",
            arm="arm_a",
            target_tokens=750000,
            doses=[250000, 500000, 750000],
            resume=False,
            resume_checkpoint="",
            arm_b_checkpoint="",
            bridge_checkpoint="",
            public_cache_dir_override="",
        )


def _extract_driver_packaging_namespace(drv_src: str) -> dict[str, Any]:
    tree = ast.parse(drv_src)
    wanted = {"_sha256", "_ckpt_sort_key_remote", "_package_pilot_v2_outputs"}
    fn_nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in wanted]
    assert {n.name for n in fn_nodes} == wanted
    try_nodes = [n for n in tree.body if isinstance(n, ast.Try)]
    assert any(
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Call)
        and isinstance(stmt.value.func, ast.Name)
        and stmt.value.func.id == "_package_pilot_v2_outputs"
        for tn in try_nodes
        for stmt in tn.finalbody
    ), "Driver finally: block must invoke _package_pilot_v2_outputs"
    ns: dict[str, Any] = {
        "hashlib": hashlib,
        "json": json,
        "re": __import__("re"),
        "shutil": __import__("shutil"),
        "tarfile": tarfile,
        "Path": Path,
    }
    mod = ast.Module(body=fn_nodes, type_ignores=[])
    ast.fix_missing_locations(mod)
    exec(compile(mod, "<driver_packaging_ast>", "exec"), ns)
    return ns


def test_pilot_v2_real_driver_finally_packaging_tar_and_multipart_sync(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    drv_src, _ = launcher._build_pilot_v2_driver_and_worker_sources(
        hf_home="/content/hf_cache",
        public_cache_dir="/content/public_datasets",
        cfg_remote_path="/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot_v2.json",
        sub_action="train_arm",
        action_tag="train_arm_arm_a",
        exp_init_sha="aa" * 32,
        exp_pilot_sha="bb" * 32,
        exp_bridge_sha="",
        needs_public_iq=True,
        stage15_argv=["--mode", "m3b_train_arm"],
    )
    pkg_ns = _extract_driver_packaging_namespace(drv_src)

    remote_out = tmp_path / "remote_out"
    remote_out.mkdir(parents=True)
    (remote_out / "run_train_arm_arm_a.log").write_text("train log\n", encoding="utf-8")
    (remote_out / "dispatch_assertion_train_arm_arm_a.json").write_text(json.dumps({"passed": True}), encoding="utf-8")

    remote_ckpt = tmp_path / "remote_ckpts"
    remote_ckpt.mkdir(parents=True)
    c250 = b"A" * 600
    c750 = b"B" * 2500
    c1000 = b"C" * 3100
    (remote_ckpt / "stage15_m3b_arm_a_s15002_tok1000000.pt").write_bytes(c1000)
    (remote_ckpt / "stage15_m3b_arm_a_s15002_tok250000.pt").write_bytes(c250)
    (remote_ckpt / "stage15_m3b_arm_a_s15002_tok750000.pt").write_bytes(c750)

    sync_dir = tmp_path / "remote_sync_parts"
    tar_path = tmp_path / "pilot_v2_out.tar.gz"
    pkg_ns["_package_pilot_v2_outputs"](
        remote_out,
        remote_ckpt,
        sync_dir,
        tar_path,
        overall_rc=0,
        action_tag="train_arm_arm_a",
        part_sz=1024,
    )
    assert (remote_out / "_driver_done.json").is_file()
    assert tar_path.is_file()

    with tarfile.open(tar_path, "r:gz") as tf:
        names = tf.getnames()
    assert "_ckpt_sync_manifest.json" in names
    assert "_driver_done.json" not in names

    extract_dir = tmp_path / "local_out"
    _safe_extract_tar_to_dir(tar_path, extract_dir)
    manifest = json.loads((extract_dir / "_ckpt_sync_manifest.json").read_text(encoding="utf-8"))
    fnames = [c["filename"] for c in manifest["checkpoints"]]
    assert fnames == [
        "stage15_m3b_arm_a_s15002_tok250000.pt",
        "stage15_m3b_arm_a_s15002_tok750000.pt",
        "stage15_m3b_arm_a_s15002_tok1000000.pt",
    ]
    assert manifest["checkpoints"][0]["parts"] == []
    assert len(manifest["checkpoints"][1]["parts"]) == 3
    assert len(manifest["checkpoints"][2]["parts"]) == 4

    def _fake_dl_run(cmd, **_kw):
        r_path = str(cmd[-2])
        l_path = Path(cmd[-1])
        fname = r_path.rsplit("/", 1)[-1]
        src_p = (sync_dir / fname) if ".part_" in fname else (remote_ckpt / fname)
        l_path.write_bytes(src_p.read_bytes())
        return type("CP", (), {"returncode": 0, "stdout": ""})()

    monkeypatch.setattr(launcher, "run_cmd", _fake_dl_run)
    ext_v2 = tmp_path / "ext_v2"
    synced = launcher._sync_remote_checkpoints_to_external_cache(
        colab_exe="colab",
        session_name="sess",
        out_dir=extract_dir,
        ext_v2_dir=ext_v2,
    )
    assert len(synced) == 3
    assert all(c["verified"] is True for c in synced)
    assert (ext_v2 / "stage15_m3b_arm_a_s15002_tok250000.pt").read_bytes() == c250
    assert (ext_v2 / "stage15_m3b_arm_a_s15002_tok750000.pt").read_bytes() == c750
    assert (ext_v2 / "stage15_m3b_arm_a_s15002_tok1000000.pt").read_bytes() == c1000


def test_resolve_latest_v2_checkpoint_token_progress_over_inverted_mtimes(tmp_path: Path) -> None:
    v2_dir = tmp_path / "ckpts"
    v2_dir.mkdir(parents=True)

    # 1. resume_tok320000 (older mtime) vs tok250000 (newer mtime) -> resume_tok320000
    p_res = v2_dir / "stage15_m3b_arm_a_s15002_resume_tok320000.pt"
    p_250 = v2_dir / "stage15_m3b_arm_a_s15002_tok250000.pt"
    p_res.write_bytes(b"res-320k")
    p_250.write_bytes(b"tok-250k")
    os.utime(p_res, (1000.0, 1000.0))
    os.utime(p_250, (2000.0, 2000.0))
    assert launcher._resolve_latest_v2_checkpoint(v2_dir, arm_tag="arm_a", seed=15002) == p_res

    # 2. tok1000000..tok1500000 (older mtimes) vs tok750000 (newest mtime) -> tok1500000
    p_750 = v2_dir / "stage15_m3b_arm_a_s15002_tok750000.pt"
    p_1000 = v2_dir / "stage15_m3b_arm_a_s15002_tok1000000.pt"
    p_1250 = v2_dir / "stage15_m3b_arm_a_s15002_tok1250000.pt"
    p_1500 = v2_dir / "stage15_m3b_arm_a_s15002_tok1500000.pt"
    for idx, p in enumerate((p_1500, p_1250, p_1000, p_750)):
        p.write_bytes(b"ckpt")
        os.utime(p, (1000.0 + idx * 100.0, 1000.0 + idx * 100.0))
    assert launcher._resolve_latest_v2_checkpoint(v2_dir, arm_tag="arm_a", seed=15002) == p_1500

    # 3. rolling_resume.pt with embedded processed_student_tokens=360000 beats resume_tok320000 even with older mtime
    v2_roll = tmp_path / "ckpts_roll"
    v2_roll.mkdir(parents=True)
    r_250 = v2_roll / "stage15_m3b_arm_b_s15002_tok250000.pt"
    r_320 = v2_roll / "stage15_m3b_arm_b_s15002_resume_tok320000.pt"
    r_roll = v2_roll / "stage15_m3b_arm_b_s15002_rolling_resume.pt"
    r_250.write_bytes(b"250")
    r_320.write_bytes(b"320")
    torch.save({"processed_student_tokens": 360000, "dose_target_tokens": 360000}, r_roll)
    os.utime(r_roll, (1000.0, 1000.0))
    os.utime(r_320, (2000.0, 2000.0))
    os.utime(r_250, (3000.0, 3000.0))
    assert launcher._resolve_latest_v2_checkpoint(v2_roll, arm_tag="arm_b", seed=15002) == r_roll

    # 4. Stale rolling_resume (450k, newer mtime) vs tok500000 (older mtime) -> tok500000
    r_500 = v2_roll / "stage15_m3b_arm_b_s15002_tok500000.pt"
    r_500.write_bytes(b"500")
    torch.save({"processed_student_tokens": 450000}, r_roll)
    os.utime(r_500, (1000.0, 1000.0))
    os.utime(r_roll, (5000.0, 5000.0))
    assert launcher._resolve_latest_v2_checkpoint(v2_roll, arm_tag="arm_b", seed=15002) == r_500

    # 5. Unreadable/corrupted rolling_resume.pt falls back to -1 cleanly
    v2_bad = tmp_path / "ckpts_bad"
    v2_bad.mkdir(parents=True)
    b_roll = v2_bad / "stage15_m3b_arm_a_s15002_rolling_resume.pt"
    b_250 = v2_bad / "stage15_m3b_arm_a_s15002_tok250000.pt"
    b_roll.write_bytes(b"not-a-valid-torch-archive")
    b_250.write_bytes(b"250")
    os.utime(b_roll, (9000.0, 9000.0))
    os.utime(b_250, (1000.0, 1000.0))
    assert launcher._resolve_latest_v2_checkpoint(v2_bad, arm_tag="arm_a", seed=15002) == b_250


def test_pilot_v2_mocked_session_sync_cleanup_and_cpu_select_curve(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import research.stage14_open_signal.stage15_train as s15_mod

    repo = tmp_path / "repo"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    real_repo = Path(__file__).resolve().parents[3]
    for p, _ in launcher._build_stage14_bundle_files(real_repo):
        rel = p.relative_to(real_repo)
        dest = repo / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(p.read_bytes())

    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg = json.loads(cfg_p.read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg, create_pub=True)
    cfg_p.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

    monkeypatch.setattr(launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(launcher, "default_external_cache_dir", lambda _r=None: ext_cache)

    # 1. select_curve executes locally on CPU without touching Colab, default --doses passes None and merges Phase 1 + Phase 2
    monkeypatch.setattr(launcher, "resolve_colab_exe", lambda: (_ for _ in ()).throw(AssertionError("Should not touch Colab")))
    res_out = s14_dir / "results_stage15"
    res_out.mkdir(parents=True, exist_ok=True)
    from research.stage14_open_signal.structured_eval import STAGE14B_PRIMARY_FAMILIES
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
    rc_sel = launcher.main([
        "--mode", "pilot_v2",
        "--sub-action", "select_curve",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ])
    assert rc_sel == 0
    sel_payload = json.loads((res_out / "pilot_v2_curve_selection.json").read_text(encoding="utf-8"))
    assert sel_payload["status"] == "CURVE_SELECTED"
    assert sel_payload["auto_extend_500k_to_750k"]["should_extend_to_1_5m"] is True
    assert sel_payload["curve_selection"]["selected_arm"] == "arm_b"
    assert sel_payload["curve_selection"]["selected_dose_tokens"] == 1_000_000

    # 2. Mocked ColabBF16Session executes real AST-extracted driver packaging & sync BEFORE colab stop
    events: list[str] = []
    ckpt_bytes = b"remote-saved-m3b-checkpoint-payload-for-real-tar-packager"
    ckpt_sha = _sha256_bytes(ckpt_bytes)
    part_mid = len(ckpt_bytes) // 2

    class _FakeColabSession:
        def __init__(self, colab_exe, session_name, **_kw) -> None:
            self.session = session_name
            self.gpu_tier = "L4"
            self.probe_log = [{"pool": "L4", "rc": 0}]

        def __enter__(self):
            events.append("enter")
            return self

        def __exit__(self, exc_type, exc, tb):
            events.append("colab_stop_exit")
            return False

    monkeypatch.setattr(launcher, "resolve_colab_exe", lambda: "colab")
    monkeypatch.setattr(launcher, "ColabBF16Session", _FakeColabSession)
    monkeypatch.setattr(
        launcher,
        "setup_remote_cache",
        lambda *_a, **_kw: type("CC", (), {"drive_mounted": False, "hf_home": "/content/hf", "public_cache_dir": "/content/pub", "checkpoints_dir": "/content/ckpts"})(),
    )
    monkeypatch.setattr(launcher, "run_remote_prep", lambda *_a, **_kw: None)
    monkeypatch.setattr(launcher, "upload_tar_bundle_with_retries", lambda *_a, **_kw: None)
    monkeypatch.setattr(launcher, "upload_files_with_retries", lambda *_a, **_kw: None)

    drv_src, _ = launcher._build_pilot_v2_driver_and_worker_sources(
        hf_home="/content/hf",
        public_cache_dir="/content/pub",
        cfg_remote_path="/content/cfg.json",
        sub_action="train_arm",
        action_tag="train_arm_arm_a",
        exp_init_sha="aa" * 32,
        exp_pilot_sha="bb" * 32,
        exp_bridge_sha="",
        needs_public_iq=True,
        stage15_argv=["--mode", "m3b_train_arm"],
    )
    pkg_ns = _extract_driver_packaging_namespace(drv_src)
    sim_sync_dir = tmp_path / "sim_remote_sync"
    sim_ckpt_dir = tmp_path / "sim_remote_ckpt"

    def _fake_download_tar(_exe, _sess, _rpath, out_d: Path, **_kw):
        events.append("download_tar_out")
        sim_out_dir = tmp_path / "sim_remote_out"
        sim_out_dir.mkdir(parents=True, exist_ok=True)
        sim_ckpt_dir.mkdir(parents=True, exist_ok=True)
        (sim_out_dir / "dispatch_assertion_train_arm_arm_a.json").write_text(json.dumps({"passed": True}), encoding="utf-8")
        (sim_out_dir / "run_train_arm_arm_a.log").write_text("remote log line\n", encoding="utf-8")
        (sim_ckpt_dir / "stage15_m3b_arm_a_s15002_tok250000.pt").write_bytes(ckpt_bytes)
        tar_p = tmp_path / "sim_pilot_v2_out.tar.gz"
        pkg_ns["_package_pilot_v2_outputs"](
            sim_out_dir,
            sim_ckpt_dir,
            sim_sync_dir,
            tar_p,
            overall_rc=1,
            action_tag="train_arm_arm_a",
            part_sz=part_mid,
        )
        _safe_extract_tar_to_dir(tar_p, out_d)
        return True, 1  # Simulate remote failure exit code

    def _fake_run_cmd(cmd, **_kw):
        if "exec" in cmd:
            return type("CP", (), {"returncode": 0, "stdout": '__POLL_META__={"offset":0,"done":true,"alive":false,"chunk_b64":""}\n'})()
        if "download" in cmd:
            r_path = str(cmd[-2])
            l_path = Path(cmd[-1])
            p_name = r_path.rsplit("/", 1)[-1]
            l_path.write_bytes((sim_sync_dir / p_name).read_bytes())
            events.append(f"download_part:{p_name}")
            return type("CP", (), {"returncode": 0, "stdout": ""})()
        return type("CP", (), {"returncode": 0, "stdout": ""})()

    monkeypatch.setattr(launcher, "download_tar_and_extract", _fake_download_tar)
    monkeypatch.setattr(launcher, "run_cmd", _fake_run_cmd)

    rc_fail = launcher.main([
        "--mode", "pilot_v2",
        "--sub-action", "train_arm",
        "--arm", "arm_a",
        "--repo-root", str(repo),
        "--config", str(cfg_p),
    ])
    assert rc_fail == 1
    assert events.index("download_tar_out") < events.index("colab_stop_exit")
    assert events.index("download_part:stage15_m3b_arm_a_s15002_tok250000.pt.part_001") < events.index("colab_stop_exit")

    synced_ckpt = ext_cache / "checkpoints" / "stage15_pilot_v2" / "stage15_m3b_arm_a_s15002_tok250000.pt"
    assert synced_ckpt.is_file()
    assert synced_ckpt.read_bytes() == ckpt_bytes
    assert _sha256_bytes(synced_ckpt.read_bytes()) == ckpt_sha

    meta_p = s14_dir / "results_stage15" / "launcher_meta_pilot_v2_train_arm_arm_a.json"
    assert meta_p.is_file()
    meta_data = json.loads(meta_p.read_text(encoding="utf-8"))
    assert meta_data["ckpt_sync_manifest_present"] is True
    assert meta_data["nonempty_checkpoints_ok"] is True
    assert (s14_dir / "results_stage15" / "dispatch_assertion_train_arm_arm_a.json").is_file()
    assert (s14_dir / "results_stage15" / "run_train_arm_arm_a.log").is_file()
    hyg = check_hygiene([meta_p], repo_root=repo)
    assert hyg["hygiene_hits"] == 0, hyg


def test_pilot_v2_fail_loud_sync_guards_and_arm_isolation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = tmp_path / "repo"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    real_repo = Path(__file__).resolve().parents[3]
    for p, _ in launcher._build_stage14_bundle_files(real_repo):
        rel = p.relative_to(real_repo)
        dest = repo / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(p.read_bytes())

    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg = json.loads(cfg_p.read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg, create_pub=True)
    cfg_p.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

    monkeypatch.setattr(launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(launcher, "default_external_cache_dir", lambda _r=None: ext_cache)

    class _FakeSess:
        def __init__(self, _exe, sess_name, **_kw) -> None:
            self.session = sess_name
            self.gpu_tier = "L4"
            self.probe_log = []

        def __enter__(self):
            return self

        def __exit__(self, *_a):
            return False

    monkeypatch.setattr(launcher, "resolve_colab_exe", lambda: "colab")
    monkeypatch.setattr(launcher, "ColabBF16Session", _FakeSess)
    monkeypatch.setattr(
        launcher,
        "setup_remote_cache",
        lambda *_a, **_kw: type("CC", (), {"drive_mounted": False, "hf_home": "/content/hf", "public_cache_dir": "/content/pub", "checkpoints_dir": "/content/ckpts"})(),
    )
    monkeypatch.setattr(launcher, "run_remote_prep", lambda *_a, **_kw: None)
    monkeypatch.setattr(launcher, "upload_tar_bundle_with_retries", lambda *_a, **_kw: None)
    monkeypatch.setattr(launcher, "upload_files_with_retries", lambda *_a, **_kw: None)
    monkeypatch.setattr(
        launcher,
        "run_cmd",
        lambda cmd, **_kw: type("CP", (), {"returncode": 0, "stdout": '__POLL_META__={"offset":0,"done":true,"alive":false,"chunk_b64":""}\n'})(),
    )

    # Case 1: train_arm remote_rc == 0 with missing _ckpt_sync_manifest.json -> rc == 1
    def _dl_missing_manifest(_exe, _sess, _rpath, out_d: Path, **_kw):
        out_d.mkdir(parents=True, exist_ok=True)
        (out_d / "dispatch_assertion_train_arm_arm_a.json").write_text(json.dumps({"passed": True}), encoding="utf-8")
        return True, 0

    monkeypatch.setattr(launcher, "download_tar_and_extract", _dl_missing_manifest)
    rc1 = launcher.main(["--mode", "pilot_v2", "--sub-action", "train_arm", "--arm", "arm_a", "--repo-root", str(repo), "--config", str(cfg_p)])
    assert rc1 == 1
    meta1 = json.loads((s14_dir / "results_stage15" / "launcher_meta_pilot_v2_train_arm_arm_a.json").read_text(encoding="utf-8"))
    assert meta1["ckpt_sync_manifest_present"] is False

    # Case 2: train_arm remote_rc == 0 with empty checkpoints: [] -> rc == 1
    def _dl_empty_ckpts(_exe, _sess, _rpath, out_d: Path, **_kw):
        out_d.mkdir(parents=True, exist_ok=True)
        (out_d / "dispatch_assertion_train_arm_arm_a.json").write_text(json.dumps({"passed": True}), encoding="utf-8")
        (out_d / "_ckpt_sync_manifest.json").write_text(json.dumps({"checkpoints": []}), encoding="utf-8")
        return True, 0

    monkeypatch.setattr(launcher, "download_tar_and_extract", _dl_empty_ckpts)
    rc2 = launcher.main(["--mode", "pilot_v2", "--sub-action", "train_arm", "--arm", "arm_a", "--repo-root", str(repo), "--config", str(cfg_p)])
    assert rc2 == 1
    meta2 = json.loads((s14_dir / "results_stage15" / "launcher_meta_pilot_v2_train_arm_arm_a.json").read_text(encoding="utf-8"))
    assert meta2["ckpt_sync_manifest_present"] is True
    assert meta2["nonempty_checkpoints_ok"] is False

    # Case 3: train_bridge remote_rc == 0 with only arm_b ckpt (no stage15_m3b_bridge_) -> rc == 1
    v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    arm_b_bytes = b"arm-b-ckpt-bytes"
    (v2_dir / "stage15_m3b_arm_b_s15002_tok750000.pt").write_bytes(arm_b_bytes)

    def _dl_bridge_only_arm_b(_exe, _sess, _rpath, out_d: Path, **_kw):
        out_d.mkdir(parents=True, exist_ok=True)
        (out_d / "dispatch_assertion_train_bridge.json").write_text(json.dumps({"passed": True}), encoding="utf-8")
        (out_d / "_ckpt_sync_manifest.json").write_text(
            json.dumps({
                "checkpoints": [{
                    "filename": "stage15_m3b_arm_b_s15002_tok750000.pt",
                    "size_bytes": len(arm_b_bytes),
                    "sha256": _sha256_bytes(arm_b_bytes),
                    "parts": [],
                }]
            }),
            encoding="utf-8",
        )
        return True, 0

    monkeypatch.setattr(launcher, "download_tar_and_extract", _dl_bridge_only_arm_b)
    rc3 = launcher.main(["--mode", "pilot_v2", "--sub-action", "train_bridge", "--target-tokens", "750000", "--repo-root", str(repo), "--config", str(cfg_p)])
    assert rc3 == 1
    meta3 = json.loads((s14_dir / "results_stage15" / "launcher_meta_pilot_v2_train_bridge.json").read_text(encoding="utf-8"))
    assert meta3["nonempty_checkpoints_ok"] is False

    # Case 4: frozen_baseline remote_rc == 0 with empty checkpoints: [] -> rc == 0
    def _dl_frozen_ok(_exe, _sess, _rpath, out_d: Path, **_kw):
        out_d.mkdir(parents=True, exist_ok=True)
        (out_d / "dispatch_assertion_frozen_baseline.json").write_text(json.dumps({"passed": True}), encoding="utf-8")
        (out_d / "_ckpt_sync_manifest.json").write_text(json.dumps({"checkpoints": []}), encoding="utf-8")
        return True, 0

    monkeypatch.setattr(launcher, "download_tar_and_extract", _dl_frozen_ok)
    rc4 = launcher.main(["--mode", "pilot_v2", "--sub-action", "frozen_baseline", "--repo-root", str(repo), "--config", str(cfg_p)])
    assert rc4 == 0

    # Case 5: Arm-scoped isolation (arm_a vs arm_b distinct logs/meta)
    arm_a_bytes = b"arm-a-ckpt-bytes"
    (v2_dir / "stage15_m3b_arm_a_s15002_tok750000.pt").write_bytes(arm_a_bytes)
    for arm_n, raw_b in (("arm_a", arm_a_bytes), ("arm_b", arm_b_bytes)):
        def _dl_arm_ok(_exe, _sess, _rpath, out_d: Path, *, _arm=arm_n, _b=raw_b, **_kw):
            out_d.mkdir(parents=True, exist_ok=True)
            (out_d / f"dispatch_assertion_train_arm_{_arm}.json").write_text(json.dumps({"passed": True, "arm": _arm}), encoding="utf-8")
            (out_d / f"run_train_arm_{_arm}.log").write_text(f"log for {_arm}\n", encoding="utf-8")
            (out_d / "_ckpt_sync_manifest.json").write_text(
                json.dumps({
                    "checkpoints": [{
                        "filename": f"stage15_m3b_{_arm}_s15002_tok750000.pt",
                        "size_bytes": len(_b),
                        "sha256": _sha256_bytes(_b),
                        "parts": [],
                    }]
                }),
                encoding="utf-8",
            )
            return True, 0

        monkeypatch.setattr(launcher, "download_tar_and_extract", _dl_arm_ok)
        assert launcher.main(["--mode", "pilot_v2", "--sub-action", "train_arm", "--arm", arm_n, "--repo-root", str(repo), "--config", str(cfg_p)]) == 0

    assert (s14_dir / "results_stage15" / "launcher_meta_pilot_v2_train_arm_arm_a.json").is_file()
    assert (s14_dir / "results_stage15" / "launcher_meta_pilot_v2_train_arm_arm_b.json").is_file()
    assert "log for arm_a" in (s14_dir / "results_stage15" / "run_train_arm_arm_a.log").read_text(encoding="utf-8")
    assert "log for arm_b" in (s14_dir / "results_stage15" / "run_train_arm_arm_b.log").read_text(encoding="utf-8")


def test_chunked_upload_reassembly_diagnostic_defaults_and_curve_selection_gates(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # 1. _chunked_upload_file reassembly (chunk_size=1024)
    src_file = tmp_path / "shared_init_test.pt"
    payload_bytes = b"0123456789ABCDEF" * 200  # 3200 bytes -> 3-4 parts
    src_file.write_bytes(payload_bytes)
    remote_dir = tmp_path / "remote_shared"
    remote_dir.mkdir(parents=True)

    def _fake_upload_files(_exe, _sess, pairs, **_kw):
        for lp, rp in pairs:
            (remote_dir / Path(rp).name).write_bytes(Path(lp).read_bytes())

    def _fake_run_remote_prep(_exe, _sess, script_src, **_kw):
        exec(compile(script_src, "<reasm_script>", "exec"), {})

    monkeypatch.setattr(launcher, "upload_files_with_retries", _fake_upload_files)
    monkeypatch.setattr(launcher, "run_remote_prep", _fake_run_remote_prep)
    launcher._chunked_upload_file(
        "colab",
        "sess",
        src_file,
        str(remote_dir),
        "stage15_pilot_v2_shared_init.pt",
        chunk_size=1024,
    )
    reassembled = remote_dir / "stage15_pilot_v2_shared_init.pt"
    assert reassembled.is_file()
    assert reassembled.read_bytes() == payload_bytes
    assert list(remote_dir.glob("*.part_*")) == []

    # 2. --target-tokens defaults: diagnostic -> 250000 (explicit 500000/750000 honored), train_arm -> 750000
    seen_args: list[Any] = []
    monkeypatch.setattr(launcher, "_run_pilot_v2", lambda a: seen_args.append(a) or 0)
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "diagnostic", "--diagnostic-kind", "zero_gap_failure"]) == 0
    assert seen_args[-1].target_tokens == 250000
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "diagnostic", "--diagnostic-kind", "zero_gap_failure", "--target-tokens", "500000"]) == 0
    assert seen_args[-1].target_tokens == 500000
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "train_arm", "--arm", "arm_a"]) == 0
    assert seen_args[-1].target_tokens == 750000

    # 3. (arm*, T*) auto-resolution, conflict failure, and local cross-session one-shot panel block
    monkeypatch.undo()
    repo = tmp_path / "repo2"
    s14_dir = repo / "research" / "stage14_open_signal"
    (s14_dir / "configs").mkdir(parents=True)
    real_repo = Path(__file__).resolve().parents[3]
    for p, _ in launcher._build_stage14_bundle_files(real_repo):
        rel = p.relative_to(real_repo)
        dest = repo / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(p.read_bytes())
    cfg_p = s14_dir / "configs" / "stage15_pilot_v2.json"
    cfg = json.loads(cfg_p.read_text(encoding="utf-8"))
    ext_cache = tmp_path / "ext_cache2"
    shas = _make_fake_pilot_v2_ext_cache(ext_cache, cfg, create_pub=True)
    cfg_p.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
    monkeypatch.setattr(launcher, "EXPECTED_STAGE14B_FULL_SHA256", shas["s14b_sha"])
    monkeypatch.setattr(launcher, "default_external_cache_dir", lambda _r=None: ext_cache)
    monkeypatch.setattr(launcher, "resolve_colab_exe", lambda: (_ for _ in ()).throw(AssertionError("Must not touch Colab")))

    out_dir = s14_dir / "results_stage15"
    out_dir.mkdir(parents=True, exist_ok=True)
    v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    (v2_dir / "stage15_m3b_arm_b_s15002_tok1000000.pt").write_bytes(b"b-1m")
    (v2_dir / "stage15_m3b_bridge_s15002_tok1000000.pt").write_bytes(b"br-1m")

    # Missing pilot_v2_curve_selection.json fails loudly when --arm/--target-tokens omitted
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "eval_qual", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2

    # CURVE_FAILED_BOTH fails loudly
    cs_p = out_dir / "pilot_v2_curve_selection.json"
    cs_p.write_text(json.dumps({"status": "CURVE_FAILED_BOTH", "curve_selection": {"found_pass": False}}), encoding="utf-8")
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "eval_qual", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2

    # CURVE_SELECTED (arm_b, 1000000): resolves cleanly, conflicts fail loudly
    cs_p.write_text(
        json.dumps({
            "status": "CURVE_SELECTED",
            "curve_selection": {"found_pass": True, "selected_arm": "arm_b", "selected_dose_tokens": 1_000_000},
        }),
        encoding="utf-8",
    )
    r_arm, r_tok, r_cs = launcher._resolve_pilot_v2_curve_selection(
        sub_action="eval_qual", out_dir=out_dir, curve_selection_json="", arm=None, target_tokens=None,
    )
    assert (r_arm, r_tok, r_cs) == ("arm_b", 1_000_000, cs_p)
    r_arm_br, r_tok_br, _ = launcher._resolve_pilot_v2_curve_selection(
        sub_action="train_bridge", out_dir=out_dir, curve_selection_json="", arm=None, target_tokens=None,
    )
    assert (r_arm_br, r_tok_br) == ("arm_b", 1_000_000)

    # Explicit conflict with CURVE_SELECTED fails loudly
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "eval_qual", "--arm", "arm_a", "--target-tokens", "750000", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "train_bridge", "--target-tokens", "750000", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2

    # Bridge fails loudly when selected_arm == "arm_a"
    cs_p.write_text(
        json.dumps({
            "status": "CURVE_SELECTED",
            "curve_selection": {"found_pass": True, "selected_arm": "arm_a", "selected_dose_tokens": 750_000},
        }),
        encoding="utf-8",
    )
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "train_bridge", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "eval_qual_bridge", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2

    # Local cross-session one-shot panel block in _verify_pilot_v2_local_artifacts before Colab provisioning
    cs_p.write_text(
        json.dumps({
            "status": "CURVE_SELECTED",
            "curve_selection": {"found_pass": True, "selected_arm": "arm_b", "selected_dose_tokens": 1_000_000},
        }),
        encoding="utf-8",
    )
    (out_dir / "pilot_v2_opened_panels.json").write_text(
        json.dumps({"schema": "stage15_m3b_opened_panels_v1", "panels": {"qual": {"passed": True}}}),
        encoding="utf-8",
    )
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "eval_qual", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2
    (out_dir / "pilot_v2_opened_panels.json").write_text(
        json.dumps({"schema": "stage15_m3b_opened_panels_v1", "panels": {"qual_bridge": {"passed": True}}}),
        encoding="utf-8",
    )
    assert launcher.main(["--mode", "pilot_v2", "--sub-action", "eval_qual_bridge", "--repo-root", str(repo), "--config", str(cfg_p)]) == 2


def _extract_inline_c_payloads_from_source(src: str, extra_ns: dict[str, Any] | None = None) -> list[str]:
    tree = ast.parse(src)
    assigns: dict[str, ast.expr] = {}
    c_exprs: list[ast.expr] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            assigns[node.targets[0].id] = node.value
        if isinstance(node, ast.List):
            for idx, elt in enumerate(node.elts[:-1]):
                if isinstance(elt, ast.Constant) and elt.value == "-c":
                    c_exprs.append(node.elts[idx + 1])
    ns: dict[str, Any] = dict(extra_ns or {})
    for var_name, expr in assigns.items():
        if var_name == "boot_code" or var_name == "prefetch_code" or var_name.endswith("_code"):
            ns[var_name] = eval(
                compile(ast.Expression(body=expr), f"<extract_{var_name}>", "eval"),
                {"__builtins__": __builtins__},
                ns,
            )
    payloads: list[str] = []
    for idx, c_expr in enumerate(c_exprs):
        payload = eval(
            compile(ast.Expression(body=c_expr), f"<extract_c_{idx}>", "eval"),
            {"__builtins__": __builtins__},
            ns,
        )
        assert isinstance(payload, str)
        payloads.append(payload)
    return payloads


def test_pilot_v2_all_rendered_templates_and_inline_c_payloads_ast_parse(tmp_path: Path) -> None:
    # 1. REMOTE_PREP_SCRIPT_V2 and its inline -c command parse cleanly
    prep_tree = ast.parse(launcher.REMOTE_PREP_SCRIPT_V2)
    assert prep_tree.body
    prep_c_payloads = _extract_inline_c_payloads_from_source(launcher.REMOTE_PREP_SCRIPT_V2)
    assert len(prep_c_payloads) >= 1
    for p_src in prep_c_payloads:
        ast.parse(p_src)
        compile(p_src, "<prep_v2_inline_c>", "exec")

    # 2. Render REMOTE_PILOT_V2_WORKER_TEMPLATE & REMOTE_PILOT_V2_DRIVER_TEMPLATE across
    #    both needs_public_iq=True/False, representative sub_actions, Linux paths, and Windows backslash paths.
    win_drive_sep = chr(92)
    win_base = f"Z:{win_drive_sep}unit_test{win_drive_sep}em_ff"
    path_profiles = [
        (
            "linux",
            "/content/hf_cache",
            "/content/public_datasets",
            "/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot_v2.json",
            Path("/content/pilot_v2_out"),
        ),
        (
            "windows",
            str(tmp_path / "hf_cache"),
            f"{win_base}{win_drive_sep}public_datasets",
            f"{win_base}{win_drive_sep}U_config{win_drive_sep}stage15_pilot_v2.json",
            tmp_path / "pilot_v2_out",
        ),
    ]

    for prof_name, hf_home, pub_dir, cfg_p, out_dir in path_profiles:
        for needs_public_iq in (True, False):
            for sub_action, arm in (
                ("frozen_baseline", ""),
                ("train_arm", "arm_a"),
                ("train_arm", "arm_b"),
                ("eval_curve", "arm_a"),
                ("eval_qual", "arm_b"),
                ("train_bridge", "arm_b"),
                ("eval_qual_bridge", "arm_b"),
                ("diagnostic", ""),
                ("full_pipeline", ""),
            ):
                action_tag = launcher._pilot_v2_action_tag(sub_action, arm=arm)
                argv = launcher._build_pilot_v2_stage15_argv(
                    sub_action=sub_action,
                    cfg_remote_path=cfg_p,
                    public_cache_dir=pub_dir,
                    arm=arm or "arm_a",
                    target_tokens=750000,
                    doses="250000,500000,750000",
                    pilot_max_wall_s=None,
                    save_every_updates=25,
                    diagnostic_kind="zero_gap_failure" if sub_action == "diagnostic" else "",
                )
                drv_src, wrk_src = launcher._build_pilot_v2_driver_and_worker_sources(
                    hf_home=hf_home,
                    public_cache_dir=pub_dir,
                    cfg_remote_path=cfg_p,
                    sub_action=sub_action,
                    action_tag=action_tag,
                    exp_init_sha="aa" * 32,
                    exp_pilot_sha="bb" * 32,
                    exp_bridge_sha="cc" * 32,
                    needs_public_iq=needs_public_iq,
                    stage15_argv=argv,
                )
                drv_tree = ast.parse(drv_src)
                wrk_tree = ast.parse(wrk_src)
                assert drv_tree.body and wrk_tree.body

                wheel_json_p = out_dir / f"wheel_install_pilot_v2_{action_tag}.json"
                c_payloads = _extract_inline_c_payloads_from_source(
                    drv_src,
                    extra_ns={
                        "wheel_json": wheel_json_p,
                        "action_tag": action_tag,
                        "out_dir": out_dir,
                    },
                )
                assert len(c_payloads) >= 1, f"Missing -c boot_code in driver ({prof_name}, {sub_action})"
                for idx, payload in enumerate(c_payloads):
                    assert "; try:" not in payload, f"Invalid '; try:' found in -c payload #{idx}"
                    c_tree = ast.parse(payload)
                    compile(payload, f"<driver_{prof_name}_{action_tag}_c_{idx}>", "exec")
                    if idx == 0:
                        assert any(isinstance(n, ast.Try) for n in c_tree.body), "boot_code must contain Try block"

                # Verify prefetch_iq branch in rendered driver matches needs_public_iq flag
                if_nodes = [n for n in ast.walk(drv_tree) if isinstance(n, ast.If)]
                assert any(
                    isinstance(n.test, ast.Constant)
                    and n.test.value is needs_public_iq
                    and any(
                        isinstance(st, ast.Assign)
                        and any(isinstance(t, ast.Name) and t.id == "prefetch_json" for t in st.targets)
                        for st in n.body
                    )
                    for n in if_nodes
                ), f"Expected prefetch_iq branch with test={needs_public_iq!r}"

                wrk_c_payloads = _extract_inline_c_payloads_from_source(wrk_src)
                for w_idx, w_payload in enumerate(wrk_c_payloads):
                    ast.parse(w_payload)
                    compile(w_payload, f"<worker_{prof_name}_{action_tag}_c_{w_idx}>", "exec")

    # 3. Regression guard: synthetic '; try:' inside -c boot_code MUST fail with SyntaxError
    bad_driver = 'wheel_json = Path("/content/w.json")\nboot_code = "import sys; try:\\n    pass\\nexcept Exception:\\n    pass"\ncmd = [sys.executable, "-u", "-c", boot_code]\n'
    with pytest.raises(SyntaxError):
        launcher._validate_pilot_v2_inline_c_payloads(bad_driver, eff_tag="bad_test")

