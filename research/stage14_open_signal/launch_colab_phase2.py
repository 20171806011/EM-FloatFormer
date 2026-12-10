"""Zero-Leak Colab Pro+ L4 BF16 Runner for EM-FloatFormer Phase 2 SSL Screen & Eval.

Policy & Guarantees:
  - CPU-import-safe (zero top-level imports of modal / transformers / peft / fla / scripts).
  - Strictly provisions ONLY ``L4_ONLY_POOLS`` (``sm_89`` native BF16; NEVER T4 FP16).
  - Enforces pre-start ``assert_zero_active_before_start`` and post-stop
    ``ensure_zero_active_after_stop`` (``Active assignments: 0``, ``0.00/hr``) via
    ``ColabBF16Session`` and ``colab_subprocess_env()``.
  - Uses ``REMOTE_PREP_SCRIPT_V2`` verifying ``sm >= 8.0``, ``bf16_native``, and no T4.
  - Runs detached remote driver + polling inside ``try...finally`` with chunked upload/sync
    and SHA-256 verification to ``default_external_cache_dir(repo)``.
  - Supports ``--step {all,step1,step2,step3,step4,seed2,eval}``, ``--resume``,
    ``--dry-run``, and ``--cpu-smoke`` offline execution.
"""
from __future__ import annotations

import argparse
import base64
import datetime as dt
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Mapping, Sequence

from .colab_utils import (
    ColabBF16Session,
    EXIT_BF16_UNAVAILABLE,
    _validate_bf16_pools,
    assert_zero_active_before_start,
    colab_subprocess_env,
    download_tar_and_extract,
    ensure_zero_active_after_stop,
    repo_rel_posix,
    resolve_colab_exe,
    run_cmd,
    run_remote_prep,
    sanitize_log_file,
    sanitize_probe_log,
    setup_remote_cache,
    upload_files_with_retries,
    upload_tar_bundle_with_retries,
)
from .phase2_ssl_pretrain import (
    load_phase2_ssl_config,
    run_phase2_4step_screen,
    write_phase2_sanitized_json,
)
from .public_datasets import default_external_cache_dir

L4_ONLY_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("L4", ("--gpu", "L4"), 75),
)
EXPECTED_STAGE14B_FULL_SHA256 = "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"

PHASE2_STEPS: tuple[str, ...] = ("all", "step1", "step2", "step3", "step4", "seed2", "eval")

REMOTE_WORK_ROOT = "/content/phase2_work"
REMOTE_INPUTS_DIR = "/content/phase2_inputs"
REMOTE_OUT_DIR = "/content/phase2_out"
REMOTE_CKPT_DIR = "/content/phase2_ckpts"
REMOTE_TAR_PATH = "/content/phase2_out.tar.gz"
REMOTE_CKPT_SYNC_DIR = "/content/_phase2_ckpt_sync_parts"

REMOTE_PREP_SCRIPT_V2 = r'''
import pathlib
for d in [
    "/content/phase2_work/research/stage14_open_signal/configs",
    "/content/phase2_inputs",
    "/content/phase2_inputs/seed1",
    "/content/phase2_inputs/seed2",
    "/content/phase2_out",
    "/content/phase2_ckpts",
    "/content/_phase2_ckpt_sync_parts",
    "/content/public_datasets",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
if not torch.cuda.is_available():
    raise RuntimeError("Qualifying CUDA BF16 GPU (L4 sm_89) is required for Phase 2")
dev_name = torch.cuda.get_device_name(0)
props = torch.cuda.get_device_properties(0)
bf16_native = (
    bool(torch.cuda.is_bf16_supported(including_emulation=False))
    if "including_emulation" in getattr(torch.cuda.is_bf16_supported, "__code__", type("", (), {"co_varnames": ()})).co_varnames
    else bool(torch.cuda.is_bf16_supported())
)
print(
    "GPU:", dev_name,
    "sm:", f"{props.major}.{props.minor}",
    "vram_gb:", round(props.total_memory / (1024**3), 2),
    "bf16_native:", bf16_native,
    "torch:", torch.__version__,
    "cuda:", torch.version.cuda,
    flush=True,
)
if ("T4" in dev_name.upper()) or (props.major < 8) or (not bf16_native):
    raise RuntimeError(f"Qualifying native BF16 GPU (L4 SM>=8.0, no T4) required; got {dev_name}")
'''

REMOTE_PHASE2_DRIVER_TEMPLATE = r'''
import hashlib, json, os, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["STAGE14_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/phase2_work"

def _sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            h.update(b)
    return h.hexdigest()

def _package_outputs(
    out_dir: Path,
    ckpt_dir: Path,
    sync_dir: Path,
    tar_path: Path,
    *,
    overall_rc: int,
    part_sz: int = 33_554_432,
) -> None:
    (out_dir / "remote_exit_code.txt").write_text(str(overall_rc) + "\n", encoding="utf-8")
    if sync_dir.exists():
        shutil.rmtree(sync_dir)
    sync_dir.mkdir(parents=True, exist_ok=True)
    ckpt_entries = []
    for cp in sorted(ckpt_dir.glob("phase2_*.pt")):
        if not cp.is_file():
            continue
        f_sha = _sha256(cp)
        f_sz = int(cp.stat().st_size)
        if f_sz > part_sz:
            part_names = []
            with cp.open("rb") as rf:
                idx = 0
                while True:
                    buf = rf.read(part_sz)
                    if not buf:
                        break
                    p_name = f"{cp.name}.part_{idx:03d}"
                    (sync_dir / p_name).write_bytes(buf)
                    part_names.append(p_name)
                    idx += 1
            ckpt_entries.append({"filename": cp.name, "size_bytes": f_sz, "sha256": f_sha, "parts": part_names})
        else:
            ckpt_entries.append({"filename": cp.name, "size_bytes": f_sz, "sha256": f_sha, "parts": []})
    (out_dir / "_ckpt_sync_manifest.json").write_text(json.dumps({"checkpoints": ckpt_entries}, indent=2), encoding="utf-8")

    tar_tmp = tar_path.with_name(f"{tar_path.name}.tmp")
    for stale in (tar_path, tar_tmp):
        if stale.exists():
            stale.unlink()
    with tarfile.open(tar_tmp, "w:gz") as tf:
        for p in sorted(out_dir.rglob("*")):
            if p.name in {"_driver_done.json", "_driver_done.json.tmp"}:
                continue
            if p.is_file() and (p.suffix in {".json", ".md", ".png", ".log"} or p.name == "remote_exit_code.txt"):
                tf.add(p, arcname=p.relative_to(out_dir).as_posix())
    tar_tmp.replace(tar_path)

    done_tmp = out_dir / "_driver_done.json.tmp"
    done_tmp.write_text(json.dumps({"rc": overall_rc}), encoding="utf-8")
    done_tmp.replace(out_dir / "_driver_done.json")

out_dir = Path("/content/phase2_out")
ckpt_dir = Path("/content/phase2_ckpts")
out_dir.mkdir(parents=True, exist_ok=True)
ckpt_dir.mkdir(parents=True, exist_ok=True)

s14b_ckpt = Path("/content/phase2_inputs/stage14b_full_final.pt")
assert s14b_ckpt.is_file(), f"Missing uploaded checkpoint: {s14b_ckpt}"
act_sha = _sha256(s14b_ckpt)
assert act_sha == "__STAGE14B_SHA256__", f"Stage 14B SHA mismatch: {act_sha}"

cmd = [sys.executable, "-u", "-m", "__REMOTE_MODULE__"] + json.loads(r"""__REMOTE_ARGV_JSON__""")
log_path = out_dir / "phase2_remote.log"
overall_rc = 0
try:
    with log_path.open("a", encoding="utf-8") as lf:
        lf.write("$ " + " ".join(cmd) + "\n")
        lf.flush()
        proc = subprocess.Popen(
            cmd,
            cwd="/content/phase2_work",
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            bufsize=1,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            lf.write(line)
            lf.flush()
        overall_rc = int(proc.wait())
except Exception as exc:
    overall_rc = 1
    print(f"[REMOTE-PHASE2] ERROR: {exc!r}", flush=True)
finally:
    _package_outputs(
        out_dir,
        ckpt_dir,
        Path("/content/_phase2_ckpt_sync_parts"),
        Path("/content/phase2_out.tar.gz"),
        overall_rc=overall_rc,
    )

if overall_rc != 0:
    raise RuntimeError(f"Phase 2 remote driver failed with rc={overall_rc}")
'''


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as rf:
        while True:
            chunk = rf.read(8 * 1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _build_phase2_bundle_files(repo: Path) -> list[tuple[Path, str]]:
    s14 = repo / "research" / "stage14_open_signal"
    candidates = [
        s14 / "__init__.py",
        s14 / "colab_utils.py",
        s14 / "iq_frontend.py",
        s14 / "analytic_sim.py",
        s14 / "atomic_suite.py",
        s14 / "structured_eval.py",
        s14 / "public_datasets.py",
        s14 / "phase1_legibility_probe.py",
        s14 / "phase1_option_a_probe.py",
        s14 / "phase2_relational_encoder.py",
        s14 / "phase2_ssl_data.py",
        s14 / "phase2_ssl_pretrain.py",
        s14 / "phase2_eval.py",
        s14 / "configs" / "phase2_ssl_screen.json",
    ]
    out: list[tuple[Path, str]] = []
    for p in candidates:
        if p.is_file():
            out.append((p, p.relative_to(repo).as_posix()))
    return out


def build_phase2_eval_argv(
    *,
    candidate_ckpt: str,
    candidate_seed2_ckpt: str = "",
    skip_seed2: bool = False,
    stage14b_ckpt: str,
    expected_stage14b_sha256: str = "",
    output_dir: str,
    device: str = "cuda",
    probe_train_pairs: int = 2048,
    promo_pairs: int = 512,
    n_boot: int = 20000,
    dry_run: bool = False,
    cpu_smoke: bool = False,
) -> list[str]:
    """Build exact phase2_eval CLI flags per SCOPE.md interface contract."""
    argv = [
        "--candidate-ckpt", str(candidate_ckpt),
        "--stage14b-ckpt", str(stage14b_ckpt),
        "--output-dir", str(output_dir),
        "--device", str(device),
        "--probe-train-pairs", str(int(probe_train_pairs)),
        "--promo-pairs", str(int(promo_pairs)),
        "--n-boot", str(int(n_boot)),
    ]
    if str(candidate_seed2_ckpt).strip():
        argv.extend(["--candidate-seed2-ckpt", str(candidate_seed2_ckpt)])
    if skip_seed2:
        argv.append("--skip-seed2")
    if str(expected_stage14b_sha256).strip():
        argv.extend(["--expected-stage14b-sha256", str(expected_stage14b_sha256)])
    if dry_run:
        argv.append("--dry-run")
    if cpu_smoke:
        argv.append("--cpu-smoke")
    return argv


def build_phase2_pretrain_argv(
    *,
    cfg_path: str,
    stage14b_ckpt: str,
    output_dir: str,
    ckpt_dir: str,
    public_cache_dir: str,
    step: str,
    arm: str | None = None,
    device: str = "cuda",
    win_op_losses: bool | None = None,
    win_encoder_mode: str | None = None,
    win_real_rf_mix: bool | None = None,
    resume: bool = False,
    dry_run: bool = False,
    cpu_smoke: bool = False,
) -> list[str]:
    argv = [
        "--config", str(cfg_path),
        "--stage14b-ckpt", str(stage14b_ckpt),
        "--output-dir", str(output_dir),
        "--ckpt-dir", str(ckpt_dir),
        "--step", str(step),
        "--device", str(device),
    ]
    if public_cache_dir:
        argv.extend(["--public-cache-dir", str(public_cache_dir)])
    if arm:
        argv.extend(["--arm", str(arm)])
    if win_op_losses is not None:
        argv.append("--win-op-losses" if win_op_losses else "--no-win-op-losses")
    if win_encoder_mode is not None and str(win_encoder_mode).strip():
        argv.extend(["--win-encoder-mode", str(win_encoder_mode)])
    if win_real_rf_mix is not None:
        argv.append("--win-real-rf-mix" if win_real_rf_mix else "--no-win-real-rf-mix")
    if resume:
        argv.append("--resume")
    if dry_run:
        argv.append("--dry-run")
    if cpu_smoke:
        argv.append("--cpu-smoke")
    return argv


def _build_remote_driver_source(
    *,
    public_cache_dir: str,
    remote_module: str,
    remote_argv: Sequence[str],
    stage14b_sha256: str = EXPECTED_STAGE14B_FULL_SHA256,
) -> str:
    src = (
        REMOTE_PHASE2_DRIVER_TEMPLATE.replace('"__PUBLIC_CACHE_DIR__"', json.dumps(str(public_cache_dir)))
        .replace('"__STAGE14B_SHA256__"', json.dumps(str(stage14b_sha256)))
        .replace("__REMOTE_MODULE__", str(remote_module))
        .replace("__REMOTE_ARGV_JSON__", json.dumps(list(remote_argv)))
    )
    compile(src, "<phase2_remote_driver>", "exec")
    return src


def _chunked_upload_file(
    colab_exe: str,
    session_name: str,
    local_path: Path,
    remote_dir: str,
    remote_filename: str,
    *,
    chunk_size: int = 8_388_608,
) -> None:
    import tarfile as _tf

    expected_sha = _sha256_file(local_path)
    with tempfile.TemporaryDirectory() as td_chunks:
        gz_path = Path(td_chunks) / f"{remote_filename}.tar.gz"
        with _tf.open(gz_path, "w:gz") as tf:
            tf.add(local_path, arcname=remote_filename)
        raw_bytes = gz_path.read_bytes()
        part_uploads: list[tuple[Path, str]] = []
        n_parts = max(1, (len(raw_bytes) + chunk_size - 1) // chunk_size)
        for p_i in range(n_parts):
            part_p = Path(td_chunks) / f"{remote_filename}.tar.gz.part_{p_i:03d}"
            part_p.write_bytes(raw_bytes[p_i * chunk_size : (p_i + 1) * chunk_size])
            part_uploads.append((part_p, f"{remote_dir}/{part_p.name}"))
        upload_files_with_retries(colab_exe, session_name, part_uploads, max_attempts=3, timeout_s=300)

    reasm_script = (
        "import hashlib, tarfile\n"
        "from pathlib import Path\n"
        f"d = Path({remote_dir!r})\n"
        f"parts = sorted(d.glob({(remote_filename + '.tar.gz.part_*')!r}))\n"
        f"assert parts, {('Missing chunks for ' + remote_filename)!r}\n"
        f"gz = d / {(remote_filename + '.tar.gz')!r}\n"
        "with gz.open('wb') as wf:\n"
        "    for p in parts:\n"
        "        wf.write(p.read_bytes())\n"
        "        p.unlink()\n"
        "with tarfile.open(gz, 'r:gz') as tf:\n"
        "    try:\n"
        "        tf.extractall(d, filter='data')\n"
        "    except TypeError:\n"
        "        tf.extractall(d)\n"
        "gz.unlink()\n"
        f"out_p = d / {remote_filename!r}\n"
        "h = hashlib.sha256(out_p.read_bytes()).hexdigest()\n"
        f"assert h == {expected_sha!r}, f'Chunk upload SHA mismatch: {{h}}'\n"
    )
    run_remote_prep(colab_exe, session_name, reasm_script, max_attempts=3, timeout_s=240)


def _sync_remote_checkpoints(
    *,
    colab_exe: str,
    session_name: str,
    out_dir: Path,
    ext_ckpt_dir: Path,
) -> list[dict[str, Any]]:
    ext_ckpt_dir.mkdir(parents=True, exist_ok=True)
    manifest_p = out_dir / "_ckpt_sync_manifest.json"
    if not manifest_p.is_file():
        return []
    manifest = json.loads(manifest_p.read_text(encoding="utf-8"))
    manifest_p.unlink(missing_ok=True)
    synced: list[dict[str, Any]] = []

    for entry in manifest.get("checkpoints", []):
        fname = str(entry["filename"])
        exp_sha = str(entry["sha256"])
        parts = list(entry.get("parts", []))
        local_dest = ext_ckpt_dir / fname
        if local_dest.is_file() and _sha256_file(local_dest) == exp_sha:
            synced.append({"filename": fname, "sha256": exp_sha, "verified": True, "skipped_already_local": True})
            continue

        ok = False
        if parts:
            with tempfile.TemporaryDirectory() as td_dl:
                tmp_parts: list[Path] = []
                all_ok = True
                for p_name in parts:
                    lp = Path(td_dl) / p_name
                    cp = run_cmd(
                        [colab_exe, "download", "-s", session_name, f"{REMOTE_CKPT_SYNC_DIR}/{p_name}", str(lp)],
                        check=False,
                        timeout=300,
                    )
                    if cp.returncode != 0 or not lp.is_file():
                        all_ok = False
                        break
                    tmp_parts.append(lp)
                if all_ok:
                    tmp_out = local_dest.with_suffix(".pt.tmp")
                    with tmp_out.open("wb") as wf:
                        for lp in tmp_parts:
                            wf.write(lp.read_bytes())
                    tmp_out.replace(local_dest)
                    ok = True
        else:
            cp = run_cmd(
                [colab_exe, "download", "-s", session_name, f"{REMOTE_CKPT_DIR}/{fname}", str(local_dest)],
                check=False,
                timeout=300,
            )
            ok = cp.returncode == 0 and local_dest.is_file()

        sha_ok = bool(ok and local_dest.is_file() and _sha256_file(local_dest) == exp_sha)
        synced.append({"filename": fname, "sha256": exp_sha, "verified": sha_ok})
    return synced


def run_dry_run_preflight(
    *,
    repo: Path,
    cfg: Mapping[str, Any],
    step: str,
    arm: str | None,
    candidate_ckpt: str,
    out_dir: Path | None,
    candidate_seed2_ckpt: str = "",
    skip_seed2: bool = False,
    win_op_losses: bool | None = None,
    win_encoder_mode: str | None = None,
    win_real_rf_mix: bool | None = None,
    check_live_usage: bool = False,
) -> dict[str, Any]:
    """Validate L4-only pools, scripts, config, and optional zero-billing guard with zero GPU launch."""
    _validate_bf16_pools(L4_ONLY_POOLS)
    for label, flags, _ in L4_ONLY_POOLS:
        assert "T4" not in str(label).upper()
        assert all("T4" not in str(f).upper() for f in flags)

    compile(REMOTE_PREP_SCRIPT_V2, "<remote_prep_v2>", "exec")
    assert "including_emulation=False" in REMOTE_PREP_SCRIPT_V2
    assert '"T4" in dev_name.upper()' in REMOTE_PREP_SCRIPT_V2

    billing_checked = False
    if check_live_usage:
        colab_exe = resolve_colab_exe()
        assert_zero_active_before_start(colab_exe)
        billing_checked = True

    c1_str = str(candidate_ckpt).strip()
    c2_str = str(candidate_seed2_ckpt).strip()
    skip_s2 = bool(skip_seed2)

    if step == "eval":
        if c2_str and not c1_str:
            raise ValueError("--candidate-seed2-ckpt requires --candidate-ckpt")
        if c1_str and (not c2_str) and (not skip_s2):
            raise ValueError("--candidate-seed2-ckpt is required when --candidate-ckpt is set (or pass --skip-seed2)")
        cand1 = c1_str or f"{REMOTE_INPUTS_DIR}/seed1/phase2_global_recon_plus_op_s24101_exported.pt"
        cand2 = "" if skip_s2 else (c2_str or f"{REMOTE_INPUTS_DIR}/seed2/phase2_winner_seed2_s24202_exported.pt")
        remote_module = "research.stage14_open_signal.phase2_eval"
        remote_argv = build_phase2_eval_argv(
            candidate_ckpt=cand1,
            candidate_seed2_ckpt=cand2,
            skip_seed2=skip_s2,
            stage14b_ckpt=f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
            expected_stage14b_sha256=EXPECTED_STAGE14B_FULL_SHA256,
            output_dir=REMOTE_OUT_DIR,
            device="cuda",
        )
    else:
        remote_module = "research.stage14_open_signal.phase2_ssl_pretrain"
        remote_argv = build_phase2_pretrain_argv(
            cfg_path=f"{REMOTE_WORK_ROOT}/research/stage14_open_signal/configs/phase2_ssl_screen.json",
            stage14b_ckpt=f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
            output_dir=REMOTE_OUT_DIR,
            ckpt_dir=REMOTE_CKPT_DIR,
            public_cache_dir="/content/public_datasets",
            step=step,
            arm=arm,
            device="cuda",
            win_op_losses=win_op_losses,
            win_encoder_mode=win_encoder_mode,
            win_real_rf_mix=win_real_rf_mix,
        )

    driver_src = _build_remote_driver_source(
        public_cache_dir="/content/public_datasets",
        remote_module=remote_module,
        remote_argv=remote_argv,
    )

    bundle = _build_phase2_bundle_files(repo)
    plan = {
        "schema": "phase2_colab_l4_dry_run_v1",
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "pools": [p[0] for p in L4_ONLY_POOLS],
        "no_t4_enforced": True,
        "step": step,
        "arm": arm,
        "candidate_ckpt_set": bool(c1_str) if step == "eval" else False,
        "candidate_seed2_ckpt_set": bool(c2_str) if step == "eval" else False,
        "skip_seed2": skip_s2,
        "win_op_losses": win_op_losses,
        "win_encoder_mode": win_encoder_mode,
        "win_real_rf_mix": win_real_rf_mix,
        "remote_module": remote_module,
        "remote_argv": remote_argv,
        "driver_bytes": len(driver_src.encode("utf-8")),
        "bundle_file_count": len(bundle),
        "exposures_per_arm": int(cfg["training"]["exposures_per_arm"]),
        "billing_guard_checked": billing_checked,
        "gpu_launched": False,
    }
    if out_dir is not None:
        write_phase2_sanitized_json(out_dir / "phase2_launcher_dry_run.json", plan)
    return plan


def run_cpu_smoke_pipeline(
    *,
    cfg: Mapping[str, Any],
    out_dir: Path,
    ckpt_dir: Path,
    resume: bool = False,
) -> dict[str, Any]:
    """Run offline 2-step CPU smoke of phase2_ssl_pretrain (+ phase2_eval if present)."""
    import torch
    from .iq_frontend import ReversibleIQFrontend

    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    smoke_14b_ckpt = ckpt_dir / "_cpu_smoke_stage14b_legacy.pt"
    leg_smoke = ReversibleIQFrontend(
        hidden_size=1024,
        beta_init=0.655775,
        learn_beta=True,
        ablation_mode="full",
        seed=14001,
    )
    torch.save(
        {
            "schema": "synthetic_cpu_smoke_stage14b",
            "hidden_size": 1024,
            "beta_init": 0.655775,
            "ablation_mode": "full",
            "frontend_state_dict": leg_smoke.state_dict(),
        },
        smoke_14b_ckpt,
    )

    screen_res = run_phase2_4step_screen(
        cfg=cfg,
        step="step2",
        stage14b_ckpt_path=None,
        output_dir=out_dir,
        ckpt_dir=ckpt_dir,
        device="cpu",
        resume=resume,
        dry_run=False,
        cpu_smoke=True,
    )

    cand_rel = screen_res["arms"]["global_recon_plus_op"]["exported_checkpoint"]
    cand_ckpt = ckpt_dir / cand_rel
    eval_argv = build_phase2_eval_argv(
        candidate_ckpt=str(cand_ckpt),
        stage14b_ckpt=str(smoke_14b_ckpt),
        output_dir=str(out_dir),
        device="cpu",
        probe_train_pairs=16,
        promo_pairs=16,
        n_boot=200,
        cpu_smoke=True,
    )

    eval_invoked = False
    eval_rc: int | None = None
    if importlib.util.find_spec("research.stage14_open_signal.phase2_eval") is not None:
        cp = subprocess.run(
            [sys.executable, "-m", "research.stage14_open_signal.phase2_eval", *eval_argv],
            capture_output=True,
            text=True,
            check=False,
            env=colab_subprocess_env(),
        )
        eval_invoked = True
        eval_rc = int(cp.returncode)
        if cp.returncode != 0:
            raise RuntimeError(f"phase2_eval --cpu-smoke failed (rc={cp.returncode}):\n{cp.stdout}\n{cp.stderr}")

    smoke_report = {
        "schema": "phase2_cpu_smoke_v1",
        "pretrain_arms": list(screen_res["arms"].keys()),
        "candidate_checkpoint_name": cand_ckpt.name,
        "phase2_eval_argv": eval_argv,
        "phase2_eval_invoked": eval_invoked,
        "phase2_eval_rc": eval_rc,
    }
    write_phase2_sanitized_json(out_dir / "phase2_cpu_smoke_report.json", smoke_report)
    return smoke_report


def run_colab_l4_phase2(args: argparse.Namespace) -> int:
    repo = Path(args.repo_root).resolve()
    raw_out_dir = str(args.out_dir).strip()
    out_dir: Path | None = None
    if raw_out_dir:
        out_dir = Path(raw_out_dir)
        if not out_dir.is_absolute():
            out_dir = repo / out_dir

    cfg_path = Path(args.config)
    if not cfg_path.is_absolute():
        cfg_path = repo / cfg_path
    cfg = load_phase2_ssl_config(cfg_path)

    if args.dry_run:
        plan = run_dry_run_preflight(
            repo=repo,
            cfg=cfg,
            step=str(args.step),
            arm=args.arm,
            candidate_ckpt=str(args.candidate_ckpt),
            out_dir=out_dir,
            candidate_seed2_ckpt=str(getattr(args, "candidate_seed2_ckpt", "")),
            skip_seed2=bool(getattr(args, "skip_seed2", False)),
            win_op_losses=getattr(args, "win_op_losses", None),
            win_encoder_mode=getattr(args, "win_encoder_mode", None),
            win_real_rf_mix=getattr(args, "win_real_rf_mix", None),
            check_live_usage=bool(args.verify_live_usage),
        )
        print(f"[PHASE2-DRY-RUN] OK step={plan['step']} pools={plan['pools']} gpu_launched={plan['gpu_launched']}", flush=True)
        return 0

    if out_dir is None:
        out_dir = repo / "research/stage14_open_signal/results_phase2"
    out_dir.mkdir(parents=True, exist_ok=True)

    ext_cache = default_external_cache_dir(repo)
    ext_ckpt_dir = ext_cache / "checkpoints" / "phase2_ssl"
    ext_ckpt_dir.mkdir(parents=True, exist_ok=True)

    if args.cpu_smoke:
        smoke_res = run_cpu_smoke_pipeline(
            cfg=cfg,
            out_dir=out_dir,
            ckpt_dir=ext_ckpt_dir,
            resume=bool(args.resume),
        )
        print(f"[PHASE2-CPU-SMOKE] OK arms={smoke_res['pretrain_arms']} eval_invoked={smoke_res['phase2_eval_invoked']}", flush=True)
        return 0

    local_cand1: Path | None = None
    local_cand2: Path | None = None
    skip_s2 = bool(getattr(args, "skip_seed2", False))
    if str(args.step) == "eval":
        c1_str = str(getattr(args, "candidate_ckpt", "")).strip()
        c2_str = str(getattr(args, "candidate_seed2_ckpt", "")).strip()
        if not c1_str:
            raise ValueError("--step eval requires --candidate-ckpt")
        local_cand1 = Path(c1_str).expanduser().resolve()
        if not local_cand1.is_file():
            raise FileNotFoundError(f"Phase 2 candidate checkpoint not found: {local_cand1.name}")
        if not skip_s2:
            if not c2_str:
                raise ValueError("--step eval requires --candidate-seed2-ckpt (or pass --skip-seed2)")
            local_cand2 = Path(c2_str).expanduser().resolve()
            if not local_cand2.is_file():
                raise FileNotFoundError(f"Phase 2 seed2 checkpoint not found: {local_cand2.name}")

    local_s14b = ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    if not local_s14b.is_file():
        print(f"[PHASE2-L4] Missing external Stage 14B checkpoint: {local_s14b.name}", flush=True)
        return 2
    if _sha256_file(local_s14b) != EXPECTED_STAGE14B_FULL_SHA256:
        print("[PHASE2-L4] Stage 14B checkpoint SHA-256 mismatch", flush=True)
        return 2

    _validate_bf16_pools(L4_ONLY_POOLS)
    colab_exe = resolve_colab_exe()
    session_name = f"phase2_l4_{args.step}"
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()

    ctx = ColabBF16Session(
        colab_exe,
        session_name,
        reuse_session=str(args.reuse_session),
        pools=L4_ONLY_POOLS,
        max_rounds=max(1, int(args.l4_rounds)),
        sleep_between_rounds_s=float(args.sleep_between_rounds_s),
    )

    rc = 1
    dl_ok = False
    remote_rc: int | None = None
    synced_ckpts: list[dict[str, Any]] = []
    gpu_tier_prov: str | None = None
    probe_log_clean: list[dict[str, str]] = []

    with ctx as sess:
        if sess.gpu_tier is None:
            print("[PHASE2-L4] No L4 BF16 GPU pool available; exiting cleanly (75).", flush=True)
            return EXIT_BF16_UNAVAILABLE
        gpu_tier_prov = sess.gpu_tier
        probe_log_clean = sanitize_probe_log(sess.probe_log)
        live_sess = sess.session

        cache_cfg = setup_remote_cache(
            colab_exe,
            live_sess,
            use_drive=bool(args.use_drive_cache),
            require_drive=bool(args.require_drive),
        )
        try:
            run_remote_prep(colab_exe, live_sess, REMOTE_PREP_SCRIPT_V2, max_attempts=2, timeout_s=180)
            bundle_files = _build_phase2_bundle_files(repo)
            with tempfile.TemporaryDirectory() as td:
                empty_init = Path(td) / "__init__.py"
                empty_init.write_text("", encoding="utf-8")
                bundle_files.insert(0, (empty_init, "research/__init__.py"))
                upload_tar_bundle_with_retries(colab_exe, live_sess, bundle_files, REMOTE_WORK_ROOT, max_attempts=3, timeout_s=240)

            upload_files_with_retries(
                colab_exe,
                live_sess,
                [(local_s14b, f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt")],
                max_attempts=3,
                timeout_s=600,
            )

            # Upload resume checkpoints when present during pretraining steps
            if str(args.step) != "eval":
                for local_cp in sorted(ext_ckpt_dir.glob("phase2_*.pt")):
                    if local_cp.stat().st_size > 16_777_216:
                        _chunked_upload_file(colab_exe, live_sess, local_cp, REMOTE_CKPT_DIR, local_cp.name)
                    else:
                        upload_files_with_retries(
                            colab_exe,
                            live_sess,
                            [(local_cp, f"{REMOTE_CKPT_DIR}/{local_cp.name}")],
                            max_attempts=3,
                            timeout_s=300,
                        )

            cfg_rel = repo_rel_posix(cfg_path, repo)
            cfg_remote = f"{REMOTE_WORK_ROOT}/{cfg_rel}"
            if str(args.step) == "eval":
                assert local_cand1 is not None
                _chunked_upload_file(colab_exe, live_sess, local_cand1, f"{REMOTE_INPUTS_DIR}/seed1", local_cand1.name)
                remote_cand2 = ""
                if not skip_s2 and local_cand2 is not None:
                    _chunked_upload_file(colab_exe, live_sess, local_cand2, f"{REMOTE_INPUTS_DIR}/seed2", local_cand2.name)
                    remote_cand2 = f"{REMOTE_INPUTS_DIR}/seed2/{local_cand2.name}"
                remote_module = "research.stage14_open_signal.phase2_eval"
                remote_argv = build_phase2_eval_argv(
                    candidate_ckpt=f"{REMOTE_INPUTS_DIR}/seed1/{local_cand1.name}",
                    candidate_seed2_ckpt=remote_cand2,
                    skip_seed2=skip_s2,
                    stage14b_ckpt=f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
                    expected_stage14b_sha256=EXPECTED_STAGE14B_FULL_SHA256,
                    output_dir=REMOTE_OUT_DIR,
                    device="cuda",
                )
            else:
                if str(args.step) in ("step3", "step4", "seed2") and out_dir is not None:
                    prior_jsons: list[tuple[Path, str]] = []
                    promo_j = out_dir / "phase2_promotion_report.json"
                    if promo_j.is_file():
                        prior_jsons.append((promo_j, f"{REMOTE_OUT_DIR}/{promo_j.name}"))
                    for ts_j in sorted(out_dir.glob("train_summary_*.json")):
                        if ts_j.is_file():
                            prior_jsons.append((ts_j, f"{REMOTE_OUT_DIR}/{ts_j.name}"))
                    if prior_jsons:
                        upload_files_with_retries(colab_exe, live_sess, prior_jsons, max_attempts=3, timeout_s=120)

                remote_module = "research.stage14_open_signal.phase2_ssl_pretrain"
                remote_argv = build_phase2_pretrain_argv(
                    cfg_path=cfg_remote,
                    stage14b_ckpt=f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
                    output_dir=REMOTE_OUT_DIR,
                    ckpt_dir=REMOTE_CKPT_DIR,
                    public_cache_dir=cache_cfg.public_cache_dir,
                    step=str(args.step),
                    arm=args.arm,
                    device="cuda",
                    win_op_losses=getattr(args, "win_op_losses", None),
                    win_encoder_mode=getattr(args, "win_encoder_mode", None),
                    win_real_rf_mix=getattr(args, "win_real_rf_mix", None),
                    resume=bool(args.resume),
                )

            driver_src = _build_remote_driver_source(
                public_cache_dir=cache_cfg.public_cache_dir,
                remote_module=remote_module,
                remote_argv=remote_argv,
            )
            remote_drv_path = "/content/_driver_phase2.py"
            remote_stdout_path = "/content/_driver_phase2.stdout"
            remote_pid_path = "/content/_driver_phase2.pid"
            with tempfile.TemporaryDirectory() as td:
                drv_p = Path(td) / "_driver_phase2.py"
                drv_p.write_text(driver_src, encoding="utf-8")
                upload_files_with_retries(colab_exe, live_sess, [(drv_p, remote_drv_path)], max_attempts=3, timeout_s=120)

            launch_src = (
                "import subprocess, sys\n"
                "from pathlib import Path\n"
                f"log_p = Path({remote_stdout_path!r})\n"
                f"pid_p = Path({remote_pid_path!r})\n"
                "done_p = Path('/content/phase2_out/_driver_done.json')\n"
                "if done_p.exists():\n"
                "    done_p.unlink()\n"
                "lf = log_p.open('wb')\n"
                "proc = subprocess.Popen(\n"
                f"    [sys.executable, '-u', {remote_drv_path!r}],\n"
                "    stdin=subprocess.DEVNULL,\n"
                "    stdout=lf,\n"
                "    stderr=subprocess.STDOUT,\n"
                "    start_new_session=True,\n"
                "    close_fds=True,\n"
                ")\n"
                "lf.close()\n"
                "pid_p.write_text(str(proc.pid), encoding='utf-8')\n"
            )
            run_remote_prep(colab_exe, live_sess, launch_src, max_attempts=3, timeout_s=120)

            offset = 0
            poll_failures = 0
            dead_polls = 0
            poll_deadline = time.monotonic() + float(args.poll_timeout_s)
            with tempfile.TemporaryDirectory() as td_poll:
                poll_p = Path(td_poll) / "_poll_phase2.py"
                while time.monotonic() < poll_deadline:
                    poll_src = (
                        "import base64, json, os\n"
                        "from pathlib import Path\n"
                        f"off = {offset}\n"
                        f"log_p = Path({remote_stdout_path!r})\n"
                        f"pid_p = Path({remote_pid_path!r})\n"
                        "done_p = Path('/content/phase2_out/_driver_done.json')\n"
                        "chunk = b''\n"
                        "new_off = off\n"
                        "if log_p.is_file():\n"
                        "    with log_p.open('rb') as fp:\n"
                        "        fp.seek(off)\n"
                        "        chunk = fp.read(262144)\n"
                        "        new_off = fp.tell()\n"
                        "done = done_p.is_file()\n"
                        "alive = False\n"
                        "if pid_p.is_file():\n"
                        "    try:\n"
                        "        pid = int(pid_p.read_text(encoding='utf-8').strip())\n"
                        "        os.kill(pid, 0)\n"
                        "        alive = True\n"
                        "    except Exception:\n"
                        "        alive = False\n"
                        "meta = {'offset': new_off, 'done': done, 'alive': alive, 'chunk_b64': base64.b64encode(chunk).decode('ascii')}\n"
                        "print('__POLL_META__=' + json.dumps(meta), flush=True)\n"
                    )
                    poll_p.write_text(poll_src, encoding="utf-8")
                    try:
                        cp = run_cmd([colab_exe, "exec", "-s", live_sess, "--timeout", "60", "-f", str(poll_p)], check=False, timeout=90)
                    except subprocess.TimeoutExpired:
                        poll_failures += 1
                        if poll_failures >= 12:
                            break
                        time.sleep(15.0)
                        continue
                    meta_line = None
                    for line in (cp.stdout or "").splitlines():
                        if line.startswith("__POLL_META__="):
                            meta_line = line[len("__POLL_META__=") :]
                    if cp.returncode != 0 or meta_line is None:
                        poll_failures += 1
                        if poll_failures >= 12:
                            break
                        time.sleep(15.0)
                        continue
                    poll_failures = 0
                    meta = json.loads(meta_line)
                    offset = int(meta["offset"])
                    b64 = str(meta.get("chunk_b64", ""))
                    if b64:
                        print(base64.b64decode(b64).decode("utf-8", errors="replace"), end="", flush=True)
                    if meta.get("done"):
                        break
                    if not meta.get("alive"):
                        dead_polls += 1
                        if dead_polls >= 2:
                            break
                        time.sleep(5.0)
                    else:
                        dead_polls = 0
                        time.sleep(20.0)
        finally:
            dl_ok, remote_rc = download_tar_and_extract(colab_exe, live_sess, REMOTE_TAR_PATH, out_dir, max_attempts=3, timeout_s=300)
            (out_dir / "remote_exit_code.txt").unlink(missing_ok=True)
            for p in out_dir.rglob("*"):
                if p.is_file() and p.suffix in {".log", ".json", ".md"}:
                    sanitize_log_file(p)
            synced_ckpts = _sync_remote_checkpoints(
                colab_exe=colab_exe,
                session_name=live_sess,
                out_dir=out_dir,
                ext_ckpt_dir=ext_ckpt_dir,
            )

        all_ckpts_ok = all(bool(c.get("verified", False)) for c in synced_ckpts)
        rc = 0 if (dl_ok and remote_rc == 0 and all_ckpts_ok) else (remote_rc if (remote_rc is not None and remote_rc != 0) else 1)
        meta_out = {
            "schema": "phase2_colab_l4_launcher_meta_v1",
            "step": str(args.step),
            "arm": args.arm,
            "started_utc": started_utc,
            "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "gpu_tier_provisioned": gpu_tier_prov,
            "download_ok": bool(dl_ok),
            "remote_rc": remote_rc,
            "synced_checkpoints": synced_ckpts,
            "launcher_rc": rc,
            "probe_log": probe_log_clean,
        }
        write_phase2_sanitized_json(out_dir / f"launcher_meta_phase2_{args.step}.json", meta_out)

    return rc


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Colab Pro+ L4 BF16 Runner for Phase 2 SSL & Eval")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--config", type=str, default="research/stage14_open_signal/configs/phase2_ssl_screen.json")
    ap.add_argument("--out-dir", type=str, default="")
    ap.add_argument("--step", type=str, default="all", choices=list(PHASE2_STEPS))
    ap.add_argument("--arm", type=str, default=None)
    ap.add_argument("--candidate-ckpt", type=str, default="")
    ap.add_argument("--candidate-seed2-ckpt", type=str, default="")
    ap.add_argument("--skip-seed2", action="store_true")
    ap.add_argument("--win-op-losses", action=argparse.BooleanOptionalAction, default=None)
    ap.add_argument("--win-encoder-mode", type=str, default=None, choices=("global_4layer", "local_only"))
    ap.add_argument("--win-real-rf-mix", action=argparse.BooleanOptionalAction, default=None)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--l4-rounds", type=int, default=6)
    ap.add_argument("--sleep-between-rounds-s", type=float, default=45.0)
    ap.add_argument("--poll-timeout-s", type=float, default=28800.0)
    ap.add_argument("--use-drive-cache", action=argparse.BooleanOptionalAction, default=True)
    ap.add_argument("--require-drive", action="store_true")
    ap.add_argument("--reuse-session", type=str, default="")
    ap.add_argument("--verify-live-usage", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--cpu-smoke", action="store_true")
    args = ap.parse_args(argv)
    return run_colab_l4_phase2(args)


__all__ = [
    "L4_ONLY_POOLS",
    "EXPECTED_STAGE14B_FULL_SHA256",
    "PHASE2_STEPS",
    "REMOTE_PREP_SCRIPT_V2",
    "build_phase2_eval_argv",
    "build_phase2_pretrain_argv",
    "run_dry_run_preflight",
    "run_cpu_smoke_pipeline",
    "run_colab_l4_phase2",
    "main",
]

if __name__ == "__main__":
    raise SystemExit(main())
