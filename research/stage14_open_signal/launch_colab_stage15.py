"""Zero-Leak Colab BF16 GPU CLI Launcher for EM-FloatFormer Stage 15 (Legacy Pilot v1 + M3B.1d Q7).

Policy & Guarantees:
  - Uses shared ``colab_utils`` resilient BF16 provisioning, tarball upload/download retries,
    and persistent external cache (Drive when mounted, /content fallback + local tar sync).
  - Refuses to start unless ``colab usage`` reports ``Active assignments: 0`` and ``0.00/hr``.
  - Probes ONLY qualifying BF16 GPU pools (A100, L4, A100-HM, H100, G4); NEVER downgrades to T4.
  - Strictly sequential L4 BF16 -> A100 BF16 execution in ``--mode m3b_1d_q7``:
    guarantees ``colab stop`` + ``Active assignments: 0`` (``0.00/hr``) between sessions.
  - Preserves ``--mode pilot_v1`` (default) for full backward compatibility with Stage 15 Pilot v1.
"""
from __future__ import annotations

import argparse
import ast
import base64
import datetime as dt
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Mapping, Sequence

from .colab_utils import (
    ColabBF16Session,
    DEFAULT_BF16_POOLS,
    EXIT_BF16_UNAVAILABLE,
    download_tar_and_extract,
    repo_rel_posix,
    resolve_colab_exe,
    run_cmd,
    run_remote_prep,
    sanitize_for_hygiene,
    sanitize_log_file,
    sanitize_probe_log,
    setup_remote_cache,
    upload_files_with_retries,
    upload_tar_bundle_with_retries,
)
from .public_datasets import default_external_cache_dir
from .q7_kernel_benchmark import (
    render_q7_admission_summary_md,
    write_sanitized_json,
)

SESSION_NAME = "stage15_pilot"
BF16_POOLS = DEFAULT_BF16_POOLS
L4_ONLY_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("L4", ("--gpu", "L4"), 75),
)
A100_ONLY_POOLS: tuple[tuple[str, tuple[str, ...], int], ...] = (
    ("A100", ("--gpu", "A100"), 75),
    ("A100-HM", ("--gpu", "A100", "--high-mem"), 75),
)
EXPECTED_STAGE14B_FULL_SHA256 = "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"

REMOTE_WORK_ROOT = "/content/stage15_work"
REMOTE_INPUTS_DIR = "/content/stage15_inputs"
REMOTE_REAL_IQ_DIR = "/content/stage15_inputs/real_anchors"
REMOTE_OUT_DIR = "/content/stage15_pilot_out"
REMOTE_TAR_PATH = "/content/stage15_pilot_out.tar.gz"
REMOTE_CKPT_TAR_PATH = "/content/stage15_pilot_checkpoints.tar.gz"

REMOTE_Q7_OUT_DIR = "/content/q7_out"
REMOTE_Q7_TAR_PATH = "/content/q7_out.tar.gz"
REMOTE_SHARED_ARTIFACTS_DIR = "/content/m3b_shared_artifacts"
REMOTE_SHARED_ARTIFACTS_TAR = "/content/m3b_shared_artifacts.tar.gz"
REMOTE_PUBLIC_IQ_TAR = "/content/m3b_public_iq_cache.tar.gz"

REMOTE_PILOT_V2_OUT_DIR = "/content/pilot_v2_out"
REMOTE_PILOT_V2_CKPT_DIR = "/content/pilot_v2_ckpts"
REMOTE_PILOT_V2_TAR_PATH = "/content/pilot_v2_out.tar.gz"
REMOTE_PILOT_V2_CKPT_SYNC_DIR = "/content/_ckpt_sync_parts"

PILOT_V2_SUB_ACTIONS: tuple[str, ...] = (
    "frozen_baseline",
    "train_arm",
    "eval_curve",
    "select_curve",
    "eval_qual",
    "train_bridge",
    "eval_qual_bridge",
    "diagnostic",
    "full_pipeline",
)
ARM_SCOPED_PILOT_V2_SUB_ACTIONS: tuple[str, ...] = ("train_arm", "eval_curve", "eval_qual")
CKPT_PRODUCING_SUB_ACTIONS: tuple[str, ...] = ("train_arm", "train_bridge", "diagnostic", "full_pipeline")


def _pilot_v2_action_tag(sub_action: str, arm: str = "") -> str:
    if sub_action in ARM_SCOPED_PILOT_V2_SUB_ACTIONS and str(arm).strip():
        return f"{sub_action}_{str(arm).strip()}"
    return str(sub_action)

REMOTE_PREP_SCRIPT_V2 = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage15_work/research/stage14_open_signal/configs",
    "/content/stage15_inputs/real_anchors",
    "/content/pilot_v2_out",
    "/content/pilot_v2_ckpts",
    "/content/m3b_shared_artifacts",
    "/content/_ckpt_sync_parts",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
if not torch.cuda.is_available():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot v2")
dev_name = torch.cuda.get_device_name(0)
props = torch.cuda.get_device_properties(0)
bf16_native = (
    bool(torch.cuda.is_bf16_supported(including_emulation=False))
    if "including_emulation" in getattr(torch.cuda.is_bf16_supported, "__code__", type("", (), {"co_varnames": ()})).co_varnames
    else bool(torch.cuda.is_bf16_supported())
)
print("GPU:", dev_name,
      "sm:", f"{props.major}.{props.minor}",
      "vram_gb:", round(props.total_memory / (1024**3), 2),
      "bf16_native:", bf16_native,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
if ("T4" in dev_name.upper()) or (props.major < 8) or (not bf16_native):
    raise RuntimeError(f"Qualifying native BF16 GPU (A100/L4/H100/G4, SM>=8.0) required; got {dev_name}")

def _parse_ver(v):
    out = []
    for p in str(v).split(".")[:3]:
        digits = "".join(ch for ch in p if ch.isdigit())
        out.append(int(digits) if digits else 0)
    while len(out) < 3:
        out.append(0)
    return tuple(out)

need_upgrade = False
try:
    import transformers
    print("transformers found:", transformers.__version__, flush=True)
    if _parse_ver(transformers.__version__) < (5, 24, 0):
        need_upgrade = True
except Exception as e:
    print("transformers missing/incompatible:", repr(e), flush=True)
    need_upgrade = True

if need_upgrade:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "--upgrade", "transformers>=5.24.0", "accelerate"])
    ver = subprocess.check_output(
        [sys.executable, "-c", "import transformers; print(transformers.__version__)"],
        text=True,
    ).strip()
    print("Upgraded transformers OK:", ver, flush=True)
'''

REMOTE_PREP_SCRIPT = r'''
import pathlib, subprocess, sys
for d in [
    "/content/stage15_work/research/stage14_open_signal/configs",
    "/content/stage15_inputs/real_anchors",
    "/content/stage15_pilot_out",
    "/content/q7_out",
    "/content/m3b_shared_artifacts",
    "/content/hf_cache",
]:
    pathlib.Path(d).mkdir(parents=True, exist_ok=True)
import torch
print("GPU:", torch.cuda.get_device_name(0) if torch.cuda.is_available() else "NONE",
      "vram_gb:", round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if torch.cuda.is_available() else 0.0,
      "bf16_native:", bool(torch.cuda.is_bf16_supported()) if torch.cuda.is_available() else False,
      "torch:", torch.__version__, "cuda:", torch.version.cuda, flush=True)
if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
    raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15")

def _parse_ver(v):
    out = []
    for p in str(v).split(".")[:3]:
        digits = "".join(ch for ch in p if ch.isdigit())
        out.append(int(digits) if digits else 0)
    while len(out) < 3:
        out.append(0)
    return tuple(out)

need_upgrade = False
try:
    import transformers
    from transformers import Qwen3_5ForConditionalGeneration  # noqa: F401
    print("transformers found:", transformers.__version__, flush=True)
    if _parse_ver(transformers.__version__) < (5, 24, 0):
        need_upgrade = True
except Exception as e:
    print("transformers missing/incompatible for Qwen3.5:", repr(e), flush=True)
    need_upgrade = True

if need_upgrade:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "--upgrade", "transformers>=5.24.0", "accelerate"])
    ver = subprocess.check_output(
        [sys.executable, "-c", "import transformers; from transformers import Qwen3_5ForConditionalGeneration; print(transformers.__version__)"],
        text=True,
    ).strip()
    print("Upgraded transformers OK:", ver, flush=True)
'''

REMOTE_EXEC_TEMPLATE = r'''
import hashlib, os, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "__HF_HOME__"
os.environ["STAGE14_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage15_work"

def _sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            h.update(b)
    return h.hexdigest()

s14b_ckpt = Path("/content/stage15_inputs/stage14b_full_final.pt")
assert s14b_ckpt.is_file(), f"Missing uploaded checkpoint: {s14b_ckpt}"
actual_ckpt_sha = _sha256(s14b_ckpt)
assert actual_ckpt_sha == "__STAGE14B_SHA256__", f"Remote Stage 14B SHA mismatch: {actual_ckpt_sha}"
print("[REMOTE] Verified stage14b_full_final.pt SHA-256:", actual_ckpt_sha, flush=True)

expected_camras_sha = "__CAMRAS_SHA256__"
camras_path = Path("/content/stage15_inputs/real_anchors/camras_iq_7883687.raw")
if expected_camras_sha:
    assert camras_path.is_file(), f"Missing uploaded camras_iq_7883687.raw"
    actual_camras_sha = _sha256(camras_path)
    assert actual_camras_sha == expected_camras_sha, f"Remote CAMRAS SHA mismatch: {actual_camras_sha}"
    print("[REMOTE] Verified camras_iq_7883687.raw SHA-256:", actual_camras_sha, flush=True)

out_dir = Path("/content/stage15_pilot_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)
ckpt_dir = Path("__CHECKPOINTS_DIR__") / "stage15_pilot"
if ckpt_dir.exists():
    shutil.rmtree(ckpt_dir)
ckpt_dir.mkdir(parents=True, exist_ok=True)
log_path = out_dir / "run.log"

cmd = [
    sys.executable, "-u", "-m", "research.stage14_open_signal.stage15_train",
    "--config", "/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot.json",
    "--stage14b-checkpoint", str(s14b_ckpt),
    "--output-dir", str(out_dir),
    "--checkpoint-dir", str(ckpt_dir),
    "--real-iq-dir", "/content/stage15_inputs/real_anchors",
    "--public-cache-dir", "__PUBLIC_CACHE_DIR__",
    "--max-wall-s", "__MAX_WALL_S__",
]
print("[REMOTE] Running:", " ".join(cmd), flush=True)
with log_path.open("w", encoding="utf-8") as lf:
    proc = subprocess.Popen(
        cmd,
        cwd="/content/stage15_work",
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
    rc = proc.wait()
print(f"[REMOTE] stage15_train exited with rc={rc}", flush=True)
(out_dir / "remote_exit_code.txt").write_text(str(rc) + "\n", encoding="utf-8")

allowed_names = {
    "stage15_pilot_report.json",
    "STAGE15_PILOT_REPORT.md",
    "stage15_pilot_summary.png",
    "run.log",
    "remote_exit_code.txt",
}
tar_path = Path("/content/stage15_pilot_out.tar.gz")
if tar_path.exists():
    tar_path.unlink()
with tarfile.open(tar_path, "w:gz") as tf:
    for p in sorted(out_dir.rglob("*")):
        if p.is_file() and p.name in allowed_names:
            tf.add(p, arcname=p.relative_to(out_dir).as_posix())
print(f"[REMOTE] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)

ckpt_tar = Path("/content/stage15_pilot_checkpoints.tar.gz")
if ckpt_tar.exists():
    ckpt_tar.unlink()
with tarfile.open(ckpt_tar, "w:gz") as tf:
    for p in sorted(ckpt_dir.glob("*")):
        if p.is_file() and (p.name.endswith("_final.pt") or p.name == "per_member_diagnostics.jsonl.gz"):
            tf.add(p, arcname=p.name)
if ckpt_tar.is_file():
    print(f"[REMOTE] Packaged checkpoints {ckpt_tar} ({ckpt_tar.stat().st_size} bytes)", flush=True)

if rc != 0:
    raise RuntimeError(f"stage15_train failed with rc={rc}")
'''


REMOTE_M3B_1D_TEMPLATE = r'''
import hashlib, json, os, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "__HF_HOME__"
os.environ["STAGE14_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage15_work"

def _sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            h.update(b)
    return h.hexdigest()

gpu_tier = "__GPU_TIER__"
gpu_slug = gpu_tier.lower()
cfg_path = "/content/stage15_work/research/stage14_open_signal/configs/stage15_pilot_v2.json"
s14b_ckpt = Path("/content/stage15_inputs/stage14b_full_final.pt")
assert s14b_ckpt.is_file(), f"Missing uploaded checkpoint: {s14b_ckpt}"
actual_ckpt_sha = _sha256(s14b_ckpt)
assert actual_ckpt_sha == "__STAGE14B_SHA256__", f"Remote Stage 14B SHA mismatch: {actual_ckpt_sha}"
print(f"[REMOTE-{gpu_tier}] Verified stage14b_full_final.pt SHA-256: {actual_ckpt_sha}", flush=True)

pub_dir = Path("__PUBLIC_CACHE_DIR__")
pub_dir.mkdir(parents=True, exist_ok=True)
out_dir = Path("/content/q7_out")
if out_dir.exists():
    shutil.rmtree(out_dir)
out_dir.mkdir(parents=True, exist_ok=True)

art_dir = Path("/content/m3b_shared_artifacts")
art_dir.mkdir(parents=True, exist_ok=True)
shared_init_path = art_dir / "stage15_pilot_v2_shared_init.pt"
pilot_manifest_path = art_dir / "m3b_pretokenized_stream_manifest.pt"
bridge_manifest_path = art_dir / "m3b_bridge_pretokenized_stream.pt"
drive_art_dir = Path("__CHECKPOINTS_DIR__") / "stage15_pilot_v2"
drive_art_dir.mkdir(parents=True, exist_ok=True)

log_path = out_dir / f"run_{gpu_slug}.log"
build_artifacts = (__BUILD_ARTIFACTS__)
candidate_bsz = int(__CANDIDATE_BSZ__)

def _run_step(label: str, cmd: list[str], *, check: bool = True) -> int:
    print(f"[REMOTE-{gpu_tier}] === {label} ===", flush=True)
    print(f"[REMOTE-{gpu_tier}] $ {' '.join(cmd)}", flush=True)
    with log_path.open("a", encoding="utf-8") as lf:
        lf.write(f"\n=== {label} ===\n$ {' '.join(cmd)}\n")
        lf.flush()
        proc = subprocess.Popen(
            cmd,
            cwd="/content/stage15_work",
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
        rc = proc.wait()
    print(f"[REMOTE-{gpu_tier}] [{label}] rc={rc}", flush=True)
    if check and rc != 0:
        raise RuntimeError(f"Step {label!r} failed with rc={rc}")
    return rc

overall_rc = 0
try:
    if build_artifacts:
        _run_step(
            "prefetch_iq",
            [
                sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
                "--mode", "prefetch_iq",
                "--config", cfg_path,
                "--public-cache-dir", str(pub_dir),
                "--output-json", str(art_dir / "prefetch_iq_meta.json"),
            ],
        )
        _run_step(
            "init_lora",
            [
                sys.executable, "-u", "-m", "research.stage14_open_signal.stage15_train",
                "--mode", "init_lora",
                "--config", cfg_path,
                "--shared-lora-init-path", str(shared_init_path),
            ],
        )
        assert shared_init_path.is_file(), "Missing generated shared LoRA init"
        (art_dir / "init_lora_meta.json").write_text(
            json.dumps(
                {
                    "filename": shared_init_path.name,
                    "file_sha256": _sha256(shared_init_path),
                    "seed": 15002,
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        _run_step(
            "build_pilot_stream",
            [
                sys.executable, "-u", "-m", "research.stage14_open_signal.stage15_train",
                "--mode", "build_stream",
                "--config", cfg_path,
                "--stream-manifest-path", str(pilot_manifest_path),
                "--public-cache-dir", str(pub_dir),
            ],
        )
        assert pilot_manifest_path.is_file(), "Missing generated pilot stream manifest"
        import torch as _t
        _pm = _t.load(pilot_manifest_path, map_location="cpu", weights_only=False)
        (art_dir / "pilot_stream_meta.json").write_text(
            json.dumps(
                {
                    "filename": pilot_manifest_path.name,
                    "file_sha256": _sha256(pilot_manifest_path),
                    "manifest_sha256": _pm["manifest_sha256"],
                    "accounting": _pm["accounting"],
                    "num_windows": len(_pm["windows"]),
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        del _pm
        _run_step(
            "build_bridge_stream",
            [
                sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
                "--mode", "build_bridge_stream",
                "--config", cfg_path,
                "--stream-manifest-path", str(bridge_manifest_path),
                "--public-cache-dir", str(pub_dir),
                "--output-json", str(art_dir / "bridge_stream_meta.json"),
            ],
        )
        for p in art_dir.glob("*"):
            if p.is_file():
                shutil.copy2(p, drive_art_dir / p.name)
    else:
        exp_init_sha = "__EXPECTED_INIT_SHA256__"
        exp_pilot_sha = "__EXPECTED_PILOT_SHA256__"
        exp_bridge_sha = "__EXPECTED_BRIDGE_SHA256__"
        assert shared_init_path.is_file(), f"Missing uploaded {shared_init_path}"
        assert pilot_manifest_path.is_file(), f"Missing uploaded {pilot_manifest_path}"
        if exp_init_sha:
            act_i = _sha256(shared_init_path)
            assert act_i == exp_init_sha, f"shared_init SHA mismatch: {act_i} != {exp_init_sha}"
        if exp_pilot_sha:
            act_p = _sha256(pilot_manifest_path)
            assert act_p == exp_pilot_sha, f"pilot_manifest SHA mismatch: {act_p} != {exp_pilot_sha}"
        if exp_bridge_sha and bridge_manifest_path.is_file():
            act_b = _sha256(bridge_manifest_path)
            assert act_b == exp_bridge_sha, f"bridge_manifest SHA mismatch: {act_b} != {exp_bridge_sha}"
        print(f"[REMOTE-{gpu_tier}] Verified uploaded shared init + stream manifests SHA-256.", flush=True)
        _run_step(
            "prefetch_iq",
            [
                sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
                "--mode", "prefetch_iq",
                "--config", cfg_path,
                "--public-cache-dir", str(pub_dir),
                "--output-json", str(out_dir / f"prefetch_iq_meta_{gpu_slug}.json"),
            ],
        )

    # Phase 1: Patched PyTorch reference baseline in fresh Python subprocess FIRST
    ref_json = out_dir / f"ref_report_{gpu_slug}.json"
    _run_step(
        "q7_pytorch_ref",
        [
            sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
            "--mode", "run_backend",
            "--backend", "pytorch_ref",
            "--gpu-tier", gpu_tier,
            "--config", cfg_path,
            "--stage14b-checkpoint", str(s14b_ckpt),
            "--shared-lora-init-path", str(shared_init_path),
            "--stream-manifest-path", str(pilot_manifest_path),
            "--public-cache-dir", str(pub_dir),
            "--output-json", str(ref_json),
        ],
    )

    # Phase 2: Isolated binary-only wheel probe/install
    wheel_json = out_dir / f"wheel_install_{gpu_slug}.json"
    _run_step(
        "install_fast_wheels",
        [
            sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
            "--mode", "install_fast_wheels",
            "--output-json", str(wheel_json),
        ],
    )
    wh_data = json.loads(wheel_json.read_text(encoding="utf-8"))
    any_fast_installed = bool(
        wh_data.get("core_stack_pinned", False)
        and (
            wh_data.get("causal_conv1d", {}).get("installed", False)
            or wh_data.get("flash_linear_attention", {}).get("installed", False)
        )
    )

    fast_json = out_dir / f"fast_report_{gpu_slug}.json"
    if any_fast_installed:
        _run_step(
            "q7_fast_stack",
            [
                sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
                "--mode", "run_backend",
                "--backend", "fast_stack",
                "--gpu-tier", gpu_tier,
                "--config", cfg_path,
                "--stage14b-checkpoint", str(s14b_ckpt),
                "--shared-lora-init-path", str(shared_init_path),
                "--stream-manifest-path", str(pilot_manifest_path),
                "--public-cache-dir", str(pub_dir),
                "--wheel-info-json", str(wheel_json),
                "--output-json", str(fast_json),
            ],
            check=False,
        )

    # Phase 3: Finalize GPU Q7 admission report
    final_q7_json = out_dir / f"q7_kernel_benchmark_{gpu_slug}.json"
    fin_cmd = [
        sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
        "--mode", "finalize_gpu_report",
        "--gpu-tier", gpu_tier,
        "--ref-json", str(ref_json),
        "--wheel-info-json", str(wheel_json),
        "--output-json", str(final_q7_json),
    ]
    if fast_json.is_file():
        fin_cmd.extend(["--fast-json", str(fast_json)])
    _run_step("finalize_gpu_report", fin_cmd)

    adm_data = json.loads(final_q7_json.read_text(encoding="utf-8"))
    selected_backend = str(adm_data["selected_backend"])
    if selected_backend == "pytorch_ref" and any_fast_installed:
        print(f"[REMOTE-{gpu_tier}] Uninstalling fast-stack packages so parity runs on pure pytorch_ref...", flush=True)
        subprocess.run(
            [sys.executable, "-m", "pip", "uninstall", "-y", "-q", "flash-linear-attention", "fla-core", "causal-conv1d"],
            check=False,
        )

    # Phase 4: B>1 parity check on the qualified backend in fresh subprocess
    parity_json = out_dir / f"b_gt_1_parity_{gpu_slug}.json"
    _run_step(
        "eval_b_gt_1_parity",
        [
            sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
            "--mode", "eval_b_gt_1_parity",
            "--backend", selected_backend,
            "--gpu-tier", gpu_tier,
            "--config", cfg_path,
            "--stage14b-checkpoint", str(s14b_ckpt),
            "--public-cache-dir", str(pub_dir),
            "--candidate-batch-size", str(candidate_bsz),
            "--output-json", str(parity_json),
        ],
    )
except Exception as exc:
    overall_rc = 1
    print(f"[REMOTE-{gpu_tier}] ERROR: {exc!r}", flush=True)
finally:
    (out_dir / "remote_exit_code.txt").write_text(str(overall_rc) + "\n", encoding="utf-8")
    q7_tar = Path("/content/q7_out.tar.gz")
    if q7_tar.exists():
        q7_tar.unlink()
    keep_files = {
        f"q7_kernel_benchmark_{gpu_slug}.json",
        f"b_gt_1_parity_{gpu_slug}.json",
        f"ref_report_{gpu_slug}.json",
        f"fast_report_{gpu_slug}.json",
        f"wheel_install_{gpu_slug}.json",
        f"run_{gpu_slug}.log",
        "remote_exit_code.txt",
    }
    with tarfile.open(q7_tar, "w:gz") as tf:
        for p in sorted(out_dir.glob("*")):
            if p.is_file() and p.name in keep_files:
                tf.add(p, arcname=p.name)
    print(f"[REMOTE-{gpu_tier}] Packaged {q7_tar} ({q7_tar.stat().st_size} bytes)", flush=True)

    if build_artifacts:
        sh_tar = Path("/content/m3b_shared_artifacts.tar.gz")
        if sh_tar.exists():
            sh_tar.unlink()
        with tarfile.open(sh_tar, "w:gz") as tf:
            for p in sorted(art_dir.glob("*")):
                if p.is_file():
                    tf.add(p, arcname=p.name)
        print(f"[REMOTE-{gpu_tier}] Packaged {sh_tar} ({sh_tar.stat().st_size} bytes)", flush=True)

        pub_tar = Path("/content/m3b_public_iq_cache.tar.gz")
        if pub_tar.exists():
            pub_tar.unlink()
        with tarfile.open(pub_tar, "w") as tf:
            for p in sorted(pub_dir.glob("*")):
                if p.is_file() and not p.name.startswith("."):
                    tf.add(p, arcname=p.name)
        print(f"[REMOTE-{gpu_tier}] Packaged {pub_tar} ({pub_tar.stat().st_size} bytes)", flush=True)

    done_tmp = out_dir / "_driver_done.json.tmp"
    done_tmp.write_text(json.dumps({"rc": overall_rc}), encoding="utf-8")
    done_tmp.replace(out_dir / "_driver_done.json")

if overall_rc != 0:
    raise RuntimeError(f"M3B.1d remote driver failed with rc={overall_rc}")
'''


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            buf = f.read(1024 * 1024)
            if not buf:
                break
            h.update(buf)
    return h.hexdigest()


def _build_stage14_bundle_files(repo: Path) -> list[tuple[Path, str]]:
    s14_dir = repo / "research" / "stage14_open_signal"
    return [
        (s14_dir / "__init__.py", "research/stage14_open_signal/__init__.py"),
        (s14_dir / "colab_utils.py", "research/stage14_open_signal/colab_utils.py"),
        (s14_dir / "iq_frontend.py", "research/stage14_open_signal/iq_frontend.py"),
        (s14_dir / "gated_lora.py", "research/stage14_open_signal/gated_lora.py"),
        (s14_dir / "analytic_sim.py", "research/stage14_open_signal/analytic_sim.py"),
        (s14_dir / "atomic_suite.py", "research/stage14_open_signal/atomic_suite.py"),
        (s14_dir / "structured_eval.py", "research/stage14_open_signal/structured_eval.py"),
        (s14_dir / "public_datasets.py", "research/stage14_open_signal/public_datasets.py"),
        (s14_dir / "plotting.py", "research/stage14_open_signal/plotting.py"),
        (s14_dir / "stage14b_align.py", "research/stage14_open_signal/stage14b_align.py"),
        (s14_dir / "stage15_train.py", "research/stage14_open_signal/stage15_train.py"),
        (s14_dir / "run_stage14a_qwen_verify.py", "research/stage14_open_signal/run_stage14a_qwen_verify.py"),
        (s14_dir / "q7_kernel_benchmark.py", "research/stage14_open_signal/q7_kernel_benchmark.py"),
        (s14_dir / "configs" / "stage15_pilot.json", "research/stage14_open_signal/configs/stage15_pilot.json"),
        (s14_dir / "configs" / "stage15_pilot_v2.json", "research/stage14_open_signal/configs/stage15_pilot_v2.json"),
    ]


def _run_legacy_pilot_v1(args: argparse.Namespace) -> int:
    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    ext_cache = default_external_cache_dir(repo)
    local_s14b_ckpt = ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    if not local_s14b_ckpt.is_file():
        print(f"[CLI] Missing external Stage 14B checkpoint: {local_s14b_ckpt.name}", flush=True)
        return 2
    local_ckpt_sha = _sha256_file(local_s14b_ckpt)
    if local_ckpt_sha != EXPECTED_STAGE14B_FULL_SHA256:
        print(
            f"[CLI] Stage 14B checkpoint SHA-256 mismatch: {local_ckpt_sha} != {EXPECTED_STAGE14B_FULL_SHA256}",
            flush=True,
        )
        return 2
    print(f"[CLI] Verified local stage14b_full_final.pt SHA-256: {local_ckpt_sha}", flush=True)

    local_camras = ext_cache / "camras_iq_7883687.raw"
    camras_shard_bytes = 8_388_608
    camras_sha = ""
    if local_camras.is_file():
        with local_camras.open("rb") as cf:
            shard_data = cf.read(camras_shard_bytes)
        camras_sha = hashlib.sha256(shard_data).hexdigest()
        print(f"[CLI] Verified local camras_iq_7883687.raw ({len(shard_data)} B shard) SHA-256: {camras_sha}", flush=True)

    colab_exe = resolve_colab_exe()
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    try:
        ctx = ColabBF16Session(
            colab_exe,
            SESSION_NAME,
            reuse_session=args.reuse_session,
            pools=BF16_POOLS,
            max_rounds=max(1, int(args.bf16_rounds)),
            sleep_between_rounds_s=float(args.sleep_between_rounds_s),
        )
    except Exception as exc:
        print(f"[CLI] {exc}", flush=True)
        return 2

    rc = 1
    try:
        with ctx as sess:
            if sess.gpu_tier is None:
                print("[CLI] No qualifying BF16 GPU pool available; exiting cleanly (75).", flush=True)
                return EXIT_BF16_UNAVAILABLE

            session_name = sess.session
            cache_cfg = setup_remote_cache(
                colab_exe,
                session_name,
                use_drive=bool(args.use_drive_cache),
                require_drive=bool(args.require_drive),
            )
            run_remote_prep(colab_exe, session_name, REMOTE_PREP_SCRIPT, max_attempts=3, timeout_s=600)

            bundle_files = _build_stage14_bundle_files(repo)
            with tempfile.TemporaryDirectory() as td:
                empty_init = Path(td) / "__init__.py"
                empty_init.write_text("", encoding="utf-8")
                bundle_files.insert(0, (empty_init, "research/__init__.py"))
                upload_tar_bundle_with_retries(
                    colab_exe,
                    session_name,
                    bundle_files,
                    REMOTE_WORK_ROOT,
                    max_attempts=3,
                    timeout_s=240,
                )

            with tempfile.TemporaryDirectory() as td_up:
                uploads: list[tuple[Path, str]] = [
                    (local_s14b_ckpt, f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt"),
                ]
                if local_camras.is_file() and camras_sha:
                    shard_p = Path(td_up) / "camras_iq_7883687.raw"
                    with local_camras.open("rb") as cf:
                        shard_p.write_bytes(cf.read(camras_shard_bytes))
                    uploads.append((shard_p, f"{REMOTE_REAL_IQ_DIR}/camras_iq_7883687.raw"))
                upload_files_with_retries(
                    colab_exe,
                    session_name,
                    uploads,
                    max_attempts=3,
                    timeout_s=240,
                )

            driver_src = (
                REMOTE_EXEC_TEMPLATE.replace("__HF_HOME__", cache_cfg.hf_home)
                .replace("__PUBLIC_CACHE_DIR__", cache_cfg.public_cache_dir)
                .replace("__CHECKPOINTS_DIR__", cache_cfg.checkpoints_dir)
                .replace("__STAGE14B_SHA256__", EXPECTED_STAGE14B_FULL_SHA256)
                .replace("__CAMRAS_SHA256__", camras_sha)
                .replace("__MAX_WALL_S__", str(float(args.max_wall_s)))
            )
            compile(driver_src, "<remote_driver_stage15_pilot>", "exec")
            with tempfile.TemporaryDirectory() as td:
                drv = Path(td) / "_driver_stage15_pilot.py"
                drv.write_text(driver_src, encoding="utf-8")
                run_cmd(
                    [colab_exe, "exec", "-s", session_name, "--timeout", "1800", "-f", str(drv)],
                    check=False,
                    stream=True,
                    timeout=10800,
                )

            dl_ok, remote_rc = download_tar_and_extract(
                colab_exe,
                session_name,
                REMOTE_TAR_PATH,
                out_dir,
                max_attempts=3,
                timeout_s=300,
            )
            sanitize_log_file(out_dir / "run.log")

            ext_ckpt_dir = ext_cache / "checkpoints" / "stage15_pilot"
            ext_ckpt_dir.mkdir(parents=True, exist_ok=True)
            ckpt_dl_ok, _ = download_tar_and_extract(
                colab_exe,
                session_name,
                REMOTE_CKPT_TAR_PATH,
                ext_ckpt_dir,
                max_attempts=3,
                timeout_s=600,
            )
            (ext_ckpt_dir / "remote_exit_code.txt").unlink(missing_ok=True)

            report_path = out_dir / "stage15_pilot_report.json"
            report_ok = report_path.is_file()
            md_ok = (out_dir / "STAGE15_PILOT_REPORT.md").is_file()

            ckpt_sha_verified = False
            diag_sha_verified = False
            if report_ok:
                rep_data = json.loads(report_path.read_text(encoding="utf-8"))
                p_ckpt = rep_data.get("pilot_checkpoint", {})
                c_fname = str(p_ckpt.get("filename", ""))
                c_sha = str(p_ckpt.get("sha256", ""))
                if c_fname and (ext_ckpt_dir / c_fname).is_file() and c_sha:
                    ckpt_sha_verified = _sha256_file(ext_ckpt_dir / c_fname) == c_sha
                e_diag = rep_data.get("external_diagnostics", {})
                d_fname = str(e_diag.get("filename", ""))
                d_sha = str(e_diag.get("sha256", ""))
                if d_fname and (ext_ckpt_dir / d_fname).is_file() and d_sha:
                    diag_sha_verified = _sha256_file(ext_ckpt_dir / d_fname) == d_sha

            if dl_ok and remote_rc == 0 and report_ok and md_ok and ckpt_dl_ok and ckpt_sha_verified:
                rc = 0
            else:
                rc = remote_rc if (remote_rc is not None and remote_rc != 0) else 1

            meta = {
                "schema": "stage15_pilot_colab_launcher_meta_v1",
                "started_utc": started_utc,
                "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "gpu_tier": sess.gpu_tier,
                "drive_mounted": cache_cfg.drive_mounted,
                "checkpoints_dir": f"{cache_cfg.checkpoints_dir}/stage15_pilot",
                "external_checkpoint_downloaded": bool(ckpt_dl_ok),
                "external_checkpoint_sha256_verified": bool(ckpt_sha_verified),
                "external_diagnostics_sha256_verified": bool(diag_sha_verified),
                "external_checkpoint_cache_label": "em_floatformer_stage14/checkpoints/stage15_pilot",
                "out_dir_rel": repo_rel_posix(out_dir, repo),
                "download_ok": dl_ok,
                "remote_rc": remote_rc,
                "report_present": report_ok,
                "markdown_present": md_ok,
                "launcher_rc": rc,
                "probe_log": sanitize_probe_log(sess.probe_log),
            }
            (out_dir / "launcher_meta.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    except RuntimeError as exc:
        print(f"[CLI] {exc}", flush=True)
        return 2

    return rc


def _run_single_gpu_m3b_1d(
    *,
    gpu_tier: str,
    repo: Path,
    out_dir: Path,
    ext_cache: Path,
    local_s14b_ckpt: Path,
    args: argparse.Namespace,
) -> int:
    gpu_slug = gpu_tier.lower()
    pools = L4_ONLY_POOLS if gpu_tier == "L4" else A100_ONLY_POOLS
    max_rounds = int(args.bf16_rounds) if gpu_tier == "L4" else int(args.a100_rounds)
    session_name = f"stage15_m3b1d_{gpu_slug}"
    colab_exe = resolve_colab_exe()
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()

    ext_v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    ext_v2_dir.mkdir(parents=True, exist_ok=True)
    ext_pub_dir = ext_cache / "public_datasets"
    ext_pub_dir.mkdir(parents=True, exist_ok=True)

    local_init = ext_v2_dir / "stage15_pilot_v2_shared_init.pt"
    local_pilot_m = ext_v2_dir / "m3b_pretokenized_stream_manifest.pt"
    local_bridge_m = ext_v2_dir / "m3b_bridge_pretokenized_stream.pt"
    artifacts_exist_locally = bool(
        local_init.is_file()
        and local_pilot_m.is_file()
        and local_bridge_m.is_file()
        and any(ext_pub_dir.iterdir())
        and not bool(args.force_rebuild_artifacts)
    )
    build_artifacts = not artifacts_exist_locally
    exp_init_sha = _sha256_file(local_init) if local_init.is_file() else ""
    exp_pilot_sha = _sha256_file(local_pilot_m) if local_pilot_m.is_file() else ""
    exp_bridge_sha = _sha256_file(local_bridge_m) if local_bridge_m.is_file() else ""

    try:
        ctx = ColabBF16Session(
            colab_exe,
            session_name,
            reuse_session=args.reuse_session if args.gpu_target != "both" else "",
            pools=pools,
            max_rounds=max(1, max_rounds),
            sleep_between_rounds_s=float(args.sleep_between_rounds_s),
        )
    except Exception as exc:
        print(f"[CLI-{gpu_tier}] {exc}", flush=True)
        return 2

    rc = 1
    try:
        with ctx as sess:
            if sess.gpu_tier is None:
                print(f"[CLI-{gpu_tier}] No qualifying {gpu_tier} BF16 pool available; exiting (75).", flush=True)
                return EXIT_BF16_UNAVAILABLE

            live_sess = sess.session
            cache_cfg = setup_remote_cache(
                colab_exe,
                live_sess,
                use_drive=bool(args.use_drive_cache),
                require_drive=bool(args.require_drive),
            )
            run_remote_prep(colab_exe, live_sess, REMOTE_PREP_SCRIPT, max_attempts=2, timeout_s=90)

            bundle_files = _build_stage14_bundle_files(repo)
            with tempfile.TemporaryDirectory() as td:
                empty_init = Path(td) / "__init__.py"
                empty_init.write_text("", encoding="utf-8")
                bundle_files.insert(0, (empty_init, "research/__init__.py"))
                upload_tar_bundle_with_retries(
                    colab_exe,
                    live_sess,
                    bundle_files,
                    REMOTE_WORK_ROOT,
                    max_attempts=3,
                    timeout_s=240,
                )

            uploads: list[tuple[Path, str]] = [
                (local_s14b_ckpt, f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt"),
            ]
            upload_files_with_retries(
                colab_exe,
                live_sess,
                uploads,
                max_attempts=3,
                timeout_s=600,
            )

            if not build_artifacts:
                # Upload manifests via tar (<4 MiB compressed) and chunk-upload shared init (<=8 MiB/part)
                manifest_files = [
                    (local_pilot_m, "m3b_pretokenized_stream_manifest.pt"),
                    (local_bridge_m, "m3b_bridge_pretokenized_stream.pt"),
                ]
                upload_tar_bundle_with_retries(
                    colab_exe,
                    live_sess,
                    manifest_files,
                    REMOTE_SHARED_ARTIFACTS_DIR,
                    max_attempts=3,
                    timeout_s=300,
                )
                chunk_size = 8_388_608
                with tempfile.TemporaryDirectory() as td_chunks:
                    gz_init = Path(td_chunks) / "shared_init.tar.gz"
                    import tarfile as _tf
                    with _tf.open(gz_init, "w:gz") as tf:
                        tf.add(local_init, arcname="stage15_pilot_v2_shared_init.pt")
                    raw_bytes = gz_init.read_bytes()
                    part_uploads: list[tuple[Path, str]] = []
                    n_parts = (len(raw_bytes) + chunk_size - 1) // chunk_size
                    for p_i in range(n_parts):
                        part_p = Path(td_chunks) / f"shared_init.tar.gz.part_{p_i:03d}"
                        part_p.write_bytes(raw_bytes[p_i * chunk_size : (p_i + 1) * chunk_size])
                        part_uploads.append((part_p, f"{REMOTE_SHARED_ARTIFACTS_DIR}/shared_init.tar.gz.part_{p_i:03d}"))
                    upload_files_with_retries(
                        colab_exe,
                        live_sess,
                        part_uploads,
                        max_attempts=3,
                        timeout_s=300,
                    )
                reasm_script = (
                    "import tarfile\n"
                    "from pathlib import Path\n"
                    f"d = Path({REMOTE_SHARED_ARTIFACTS_DIR!r})\n"
                    "parts = sorted(d.glob('shared_init.tar.gz.part_*'))\n"
                    "assert parts, 'Missing shared_init parts'\n"
                    "gz = d / 'shared_init.tar.gz'\n"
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
                )
                run_remote_prep(colab_exe, live_sess, reasm_script, max_attempts=3, timeout_s=180)

            driver_src = (
                REMOTE_M3B_1D_TEMPLATE.replace("__HF_HOME__", cache_cfg.hf_home)
                .replace("__PUBLIC_CACHE_DIR__", cache_cfg.public_cache_dir)
                .replace("__CHECKPOINTS_DIR__", cache_cfg.checkpoints_dir)
                .replace("__STAGE14B_SHA256__", EXPECTED_STAGE14B_FULL_SHA256)
                .replace("__GPU_TIER__", gpu_tier)
                .replace("__BUILD_ARTIFACTS__", "True" if build_artifacts else "False")
                .replace("__CANDIDATE_BSZ__", str(int(args.candidate_batch_size)))
                .replace("__EXPECTED_INIT_SHA256__", exp_init_sha)
                .replace("__EXPECTED_PILOT_SHA256__", exp_pilot_sha)
                .replace("__EXPECTED_BRIDGE_SHA256__", exp_bridge_sha)
            )
            compile(driver_src, f"<remote_driver_m3b1d_{gpu_slug}>", "exec")
            remote_drv_path = f"/content/_driver_m3b1d_{gpu_slug}.py"
            remote_stdout_path = f"/content/_driver_{gpu_slug}.stdout"
            remote_pid_path = f"/content/_driver_{gpu_slug}.pid"
            with tempfile.TemporaryDirectory() as td:
                drv = Path(td) / f"_driver_m3b1d_{gpu_slug}.py"
                drv.write_text(driver_src, encoding="utf-8")
                upload_files_with_retries(
                    colab_exe,
                    live_sess,
                    [(drv, remote_drv_path)],
                    max_attempts=3,
                    timeout_s=120,
                )

            launch_src = (
                "import os, subprocess, sys\n"
                "from pathlib import Path\n"
                f"log_p = Path({remote_stdout_path!r})\n"
                f"pid_p = Path({remote_pid_path!r})\n"
                "done_p = Path('/content/q7_out/_driver_done.json')\n"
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
                "print(f'LAUNCHED_PID={proc.pid}', flush=True)\n"
            )
            run_remote_prep(colab_exe, live_sess, launch_src, max_attempts=3, timeout_s=120)

            offset = 0
            poll_failures = 0
            dead_polls = 0
            poll_deadline = time.monotonic() + 7200.0
            with tempfile.TemporaryDirectory() as td_poll:
                poll_script_p = Path(td_poll) / f"_poll_{gpu_slug}.py"
                while time.monotonic() < poll_deadline:
                    poll_src = (
                        "import base64, json, os\n"
                        "from pathlib import Path\n"
                        f"off = {offset}\n"
                        f"log_p = Path({remote_stdout_path!r})\n"
                        f"pid_p = Path({remote_pid_path!r})\n"
                        "done_p = Path('/content/q7_out/_driver_done.json')\n"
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
                        "        stat_p = Path(f'/proc/{pid}/stat')\n"
                        "        if stat_p.is_file():\n"
                        "            st_txt = stat_p.read_text(encoding='utf-8', errors='ignore')\n"
                        "            rp = st_txt.rfind(')')\n"
                        "            state = st_txt[rp + 2 : rp + 3] if rp >= 0 else ''\n"
                        "            alive = state != 'Z'\n"
                        "        else:\n"
                        "            alive = True\n"
                        "    except Exception:\n"
                        "        alive = False\n"
                        "meta = {\n"
                        "    'offset': new_off,\n"
                        "    'done': done,\n"
                        "    'alive': alive,\n"
                        "    'chunk_b64': base64.b64encode(chunk).decode('ascii'),\n"
                        "}\n"
                        "print('__POLL_META__=' + json.dumps(meta), flush=True)\n"
                    )
                    poll_script_p.write_text(poll_src, encoding="utf-8")
                    try:
                        cp = run_cmd(
                            [colab_exe, "exec", "-s", live_sess, "--timeout", "60", "-f", str(poll_script_p)],
                            check=False,
                            stream=False,
                            timeout=90,
                        )
                    except subprocess.TimeoutExpired:
                        poll_failures += 1
                        print(f"[CLI-{gpu_tier}] poll timeout ({poll_failures}/12); retrying...", flush=True)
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
                        print(
                            f"[CLI-{gpu_tier}] transient poll error rc={cp.returncode} ({poll_failures}/12); retrying...",
                            flush=True,
                        )
                        if poll_failures >= 12:
                            break
                        time.sleep(15.0)
                        continue

                    poll_failures = 0
                    meta = json.loads(meta_line)
                    offset = int(meta["offset"])
                    b64 = str(meta.get("chunk_b64", ""))
                    if b64:
                        txt = base64.b64decode(b64).decode("utf-8", errors="replace")
                        if txt:
                            print(txt, end="", flush=True)
                    if meta.get("done"):
                        break
                    if not meta.get("alive"):
                        dead_polls += 1
                        if dead_polls >= 2:
                            print(f"[CLI-{gpu_tier}] Remote driver exited without _driver_done.json marker.", flush=True)
                            break
                        time.sleep(5.0)
                    else:
                        dead_polls = 0
                        time.sleep(20.0)

            dl_ok, remote_rc = download_tar_and_extract(
                colab_exe,
                live_sess,
                REMOTE_Q7_TAR_PATH,
                out_dir,
                max_attempts=3,
                timeout_s=300,
            )
            (out_dir / "remote_exit_code.txt").unlink(missing_ok=True)
            sanitize_log_file(out_dir / f"run_{gpu_slug}.log")
            q7_json = out_dir / f"q7_kernel_benchmark_{gpu_slug}.json"
            parity_json = out_dir / f"b_gt_1_parity_{gpu_slug}.json"
            if q7_json.is_file():
                sanitize_log_file(q7_json)
            if parity_json.is_file():
                sanitize_log_file(parity_json)

            shared_dl_ok = True
            pub_dl_ok = True
            if build_artifacts:
                shared_dl_ok, _ = download_tar_and_extract(
                    colab_exe,
                    live_sess,
                    REMOTE_SHARED_ARTIFACTS_TAR,
                    ext_v2_dir,
                    max_attempts=3,
                    timeout_s=600,
                )
                pub_dl_ok, _ = download_tar_and_extract(
                    colab_exe,
                    live_sess,
                    REMOTE_PUBLIC_IQ_TAR,
                    ext_pub_dir,
                    max_attempts=3,
                    timeout_s=900,
                )

            init_sha_ok = False
            pilot_sha_ok = False
            bridge_sha_ok = False
            if local_init.is_file():
                init_meta_p = ext_v2_dir / "init_lora_meta.json"
                if init_meta_p.is_file():
                    im = json.loads(init_meta_p.read_text(encoding="utf-8"))
                    init_sha_ok = _sha256_file(local_init) == str(im.get("file_sha256", ""))
                else:
                    init_sha_ok = True
            if local_pilot_m.is_file():
                pm_meta_p = ext_v2_dir / "pilot_stream_meta.json"
                if pm_meta_p.is_file():
                    pm = json.loads(pm_meta_p.read_text(encoding="utf-8"))
                    pilot_sha_ok = _sha256_file(local_pilot_m) == str(pm.get("file_sha256", ""))
                else:
                    pilot_sha_ok = True
            if local_bridge_m.is_file():
                bm_meta_p = ext_v2_dir / "bridge_stream_meta.json"
                if bm_meta_p.is_file():
                    bm = json.loads(bm_meta_p.read_text(encoding="utf-8"))
                    bridge_sha_ok = _sha256_file(local_bridge_m) == str(bm.get("file_sha256", ""))
                else:
                    bridge_sha_ok = True

            if (
                dl_ok
                and remote_rc == 0
                and q7_json.is_file()
                and parity_json.is_file()
                and shared_dl_ok
                and pub_dl_ok
                and init_sha_ok
                and pilot_sha_ok
                and bridge_sha_ok
            ):
                rc = 0
            else:
                rc = remote_rc if (remote_rc is not None and remote_rc != 0) else 1

            meta = {
                "schema": "stage15_m3b1d_colab_launcher_meta_v1",
                "started_utc": started_utc,
                "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "gpu_tier_requested": gpu_tier,
                "gpu_tier_provisioned": sess.gpu_tier,
                "drive_mounted": cache_cfg.drive_mounted,
                "checkpoints_dir": f"{cache_cfg.checkpoints_dir}/stage15_pilot_v2",
                "build_artifacts_on_session": build_artifacts,
                "shared_artifacts_downloaded": bool(shared_dl_ok),
                "public_iq_cache_downloaded": bool(pub_dl_ok),
                "init_sha256_verified": bool(init_sha_ok),
                "pilot_manifest_sha256_verified": bool(pilot_sha_ok),
                "bridge_manifest_sha256_verified": bool(bridge_sha_ok),
                "out_dir_rel": repo_rel_posix(out_dir, repo),
                "download_ok": dl_ok,
                "remote_rc": remote_rc,
                "launcher_rc": rc,
                "probe_log": sanitize_probe_log(sess.probe_log),
            }
            write_sanitized_json(out_dir / f"launcher_meta_{gpu_slug}.json", meta)
    except RuntimeError as exc:
        print(f"[CLI-{gpu_tier}] {exc}", flush=True)
        return 2

    return rc


def consolidate_m3b_1d_outputs(
    *,
    repo: Path,
    out_dir: Path,
    ext_cache: Path,
    config_path: Path,
) -> dict[str, Any]:
    """Build combined manifests report, B>1 parity report, admission summary MD, and update config."""
    ext_v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    l4_p = out_dir / "q7_kernel_benchmark_l4.json"
    a100_p = out_dir / "q7_kernel_benchmark_a100.json"
    l4_rep = json.loads(l4_p.read_text(encoding="utf-8")) if l4_p.is_file() else None
    a100_rep = json.loads(a100_p.read_text(encoding="utf-8")) if a100_p.is_file() else None

    # Combine B>1 parity reports (preserving any already-consolidated GPU entries across sequential runs)
    b_rep_p = out_dir / "b_gt_1_parity_report.json"
    existing_by_gpu: dict[str, Any] = {}
    if b_rep_p.is_file():
        try:
            existing_by_gpu = dict(json.loads(b_rep_p.read_text(encoding="utf-8")).get("by_gpu", {}))
        except Exception:
            existing_by_gpu = {}
    par_l4_p = out_dir / "b_gt_1_parity_l4.json"
    par_a100_p = out_dir / "b_gt_1_parity_a100.json"
    par_l4 = json.loads(par_l4_p.read_text(encoding="utf-8")) if par_l4_p.is_file() else existing_by_gpu.get("L4")
    par_a100 = json.loads(par_a100_p.read_text(encoding="utf-8")) if par_a100_p.is_file() else existing_by_gpu.get("A100")
    primary_par = par_a100 or par_l4
    b_parity_report: dict[str, Any] | None = None
    if primary_par is not None:
        b_parity_report = {
            "schema": "stage15_b_gt_1_parity_report_v1",
            "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "authoritative_ebq_batch_size": 1,
            "authoritative_qualification_batch_size": 1,
            "candidate_batch_size": int(primary_par.get("candidate_batch_size", 8)),
            "by_gpu": {
                k: v
                for k, v in (("L4", par_l4), ("A100", par_a100))
                if v is not None
            },
            "workloads": primary_par.get("workloads", {}),
        }
        write_sanitized_json(out_dir / "b_gt_1_parity_report.json", b_parity_report)

    # Build manifests report from external cache metadata & verified SHA-256s
    local_init = ext_v2_dir / "stage15_pilot_v2_shared_init.pt"
    local_pilot = ext_v2_dir / "m3b_pretokenized_stream_manifest.pt"
    local_bridge = ext_v2_dir / "m3b_bridge_pretokenized_stream.pt"
    init_meta = json.loads((ext_v2_dir / "init_lora_meta.json").read_text(encoding="utf-8")) if (ext_v2_dir / "init_lora_meta.json").is_file() else {}
    pilot_meta = json.loads((ext_v2_dir / "pilot_stream_meta.json").read_text(encoding="utf-8")) if (ext_v2_dir / "pilot_stream_meta.json").is_file() else {}
    bridge_meta = json.loads((ext_v2_dir / "bridge_stream_meta.json").read_text(encoding="utf-8")) if (ext_v2_dir / "bridge_stream_meta.json").is_file() else {}
    prefetch_meta = json.loads((ext_v2_dir / "prefetch_iq_meta.json").read_text(encoding="utf-8")) if (ext_v2_dir / "prefetch_iq_meta.json").is_file() else {}

    src_rep = l4_rep or a100_rep or {}
    src_ref = src_rep.get("pytorch_ref", {})

    manifests_report: dict[str, Any] = {
        "schema": "stage15_m3b_pretrain_manifests_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "external_cache_label": "em_floatformer_stage14/checkpoints/stage15_pilot_v2",
        "shared_lora_init": {
            "filename": "stage15_pilot_v2_shared_init.pt",
            "seed": 15002,
            "num_wrapped_modules": int(src_ref.get("lora_module_audit", {}).get("num_wrapped_modules", 200)),
            "total_lora_params": int(src_ref.get("lora_module_audit", {}).get("total_lora_params", 60948480)),
            "file_sha256": _sha256_file(local_init) if local_init.is_file() else init_meta.get("file_sha256"),
            "lora_state_sha256": src_ref.get("shared_lora_state_sha256"),
        },
        "pilot_stream_manifest": {
            "filename": "m3b_pretokenized_stream_manifest.pt",
            "file_sha256": _sha256_file(local_pilot) if local_pilot.is_file() else pilot_meta.get("file_sha256"),
            "manifest_sha256": pilot_meta.get("manifest_sha256"),
            "num_windows": pilot_meta.get("num_windows"),
            "accounting": pilot_meta.get("accounting", {}),
        },
        "bridge_stream_manifest": {
            "filename": "m3b_bridge_pretokenized_stream.pt",
            "file_sha256": _sha256_file(local_bridge) if local_bridge.is_file() else bridge_meta.get("file_sha256"),
            "manifest_sha256": bridge_meta.get("manifest_sha256"),
            "num_windows": bridge_meta.get("num_windows"),
            "accounting": bridge_meta.get("accounting", {}),
            "deterministic_seeds": bridge_meta.get(
                "deterministic_seeds",
                {
                    "train_seed": 15002,
                    "bridge_group_tag": "m3b_bridge",
                    "flatten_seed": 15903,
                    "anchor_seed": 15002,
                    "anchor_attach_seed": 15904,
                },
            ),
        },
        "real_pool_audit": src_ref.get("real_pool_audit", {}),
        "prefetch_iq_audit": prefetch_meta,
    }
    write_sanitized_json(out_dir / "m3b_pretrain_manifests.json", manifests_report)

    summary_md = render_q7_admission_summary_md(l4_rep, a100_rep, b_parity_report, manifests_report)
    (out_dir / "q7_kernel_admission_summary.md").write_text(summary_md + "\n", encoding="utf-8")

    # Clean intermediate per-GPU JSONs once consolidated so results_stage15 stays tidy
    for tmp_p in (par_l4_p, par_a100_p):
        if tmp_p.is_file() and b_parity_report is not None:
            tmp_p.unlink()
    for g_slug, g_rep in (("l4", l4_rep), ("a100", a100_rep)):
        if g_rep is not None:
            for tmp_p in (
                out_dir / f"ref_report_{g_slug}.json",
                out_dir / f"fast_report_{g_slug}.json",
                out_dir / f"wheel_install_{g_slug}.json",
            ):
                if tmp_p.is_file():
                    tmp_p.unlink()

    # Update configs/stage15_pilot_v2.json with strictly additive portable top-level keys
    cfg = json.loads(config_path.read_text(encoding="utf-8"))
    selected_by_gpu: dict[str, str] = {}
    fast_status_by_gpu: dict[str, str] = {}
    for g_key, g_rep in (("L4", l4_rep), ("A100", a100_rep)):
        if g_rep is not None:
            selected_by_gpu[g_key] = str(g_rep["selected_backend"])
            fast_status_by_gpu[g_key] = str(g_rep.get("fast_stack_status", "none"))

    wh_src = (a100_rep or l4_rep or {}).get("wheel_info", {})
    stack_src = (a100_rep or l4_rep or {}).get("pytorch_ref", {}).get("stack_versions", {})

    cfg["q7_kernel_admission"] = {
        "selected_backend_by_gpu": selected_by_gpu,
        "fast_stack_status_by_gpu": fast_status_by_gpu,
        "stack_pins": stack_src,
        "fast_kernels": {
            "flash_linear_attention": {
                "installed": bool(wh_src.get("flash_linear_attention", {}).get("installed", False)),
                "version": wh_src.get("flash_linear_attention", {}).get("version"),
                "fla_core_version": wh_src.get("flash_linear_attention", {}).get("fla_core_version"),
                "wheel_sha256s": wh_src.get("flash_linear_attention", {}).get("wheel_sha256s", {}),
                "dist_record_sha256": wh_src.get("flash_linear_attention", {}).get("dist_record_sha256"),
            },
            "causal_conv1d": {
                "installed": bool(wh_src.get("causal_conv1d", {}).get("installed", False)),
                "version": wh_src.get("causal_conv1d", {}).get("version"),
                "wheel_sha256s": wh_src.get("causal_conv1d", {}).get("wheel_sha256s", {}),
                "dist_record_sha256": wh_src.get("causal_conv1d", {}).get("dist_record_sha256"),
            },
        },
        "reports": {
            "L4": "research/stage14_open_signal/results_stage15/q7_kernel_benchmark_l4.json",
            "A100": "research/stage14_open_signal/results_stage15/q7_kernel_benchmark_a100.json",
            "summary_md": "research/stage14_open_signal/results_stage15/q7_kernel_admission_summary.md",
        },
    }
    if b_parity_report is not None:
        cfg["b_gt_1_parity"] = {
            "authoritative_ebq_batch_size": 1,
            "authoritative_qualification_batch_size": 1,
            "candidate_batch_size": int(b_parity_report["candidate_batch_size"]),
            "workloads": {
                w_k: {
                    "selected_batch_size": int(w_v["selected_batch_size"]),
                    "selected_equal_length_buckets": bool(w_v["selected_equal_length_buckets"]),
                    "selected_strategy": str(w_v["selected_strategy"]),
                }
                for w_k, w_v in b_parity_report.get("workloads", {}).items()
            },
            "report_path": "research/stage14_open_signal/results_stage15/b_gt_1_parity_report.json",
        }
    cfg["pretrain_artifacts"] = {
        "external_cache_label": "em_floatformer_stage14/checkpoints/stage15_pilot_v2",
        "shared_lora_init": manifests_report["shared_lora_init"],
        "pilot_stream_manifest": manifests_report["pilot_stream_manifest"],
        "bridge_stream_manifest": manifests_report["bridge_stream_manifest"],
        "manifests_report": "research/stage14_open_signal/results_stage15/m3b_pretrain_manifests.json",
    }
    write_sanitized_json(config_path, cfg)
    return {"manifests": manifests_report, "b_parity": b_parity_report, "selected_by_gpu": selected_by_gpu}


def _run_m3b_1d_q7(args: argparse.Namespace) -> int:
    repo = Path(args.repo_root).resolve()
    out_rel = args.out_dir if args.out_dir != "research/stage14_open_signal/results_stage15_pilot" else "research/stage14_open_signal/results_stage15"
    out_dir = Path(out_rel)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    cfg_path = Path(args.config)
    if not cfg_path.is_absolute():
        cfg_path = repo / cfg_path

    ext_cache = default_external_cache_dir(repo)
    local_s14b_ckpt = ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    if not local_s14b_ckpt.is_file():
        print(f"[CLI] Missing external Stage 14B checkpoint: {local_s14b_ckpt.name}", flush=True)
        return 2
    local_ckpt_sha = _sha256_file(local_s14b_ckpt)
    if local_ckpt_sha != EXPECTED_STAGE14B_FULL_SHA256:
        print(f"[CLI] Stage 14B checkpoint SHA-256 mismatch: {local_ckpt_sha}", flush=True)
        return 2

    targets = ["L4", "A100"] if args.gpu_target in ("both", "bf16") else [args.gpu_target.upper()]
    overall_rc = 0
    for gpu_tier in targets:
        rc = _run_single_gpu_m3b_1d(
            gpu_tier=gpu_tier,
            repo=repo,
            out_dir=out_dir,
            ext_cache=ext_cache,
            local_s14b_ckpt=local_s14b_ckpt,
            args=args,
        )
        if rc != 0:
            overall_rc = rc
            print(f"[CLI] Sequential M3B.1d halted after {gpu_tier} returned rc={rc}.", flush=True)
            break

    if (out_dir / "q7_kernel_benchmark_l4.json").is_file() or (out_dir / "q7_kernel_benchmark_a100.json").is_file():
        consolidate_m3b_1d_outputs(
            repo=repo,
            out_dir=out_dir,
            ext_cache=ext_cache,
            config_path=cfg_path,
        )
    return overall_rc


REMOTE_PILOT_V2_WORKER_TEMPLATE = r'''
import gc, json, os, sys
from pathlib import Path
import torch

os.environ["HF_HOME"] = "__HF_HOME__"
os.environ["STAGE14_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage15_work"

from research.stage14_open_signal.gated_lora import (
    ConversationSignalSession,
    QWEN35_NUM_TEXT_LAYERS,
    build_causal_gate_mask,
    inject_gated_lora_qwen35,
    modality_gate_context,
)
from research.stage14_open_signal.iq_frontend import TOTAL_PAGE_TOKENS
from research.stage14_open_signal.q7_kernel_benchmark import (
    DispatchTraceRecorder,
    evaluate_dispatch_trace,
    write_sanitized_json,
)
from research.stage14_open_signal.run_stage14a_qwen_verify import _chunked_vocab_ce_loss
from research.stage14_open_signal.stage15_train import load_stage15_config, main as stage15_main

sub_action = "__SUB_ACTION__"
action_tag = "__ACTION_TAG__"
cfg_path = "__CFG_PATH__"
wheel_json_p = Path("__WHEEL_JSON_PATH__")
out_dir = Path("/content/pilot_v2_out")
out_dir.mkdir(parents=True, exist_ok=True)
wheel_info = json.loads(wheel_json_p.read_text(encoding="utf-8"))

cfg = load_stage15_config(cfg_path)
lora_cfg = cfg["lora"]
device = torch.device("cuda")
dtype = torch.bfloat16
torch.backends.cuda.matmul.allow_tf32 = False
torch.backends.cudnn.allow_tf32 = False

from transformers import Qwen3_5ForConditionalGeneration
import transformers.models.qwen3_5.modeling_qwen3_5 as modeling_qwen3_5

try:
    probe_model = Qwen3_5ForConditionalGeneration.from_pretrained(
        str(cfg["model_id"]),
        revision=str(cfg["model_revision"]),
        dtype=dtype,
        low_cpu_mem_usage=True,
        trust_remote_code=False,
    )
except TypeError:
    probe_model = Qwen3_5ForConditionalGeneration.from_pretrained(
        str(cfg["model_id"]),
        revision=str(cfg["model_revision"]),
        torch_dtype=dtype,
        low_cpu_mem_usage=True,
        trust_remote_code=False,
    )
probe_model = probe_model.to(device=device, dtype=dtype)
inject_gated_lora_qwen35(
    probe_model,
    rank=int(lora_cfg["rank"]),
    alpha=float(lora_cfg["alpha"]),
    dropout=float(lora_cfg["dropout"]),
    freeze_base=True,
)
if hasattr(probe_model, "model") and hasattr(probe_model.model, "visual"):
    probe_model.model.visual = None
if hasattr(probe_model, "visual"):
    probe_model.visual = None

emb_layer = probe_model.get_input_embeddings()
h_dim = int(emb_layer.embedding_dim)
recorder = DispatchTraceRecorder(probe_model, modeling_module=modeling_qwen3_5)

probe_model.eval()
with torch.inference_mode():
    p_ids = torch.randint(100, 10000, (1, 16), device=device)
    p_emb = emb_layer(p_ids).to(dtype=dtype)
    sig_emb = (torch.randn((1, TOTAL_PAGE_TOKENS, h_dim), device=device, dtype=torch.float32) * 0.05).to(dtype=dtype)
    root_emb = torch.cat([p_emb, sig_emb], dim=1)
    root_smask = torch.zeros((1, int(root_emb.shape[1])), dtype=torch.bool, device=device)
    root_smask[:, 16:] = True
    q_ids = torch.randint(100, 10000, (1, 4), device=device)
    q_emb = emb_layer(q_ids).to(dtype=dtype)

    ebq_sess = ConversationSignalSession(
        model_revision=str(cfg["model_revision"])[:10],
        adapter_revision=f"pilot_v2_{action_tag}",
        gate_mode="prefix_latched",
        text_config=probe_model.config.text_config,
    )
    with recorder.phase("prefill"):
        _ = ebq_sess.prefill_root(
            probe_model.model.language_model,
            root_emb,
            signal_token_mask=root_smask,
            text_config=probe_model.config.text_config,
        )
    with recorder.phase("decode_1tok"):
        _ = ebq_sess.advance_continuation(probe_model.model.language_model, q_emb[:, 0:1, :])
        _ = ebq_sess.advance_continuation(probe_model.model.language_model, q_emb[:, 1:2, :])

probe_model.train()
if hasattr(probe_model, "gradient_checkpointing_enable"):
    probe_model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    if hasattr(probe_model, "disable_input_require_grads"):
        probe_model.disable_input_require_grads()
tr_seq = 160
tr_ids = torch.randint(100, 10000, (1, tr_seq - TOTAL_PAGE_TOKENS), device=device)
tr_lbl = torch.full((1, tr_seq), -100, dtype=torch.long, device=device)
tr_lbl[:, -16:] = torch.randint(100, 10000, (1, 16), device=device)
tr_smask = torch.zeros((1, tr_seq), dtype=torch.bool, device=device)
tr_smask[:, 16 : 16 + TOTAL_PAGE_TOKENS] = True
st_tr, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=tr_seq, signal_token_mask=tr_smask, device=device)
probe_model.zero_grad(set_to_none=True)
with torch.no_grad():
    tr_txt_e = emb_layer(tr_ids).to(dtype=dtype)
tr_inp_e = torch.cat([tr_txt_e[:, :16, :], sig_emb, tr_txt_e[:, 16:, :]], dim=1)
with recorder.phase("train_fwd_bwd"):
    with modality_gate_context(st_tr):
        h_tr = probe_model.model.language_model(inputs_embeds=tr_inp_e, use_cache=False).last_hidden_state
        l_tr = _chunked_vocab_ce_loss(h_tr, probe_model.lm_head, tr_lbl, chunk_size=64)
        l_tr.backward()
probe_model.zero_grad(set_to_none=True)

trace_summary = recorder.summary()
dispatch_eval = evaluate_dispatch_trace(
    trace_summary,
    expected_backend="fast_stack",
    expected_num_linear_attn=24,
    installed_packages=wheel_info,
)
assert dispatch_eval["passed"] is True, f"fast_stack dispatch assertion failed: {dispatch_eval}"
assert dispatch_eval["fast_stack_status"] == "partial_fla_only", (
    f"Expected partial_fla_only fast_stack, got {dispatch_eval['fast_stack_status']!r}"
)
write_sanitized_json(
    out_dir / f"dispatch_assertion_{action_tag}.json",
    {
        "schema": "stage15_pilot_v2_dispatch_assertion_v1",
        "sub_action": sub_action,
        "action_tag": action_tag,
        "dispatch_eval": dispatch_eval,
        "trace_summary": trace_summary,
    },
)
print(f"[WORKER-{action_tag}] Verified fast_stack dispatch (partial_fla_only, 24 linear_attn modules).", flush=True)

del (
    ebq_sess,
    probe_model,
    recorder,
    emb_layer,
    h_tr,
    l_tr,
    st_tr,
    tr_inp_e,
    tr_txt_e,
    tr_ids,
    tr_lbl,
    tr_smask,
    root_emb,
    root_smask,
    sig_emb,
    p_emb,
    p_ids,
    q_emb,
    q_ids,
)
gc.collect()
torch.cuda.empty_cache()

stage15_argv = json.loads(r"""__STAGE15_ARGV_JSON__""")
print(f"[WORKER-{action_tag}] Invoking stage15_train.main({stage15_argv})", flush=True)
raise SystemExit(int(stage15_main(stage15_argv)))
'''


REMOTE_PILOT_V2_DRIVER_TEMPLATE = r'''
import hashlib, importlib.metadata, json, os, re, shutil, subprocess, sys, tarfile
from pathlib import Path

os.environ["HF_HOME"] = "__HF_HOME__"
os.environ["STAGE14_PUBLIC_CACHE_DIR"] = "__PUBLIC_CACHE_DIR__"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["PYTHONPATH"] = "/content/stage15_work"

def _sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            h.update(b)
    return h.hexdigest()

def _ckpt_sort_key_remote(cp: Path) -> tuple[int, str]:
    m = re.search(r"_(?:resume_)?tok(\d+)\.pt$", cp.name)
    return (int(m.group(1)) if m else -1, cp.name)

def _package_pilot_v2_outputs(
    out_dir: Path,
    ckpt_dir: Path,
    sync_dir: Path,
    tar_path: Path,
    *,
    overall_rc: int,
    action_tag: str,
    part_sz: int = 33_554_432,
) -> None:
    (out_dir / "remote_exit_code.txt").write_text(str(overall_rc) + "\n", encoding="utf-8")

    # 1. Package / split saved checkpoints (stage15_m3b_*.pt) BEFORE archiving out_dir so _ckpt_sync_manifest.json is inside tar_path
    if sync_dir.exists():
        shutil.rmtree(sync_dir)
    sync_dir.mkdir(parents=True, exist_ok=True)
    ckpt_entries = []
    for cp in sorted(ckpt_dir.glob("stage15_m3b_*.pt"), key=_ckpt_sort_key_remote):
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
    sync_manifest = {"checkpoints": ckpt_entries}
    (out_dir / "_ckpt_sync_manifest.json").write_text(json.dumps(sync_manifest, indent=2), encoding="utf-8")

    # 2. Create tarball AFTER _ckpt_sync_manifest.json is written (excluding _driver_done markers)
    tar_tmp = tar_path.with_name(f"{tar_path.name}.tmp")
    for stale in (tar_path, tar_tmp):
        if stale.exists():
            stale.unlink()
    with tarfile.open(tar_tmp, "w:gz") as tf:
        for p in sorted(out_dir.rglob("*")):
            if p.name in {"_driver_done.json", "_driver_done.json.tmp"}:
                continue
            if p.is_file() and (
                p.suffix in {".json", ".md", ".png", ".log"} or p.name == "remote_exit_code.txt"
            ):
                tf.add(p, arcname=p.relative_to(out_dir).as_posix())
    tar_tmp.replace(tar_path)
    print(f"[REMOTE-V2-{action_tag}] Packaged {tar_path} ({tar_path.stat().st_size} bytes)", flush=True)

    # 3. Write _driver_done.json LAST so polling never observes done=True before tar & parts are complete
    done_tmp = out_dir / "_driver_done.json.tmp"
    done_tmp.write_text(json.dumps({"rc": overall_rc}), encoding="utf-8")
    done_tmp.replace(out_dir / "_driver_done.json")

sub_action = "__SUB_ACTION__"
action_tag = "__ACTION_TAG__"
cfg_path = "__CFG_PATH__"
s14b_ckpt = Path("/content/stage15_inputs/stage14b_full_final.pt")
assert s14b_ckpt.is_file(), f"Missing uploaded checkpoint: {s14b_ckpt}"
actual_s14b_sha = _sha256(s14b_ckpt)
assert actual_s14b_sha == "__STAGE14B_SHA256__", f"Remote Stage 14B SHA mismatch: {actual_s14b_sha}"
print(f"[REMOTE-V2-{action_tag}] Verified stage14b_full_final.pt SHA-256: {actual_s14b_sha}", flush=True)

pub_dir = Path("__PUBLIC_CACHE_DIR__")
pub_dir.mkdir(parents=True, exist_ok=True)
out_dir = Path("/content/pilot_v2_out")
out_dir.mkdir(parents=True, exist_ok=True)
ckpt_dir = Path("/content/pilot_v2_ckpts")
ckpt_dir.mkdir(parents=True, exist_ok=True)
art_dir = Path("/content/m3b_shared_artifacts")
art_dir.mkdir(parents=True, exist_ok=True)

shared_init_path = art_dir / "stage15_pilot_v2_shared_init.pt"
pilot_manifest_path = art_dir / "m3b_pretokenized_stream_manifest.pt"
bridge_manifest_path = art_dir / "m3b_bridge_pretokenized_stream.pt"

exp_init_sha = "__EXPECTED_INIT_SHA256__"
exp_pilot_sha = "__EXPECTED_PILOT_SHA256__"
exp_bridge_sha = "__EXPECTED_BRIDGE_SHA256__"
if exp_init_sha:
    assert shared_init_path.is_file(), f"Missing uploaded {shared_init_path}"
    act_i = _sha256(shared_init_path)
    assert act_i == exp_init_sha, f"shared_init SHA mismatch: {act_i} != {exp_init_sha}"
if exp_pilot_sha:
    assert pilot_manifest_path.is_file(), f"Missing uploaded {pilot_manifest_path}"
    act_p = _sha256(pilot_manifest_path)
    assert act_p == exp_pilot_sha, f"pilot_manifest SHA mismatch: {act_p} != {exp_pilot_sha}"
if exp_bridge_sha:
    assert bridge_manifest_path.is_file(), f"Missing uploaded {bridge_manifest_path}"
    act_b = _sha256(bridge_manifest_path)
    assert act_b == exp_bridge_sha, f"bridge_manifest SHA mismatch: {act_b} != {exp_bridge_sha}"

log_path = out_dir / f"run_{action_tag}.log"

def _run_step(label: str, cmd: list[str], *, check: bool = True) -> int:
    print(f"[REMOTE-V2-{action_tag}] === {label} ===", flush=True)
    print(f"[REMOTE-V2-{action_tag}] $ {' '.join(cmd)}", flush=True)
    with log_path.open("a", encoding="utf-8") as lf:
        lf.write(f"\n=== {label} ===\n$ {' '.join(cmd)}\n")
        lf.flush()
        proc = subprocess.Popen(
            cmd,
            cwd="/content/stage15_work",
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
        rc = proc.wait()
    print(f"[REMOTE-V2-{action_tag}] [{label}] rc={rc}", flush=True)
    if check and rc != 0:
        raise RuntimeError(f"Step {label!r} failed with rc={rc}")
    return rc

overall_rc = 0
try:
    # Step 1: Install pinned fla-core==0.6.1 + flash-linear-attention==0.6.1 BEFORE worker imports modeling_qwen3_5
    wheel_json = out_dir / f"wheel_install_pilot_v2_{action_tag}.json"
    boot_code = "\n".join(
        [
            "import importlib.metadata, json",
            "from pathlib import Path",
            "from research.stage14_open_signal.q7_kernel_benchmark import probe_and_install_fast_wheels, write_sanitized_json",
            "res = probe_and_install_fast_wheels(fla_candidates=(('fla-core==0.6.1', 'flash-linear-attention==0.6.1'),), probe_causal_conv1d=False)",
            "assert res.get('core_stack_pinned') is True, res",
            "fla = res.get('flash_linear_attention', {})",
            "assert fla.get('installed') is True and fla.get('version') == '0.6.1' and fla.get('fla_core_version') == '0.6.1', res",
            "assert res.get('causal_conv1d', {}).get('installed') is False, res",
            "try:",
            "    importlib.metadata.distribution('causal-conv1d')",
            "    raise AssertionError('causal-conv1d must not be installed')",
            "except importlib.metadata.PackageNotFoundError:",
            "    pass",
            f"write_sanitized_json(Path({str(wheel_json)!r}), res)",
        ]
    )
    _run_step("bootstrap_fast_stack", [sys.executable, "-u", "-c", boot_code])

    # Step 2: Prefetch 34/34 clean IQ assets if needed for training stream actions
    if __NEEDS_PUBLIC_IQ__:
        prefetch_json = out_dir / f"prefetch_iq_pilot_v2_{action_tag}.json"
        _run_step(
            "prefetch_iq",
            [
                sys.executable, "-u", "-m", "research.stage14_open_signal.q7_kernel_benchmark",
                "--mode", "prefetch_iq",
                "--config", cfg_path,
                "--public-cache-dir", str(pub_dir),
                "--output-json", str(prefetch_json),
            ],
        )

    # Step 3: Spawn fresh GPU worker subprocess (imports modeling_qwen3_5 after wheel install & asserts partial_fla_only)
    worker_p = Path(f"/content/_worker_pilot_v2_{action_tag}.py")
    _run_step(f"pilot_v2_{action_tag}", [sys.executable, "-u", str(worker_p)])
except Exception as exc:
    overall_rc = 1
    print(f"[REMOTE-V2-{action_tag}] ERROR: {exc!r}", flush=True)
finally:
    _package_pilot_v2_outputs(
        out_dir,
        ckpt_dir,
        Path("/content/_ckpt_sync_parts"),
        Path("/content/pilot_v2_out.tar.gz"),
        overall_rc=overall_rc,
        action_tag=action_tag,
    )

if overall_rc != 0:
    raise RuntimeError(f"Pilot v2 remote driver failed with rc={overall_rc}")
'''


def _resolve_bf16_pools_for_target(gpu_target: str) -> tuple[tuple[str, tuple[str, ...], int], ...]:
    t = str(gpu_target).strip().lower()
    if t == "l4":
        return L4_ONLY_POOLS
    if t == "a100":
        return A100_ONLY_POOLS
    if t in ("both", "bf16"):
        return DEFAULT_BF16_POOLS
    raise ValueError(f"Unsupported gpu_target={gpu_target!r} for BF16 pools")


def _extract_v2_checkpoint_token_progress(p: Path) -> int:
    """Return actual student token progress for an M3B v2 checkpoint, or -1 if unavailable."""
    m_tok = re.search(r"_(?:resume_)?tok(\d+)\.pt$", p.name)
    if m_tok:
        return int(m_tok.group(1))
    try:
        import torch

        payload = torch.load(p, map_location="cpu", weights_only=False)
        if isinstance(payload, Mapping):
            tok_val = payload.get("processed_student_tokens")
            if tok_val is None:
                tok_val = payload.get("dose_target_tokens")
            if tok_val is not None:
                return int(tok_val)
    except Exception:
        pass
    return -1


def _resolve_latest_v2_checkpoint(
    ext_v2_dir: Path,
    *,
    arm_tag: str,
    seed: int = 15002,
) -> Path | None:
    if not ext_v2_dir.is_dir():
        return None
    cands = sorted(ext_v2_dir.glob(f"stage15_m3b_{arm_tag}_s{seed}_*.pt"))
    if not cands:
        return None

    def _sort_key(p: Path) -> tuple[int, float, str]:
        tok_v = _extract_v2_checkpoint_token_progress(p)
        return (tok_v, float(p.stat().st_mtime), p.name)

    cands.sort(key=_sort_key, reverse=True)
    return cands[0]


def _expected_public_asset_filename(asset_id: str) -> str:
    if asset_id.startswith("camras_satnogs_"):
        obs_id = asset_id[len("camras_satnogs_") :]
        return f"camras_iq_{obs_id}.raw.part_4194304"
    if asset_id == "cttc_indoor_rf_433_snr0_gaussian":
        return "cttc_f433_snr0_gaussian.tar.gz"
    if asset_id == "cttc_indoor_rf_433_snr10_qpsk":
        return "cttc_f433_snr10_qpsk.tar.gz"
    return asset_id


def _resolve_pilot_v2_curve_selection(
    *,
    sub_action: str,
    out_dir: Path,
    curve_selection_json: str,
    arm: str | None,
    target_tokens: int | None,
) -> tuple[str, int, Path | None]:
    """Resolve and validate (arm, target_tokens) for qual/bridge/other Pilot v2 sub-actions."""
    if sub_action not in ("eval_qual", "train_bridge", "eval_qual_bridge"):
        r_arm = str(arm) if (arm is not None and str(arm).strip()) else "arm_a"
        if target_tokens is not None:
            r_tok = int(target_tokens)
        elif sub_action == "diagnostic":
            r_tok = 250_000
        else:
            r_tok = 750_000
        cs_p = (
            Path(curve_selection_json).resolve()
            if str(curve_selection_json).strip()
            else (out_dir / "pilot_v2_curve_selection.json")
        )
        return r_arm, r_tok, (cs_p if cs_p.is_file() else None)

    require_arm_b = sub_action in ("train_bridge", "eval_qual_bridge")
    if require_arm_b and arm is not None and str(arm) != "arm_b":
        raise RuntimeError(f"Refusing {sub_action}: transfer bridge only supports arm='arm_b', got {arm!r}")

    cs_p = (
        Path(curve_selection_json).resolve()
        if str(curve_selection_json).strip()
        else (out_dir / "pilot_v2_curve_selection.json")
    )
    explicit_cs = bool(str(curve_selection_json).strip())
    if (arm is None and not require_arm_b) or target_tokens is None or explicit_cs or cs_p.is_file():
        if not cs_p.is_file():
            raise FileNotFoundError(
                f"Missing curve selection JSON for {sub_action}: {cs_p}. "
                "Run select_curve first or provide --curve-selection-json."
            )
        cs_data = json.loads(cs_p.read_text(encoding="utf-8"))
        status = cs_data.get("status")
        if status != "CURVE_SELECTED":
            raise RuntimeError(
                f"Refusing {sub_action}: curve selection status is {status!r} (expected 'CURVE_SELECTED') in {cs_p}"
            )
        sel = cs_data.get("curve_selection")
        if not isinstance(sel, Mapping) or not sel.get("found_pass"):
            raise RuntimeError(f"Invalid CURVE_SELECTED payload in {cs_p}: {sel!r}")
        sel_arm = str(sel.get("selected_arm", ""))
        if sel_arm not in ("arm_a", "arm_b"):
            raise RuntimeError(f"Invalid selected_arm {sel_arm!r} in {cs_p}")
        sel_tok = sel.get("selected_dose_tokens")
        if sel_tok is None or int(sel_tok) <= 0:
            raise RuntimeError(f"Invalid selected_dose_tokens {sel_tok!r} in {cs_p}")
        sel_tok_i = int(sel_tok)

        if require_arm_b and sel_arm != "arm_b":
            raise RuntimeError(
                f"Refusing {sub_action}: selected_arm in {cs_p} is {sel_arm!r}, but bridge only applies when selected_arm == 'arm_b'."
            )
        if arm is not None and str(arm) != sel_arm:
            raise ValueError(
                f"Explicit --arm {arm!r} conflicts with CURVE_SELECTED selected_arm={sel_arm!r} in {cs_p}"
            )
        if target_tokens is not None and int(target_tokens) != sel_tok_i:
            raise ValueError(
                f"Explicit --target-tokens {int(target_tokens)} conflicts with CURVE_SELECTED selected_dose_tokens={sel_tok_i} in {cs_p}"
            )
        return sel_arm, sel_tok_i, cs_p

    return ("arm_b" if require_arm_b else str(arm)), int(target_tokens), None


def _verify_pilot_v2_local_artifacts(
    *,
    repo: Path,
    cfg: Mapping[str, Any],
    ext_cache: Path,
    out_dir: Path,
    sub_action: str,
    arm: str,
    target_tokens: int,
    doses: Sequence[int],
    resume: bool,
    resume_checkpoint: str,
    arm_b_checkpoint: str,
    bridge_checkpoint: str,
    public_cache_dir_override: str,
    curve_selection_json: str = "",
) -> dict[str, Any]:
    if sub_action in ("eval_qual", "eval_qual_bridge"):
        panel_id = "qual" if sub_action == "eval_qual" else "qual_bridge"
        opened_panels: set[str] = set()
        ledger_p = out_dir / "pilot_v2_opened_panels.json"
        if ledger_p.is_file():
            try:
                l_data = json.loads(ledger_p.read_text(encoding="utf-8"))
                if isinstance(l_data, Mapping) and isinstance(l_data.get("panels"), Mapping):
                    opened_panels.update(str(k) for k in l_data["panels"].keys())
            except Exception:
                pass
        if (out_dir / "pilot_v2_qual_report.json").is_file():
            try:
                qr = json.loads((out_dir / "pilot_v2_qual_report.json").read_text(encoding="utf-8"))
                if isinstance(qr, Mapping) and isinstance(qr.get("qualification_result"), Mapping):
                    opened_panels.add("qual")
            except Exception:
                pass
        if (out_dir / "pilot_v2_bridge_qual_report.json").is_file():
            try:
                br = json.loads((out_dir / "pilot_v2_bridge_qual_report.json").read_text(encoding="utf-8"))
                if isinstance(br, Mapping) and isinstance(br.get("qual_bridge_result"), Mapping):
                    opened_panels.add("qual_bridge")
            except Exception:
                pass
        if panel_id in opened_panels:
            raise RuntimeError(
                f"One-shot qualification violation: panel {panel_id!r} was already opened once in {out_dir}"
            )

    if sub_action == "diagnostic":
        diag_qual_paths: list[Path] = [
            out_dir / "pilot_v2_qual_report.json",
            out_dir / "stage15_pilot_v2_report.json",
        ]
        cs_p = (
            Path(curve_selection_json).resolve()
            if str(curve_selection_json).strip()
            else (out_dir / "pilot_v2_curve_selection.json")
        )
        if cs_p.is_file():
            diag_qual_paths.extend([
                cs_p.parent / "pilot_v2_qual_report.json",
                cs_p.parent / "stage15_pilot_v2_report.json",
            ])
            try:
                cs_data = json.loads(cs_p.read_text(encoding="utf-8"))
                if cs_data.get("status") == "CURVE_SELECTED" and cs_data.get("qual_passed", False):
                    raise RuntimeError("Path B diagnostic refused: Path A curve & qualification already passed.")
            except RuntimeError:
                raise
            except Exception:
                pass
        seen_qp: set[Path] = set()
        for qp in diag_qual_paths:
            if qp in seen_qp or not qp.is_file():
                continue
            seen_qp.add(qp)
            try:
                q_data = json.loads(qp.read_text(encoding="utf-8"))
            except Exception:
                continue
            q_res = q_data.get("qualification_result")
            if isinstance(q_res, Mapping) and q_res.get("passed") is True:
                raise RuntimeError("Path B diagnostic refused: Path A curve & qualification already passed.")
    ext_v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    ext_pub_dir = Path(public_cache_dir_override).resolve() if public_cache_dir_override else (ext_cache / "public_datasets")
    seed = int(cfg.get("pilot", {}).get("seed", 15002))
    pre = cfg.get("pretrain_artifacts", {})

    s14b_ckpt = ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    if not s14b_ckpt.is_file():
        raise FileNotFoundError(f"Missing external Stage 14B checkpoint: {s14b_ckpt.name}")
    s14b_sha = _sha256_file(s14b_ckpt)
    if s14b_sha != EXPECTED_STAGE14B_FULL_SHA256:
        raise RuntimeError(f"Stage 14B checkpoint SHA-256 mismatch: {s14b_sha} != {EXPECTED_STAGE14B_FULL_SHA256}")

    needs_init = sub_action in ("train_arm", "full_pipeline", "diagnostic")
    needs_pilot_stream = sub_action in ("train_arm", "full_pipeline", "diagnostic")
    needs_bridge_stream = sub_action in ("train_bridge", "full_pipeline")
    needs_public_iq = sub_action in ("train_arm", "train_bridge", "full_pipeline", "diagnostic")

    shared_init_p = ext_v2_dir / str(pre.get("shared_lora_init", {}).get("filename", "stage15_pilot_v2_shared_init.pt"))
    pilot_stream_p = ext_v2_dir / str(pre.get("pilot_stream_manifest", {}).get("filename", "m3b_pretokenized_stream_manifest.pt"))
    bridge_stream_p = ext_v2_dir / str(pre.get("bridge_stream_manifest", {}).get("filename", "m3b_bridge_pretokenized_stream.pt"))

    exp_init_sha = ""
    if needs_init:
        if not shared_init_p.is_file():
            raise FileNotFoundError(f"Missing shared LoRA init artifact: {shared_init_p.name}")
        act_i = _sha256_file(shared_init_p)
        req_i = str(pre.get("shared_lora_init", {}).get("file_sha256", ""))
        if req_i and act_i != req_i:
            raise RuntimeError(f"shared_init SHA-256 mismatch: {act_i} != {req_i}")
        exp_init_sha = act_i

    exp_pilot_sha = ""
    if needs_pilot_stream:
        if not pilot_stream_p.is_file():
            raise FileNotFoundError(f"Missing pilot stream manifest: {pilot_stream_p.name}")
        act_p = _sha256_file(pilot_stream_p)
        req_p = str(pre.get("pilot_stream_manifest", {}).get("file_sha256", ""))
        if req_p and act_p != req_p:
            raise RuntimeError(f"pilot_stream SHA-256 mismatch: {act_p} != {req_p}")
        exp_pilot_sha = act_p

    exp_bridge_sha = ""
    if needs_bridge_stream:
        if not bridge_stream_p.is_file():
            raise FileNotFoundError(f"Missing bridge stream manifest: {bridge_stream_p.name}")
        act_b = _sha256_file(bridge_stream_p)
        req_b = str(pre.get("bridge_stream_manifest", {}).get("file_sha256", ""))
        if req_b and act_b != req_b:
            raise RuntimeError(f"bridge_stream SHA-256 mismatch: {act_b} != {req_b}")
        exp_bridge_sha = act_b

    verified_pub_assets = 0
    if needs_public_iq:
        assets = list(cfg.get("training", {}).get("real_iq_train_assets", []))
        if not ext_pub_dir.is_dir():
            raise FileNotFoundError(f"Missing public_datasets cache directory: {ext_pub_dir.name}")
        manifests_rep_p = repo / str(pre.get("manifests_report", "research/stage14_open_signal/results_stage15/m3b_pretrain_manifests.json"))
        expected_asset_shas: dict[str, str] = {}
        if manifests_rep_p.is_file():
            try:
                m_rep = json.loads(manifests_rep_p.read_text(encoding="utf-8"))
                for rec in m_rep.get("prefetch_iq_audit", {}).get("assets", []):
                    if rec.get("asset_id") and rec.get("sha256"):
                        expected_asset_shas[str(rec["asset_id"])] = str(rec["sha256"])
            except Exception:
                expected_asset_shas = {}
        for aid in assets:
            fname = _expected_public_asset_filename(str(aid))
            ap = ext_pub_dir / fname
            if not ap.is_file():
                raise FileNotFoundError(f"Missing public_datasets asset {fname} for {aid}")
            if aid in expected_asset_shas:
                act_a = _sha256_file(ap)
                if act_a != expected_asset_shas[aid]:
                    raise RuntimeError(f"Public IQ asset {fname} SHA-256 mismatch: {act_a} != {expected_asset_shas[aid]}")
            verified_pub_assets += 1

    stage_ckpts: list[Path] = []
    resolved_resume_p: Path | None = None
    if resume_checkpoint:
        cand = Path(resume_checkpoint)
        if not cand.is_absolute():
            cand = ext_v2_dir / cand
        if not cand.is_file():
            raise FileNotFoundError(f"Missing --resume-checkpoint: {cand.name}")
        resolved_resume_p = cand
        stage_ckpts.append(cand)
    elif resume:
        r_tag = "bridge" if sub_action == "train_bridge" else arm
        resolved_resume_p = _resolve_latest_v2_checkpoint(ext_v2_dir, arm_tag=r_tag, seed=seed)
        if resolved_resume_p is not None:
            stage_ckpts.append(resolved_resume_p)

    resolved_arm_b_p: Path | None = None
    resolved_bridge_p: Path | None = None
    if sub_action == "eval_curve":
        for d in doses:
            cp = ext_v2_dir / f"stage15_m3b_{arm}_s{seed}_tok{int(d)}.pt"
            if not cp.is_file():
                raise FileNotFoundError(f"Missing curve checkpoint for {arm}@{d}: {cp.name}")
            stage_ckpts.append(cp)
    elif sub_action == "eval_qual":
        cp = ext_v2_dir / f"stage15_m3b_{arm}_s{seed}_tok{int(target_tokens)}.pt"
        if not cp.is_file():
            raise FileNotFoundError(f"Missing qual checkpoint for {arm}@{target_tokens}: {cp.name}")
        stage_ckpts.append(cp)
    elif sub_action == "train_bridge":
        if arm_b_checkpoint:
            cand = Path(arm_b_checkpoint)
            if not cand.is_absolute():
                cand = ext_v2_dir / cand
        else:
            cand = ext_v2_dir / f"stage15_m3b_arm_b_s{seed}_tok{int(target_tokens)}.pt"
        if not cand.is_file():
            raise FileNotFoundError(f"Missing Arm B checkpoint for train_bridge: {cand.name}")
        resolved_arm_b_p = cand
        if cand not in stage_ckpts:
            stage_ckpts.append(cand)
    elif sub_action == "eval_qual_bridge":
        if bridge_checkpoint:
            cand = Path(bridge_checkpoint)
            if not cand.is_absolute():
                cand = ext_v2_dir / cand
        else:
            cand = ext_v2_dir / f"stage15_m3b_bridge_s{seed}_tok{int(target_tokens)}.pt"
        if not cand.is_file():
            raise FileNotFoundError(f"Missing bridge checkpoint for eval_qual_bridge: {cand.name}")
        resolved_bridge_p = cand
        stage_ckpts.append(cand)

    return {
        "s14b_ckpt": s14b_ckpt,
        "shared_init_p": shared_init_p if needs_init else None,
        "pilot_stream_p": pilot_stream_p if needs_pilot_stream else None,
        "bridge_stream_p": bridge_stream_p if needs_bridge_stream else None,
        "exp_init_sha": exp_init_sha,
        "exp_pilot_sha": exp_pilot_sha,
        "exp_bridge_sha": exp_bridge_sha,
        "needs_public_iq": needs_public_iq,
        "verified_public_assets": verified_pub_assets,
        "stage_ckpts": stage_ckpts,
        "resolved_resume_p": resolved_resume_p,
        "resolved_arm_b_p": resolved_arm_b_p,
        "resolved_bridge_p": resolved_bridge_p,
        "frozen_baseline_local": (out_dir / "m3b_frozen_baseline.json") if (out_dir / "m3b_frozen_baseline.json").is_file() else None,
    }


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
        upload_files_with_retries(
            colab_exe,
            session_name,
            part_uploads,
            max_attempts=3,
            timeout_s=300,
        )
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
        f"assert h == {expected_sha!r}, 'Chunk upload SHA mismatch for ' + {remote_filename!r} + f': {{h}}'\n"
    )
    run_remote_prep(colab_exe, session_name, reasm_script, max_attempts=3, timeout_s=240)


def _download_single_remote_file_with_retries(
    colab_exe: str,
    session_name: str,
    remote_path: str,
    local_path: Path,
    *,
    max_attempts: int = 3,
    timeout_s: int = 300,
) -> bool:
    local_path.parent.mkdir(parents=True, exist_ok=True)
    for attempt in range(1, max_attempts + 1):
        try:
            cp = run_cmd(
                [colab_exe, "download", "-s", session_name, remote_path, str(local_path)],
                check=False,
                stream=False,
                timeout=timeout_s,
            )
            if cp.returncode == 0 and local_path.is_file() and local_path.stat().st_size > 0:
                return True
        except subprocess.TimeoutExpired:
            pass
        if attempt < max_attempts:
            time.sleep(5.0)
    return False


def _sync_remote_checkpoints_to_external_cache(
    *,
    colab_exe: str,
    session_name: str,
    out_dir: Path,
    ext_v2_dir: Path,
    skip_filenames: set[str] | None = None,
) -> list[dict[str, Any]]:
    ext_v2_dir.mkdir(parents=True, exist_ok=True)
    manifest_p = out_dir / "_ckpt_sync_manifest.json"
    if not manifest_p.is_file():
        return []
    manifest = json.loads(manifest_p.read_text(encoding="utf-8"))
    manifest_p.unlink(missing_ok=True)
    skip = set(skip_filenames or ())
    synced: list[dict[str, Any]] = []

    for entry in manifest.get("checkpoints", []):
        fname = str(entry["filename"])
        exp_sha = str(entry["sha256"])
        parts = list(entry.get("parts", []))
        local_dest = ext_v2_dir / fname
        if fname in skip and local_dest.is_file() and _sha256_file(local_dest) == exp_sha:
            synced.append({"filename": fname, "sha256": exp_sha, "verified": True, "skipped_already_local": True})
            continue
        if local_dest.is_file() and _sha256_file(local_dest) == exp_sha:
            synced.append({"filename": fname, "sha256": exp_sha, "verified": True, "skipped_already_local": True})
            continue

        ok = False
        if parts:
            with tempfile.TemporaryDirectory() as td_dl:
                tmp_parts: list[Path] = []
                all_parts_ok = True
                for p_name in parts:
                    lp = Path(td_dl) / p_name
                    p_ok = _download_single_remote_file_with_retries(
                        colab_exe,
                        session_name,
                        f"{REMOTE_PILOT_V2_CKPT_SYNC_DIR}/{p_name}",
                        lp,
                        max_attempts=3,
                        timeout_s=300,
                    )
                    if not p_ok:
                        all_parts_ok = False
                        break
                    tmp_parts.append(lp)
                if all_parts_ok:
                    tmp_out = local_dest.with_suffix(".pt.tmp")
                    with tmp_out.open("wb") as wf:
                        for lp in tmp_parts:
                            wf.write(lp.read_bytes())
                    tmp_out.replace(local_dest)
                    ok = True
        else:
            ok = _download_single_remote_file_with_retries(
                colab_exe,
                session_name,
                f"{REMOTE_PILOT_V2_CKPT_DIR}/{fname}",
                local_dest,
                max_attempts=3,
                timeout_s=300,
            )
        sha_ok = bool(ok and local_dest.is_file() and _sha256_file(local_dest) == exp_sha)
        synced.append({"filename": fname, "sha256": exp_sha, "verified": sha_ok})
    return synced


def _build_pilot_v2_stage15_argv(
    *,
    sub_action: str,
    cfg_remote_path: str,
    public_cache_dir: str,
    arm: str,
    target_tokens: int,
    doses: str,
    pilot_max_wall_s: float | None,
    save_every_updates: int,
    resume_remote_path: str | None = None,
    arm_b_remote_path: str | None = None,
    bridge_remote_path: str | None = None,
    diagnostic_kind: str = "",
    curve_selection_remote_path: str | None = None,
) -> list[str]:
    max_wall_str = "none" if (pilot_max_wall_s is None or float(pilot_max_wall_s) <= 0.0) else str(float(pilot_max_wall_s))
    shared_init_remote = f"{REMOTE_SHARED_ARTIFACTS_DIR}/stage15_pilot_v2_shared_init.pt"
    pilot_stream_remote = f"{REMOTE_SHARED_ARTIFACTS_DIR}/m3b_pretokenized_stream_manifest.pt"
    bridge_stream_remote = f"{REMOTE_SHARED_ARTIFACTS_DIR}/m3b_bridge_pretokenized_stream.pt"

    if sub_action == "full_pipeline":
        argv = [
            "--mode", "pilot_v2",
            "--config", cfg_remote_path,
            "--stage14b-checkpoint", f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
            "--output-dir", REMOTE_PILOT_V2_OUT_DIR,
            "--checkpoint-dir", REMOTE_PILOT_V2_CKPT_DIR,
            "--public-cache-dir", public_cache_dir,
            "--shared-lora-init-path", shared_init_remote,
            "--stream-manifest-path", pilot_stream_remote,
            "--bridge-manifest-path", bridge_stream_remote,
            "--max-wall-s", max_wall_str,
            "--save-every-updates", str(int(save_every_updates)),
        ]
        return argv

    mode_map = {
        "frozen_baseline": "m3b_frozen_baseline",
        "train_arm": "m3b_train_arm",
        "eval_curve": "m3b_eval_curve",
        "select_curve": "m3b_select_curve",
        "eval_qual": "m3b_eval_qual",
        "train_bridge": "m3b_train_bridge",
        "eval_qual_bridge": "m3b_eval_qual_bridge",
        "diagnostic": "m3b_diagnostic",
    }
    argv = [
        "--mode", mode_map[sub_action],
        "--config", cfg_remote_path,
        "--stage14b-checkpoint", f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
        "--output-dir", REMOTE_PILOT_V2_OUT_DIR,
        "--checkpoint-dir", REMOTE_PILOT_V2_CKPT_DIR,
        "--max-wall-s", max_wall_str,
    ]
    if sub_action in ("train_arm", "eval_curve", "eval_qual"):
        argv.extend(["--arm", arm])
    if sub_action in ("train_arm", "eval_qual", "train_bridge", "eval_qual_bridge", "diagnostic"):
        argv.extend(["--target-tokens", str(int(target_tokens))])
    if sub_action == "eval_curve":
        argv.extend(["--doses", str(doses)])
    if sub_action in ("train_arm", "train_bridge"):
        argv.extend(["--save-every-updates", str(int(save_every_updates))])
        argv.extend(["--public-cache-dir", public_cache_dir])
    if sub_action in ("train_arm", "diagnostic"):
        argv.extend(["--shared-lora-init-path", shared_init_remote])
        argv.extend(["--stream-manifest-path", pilot_stream_remote])
    if sub_action == "train_bridge":
        argv.extend(["--bridge-manifest-path", bridge_stream_remote])
        if arm_b_remote_path:
            argv.extend(["--arm-b-checkpoint", arm_b_remote_path])
    if sub_action == "eval_qual_bridge" and bridge_remote_path:
        argv.extend(["--bridge-checkpoint", bridge_remote_path])
    if resume_remote_path and sub_action in ("train_arm", "train_bridge"):
        argv.extend(["--resume-checkpoint", resume_remote_path])
    if sub_action in ("eval_qual", "train_bridge", "eval_qual_bridge") and curve_selection_remote_path:
        argv.extend(["--curve-selection-json", curve_selection_remote_path])
    if sub_action == "diagnostic":
        if diagnostic_kind not in ("delay_dependent", "zero_gap_failure"):
            raise ValueError("--diagnostic-kind delay_dependent|zero_gap_failure is required for diagnostic")
        argv.extend(["--public-cache-dir", public_cache_dir])
        argv.extend(["--diagnostic-kind", diagnostic_kind])
        if curve_selection_remote_path:
            argv.extend(["--curve-selection-json", curve_selection_remote_path])
    return argv


def _validate_pilot_v2_inline_c_payloads(driver_src: str, *, eff_tag: str) -> None:
    """AST-extract and compile any inline `-c` Python payloads inside the rendered driver."""
    tree = ast.parse(driver_src)
    assigns: dict[str, ast.expr] = {}
    c_exprs: list[ast.expr] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            assigns[node.targets[0].id] = node.value
        if isinstance(node, ast.List):
            for idx, elt in enumerate(node.elts[:-1]):
                if isinstance(elt, ast.Constant) and elt.value == "-c":
                    c_exprs.append(node.elts[idx + 1])
    assert c_exprs, f"Expected at least one -c payload in pilot_v2 driver ({eff_tag})"
    ns: dict[str, Any] = {
        "wheel_json": Path(f"{REMOTE_PILOT_V2_OUT_DIR}/wheel_install_pilot_v2_{eff_tag}.json"),
        "action_tag": eff_tag,
    }
    for var_name, expr in assigns.items():
        if var_name == "boot_code" or var_name.endswith("_code"):
            val = eval(compile(ast.Expression(body=expr), f"<driver_{var_name}>", "eval"), {"__builtins__": __builtins__}, ns)
            ns[var_name] = val
    for idx, c_expr in enumerate(c_exprs):
        payload = eval(compile(ast.Expression(body=c_expr), f"<driver_c_expr_{idx}>", "eval"), {"__builtins__": __builtins__}, ns)
        assert isinstance(payload, str) and payload.strip(), f"Empty -c payload #{idx} in driver"
        compile(payload, f"<remote_driver_pilot_v2_{eff_tag}_c_{idx}>", "exec")


def _build_pilot_v2_driver_and_worker_sources(
    *,
    hf_home: str,
    public_cache_dir: str,
    cfg_remote_path: str,
    sub_action: str,
    exp_init_sha: str,
    exp_pilot_sha: str,
    exp_bridge_sha: str,
    needs_public_iq: bool,
    stage15_argv: Sequence[str],
    action_tag: str | None = None,
) -> tuple[str, str]:
    eff_tag = str(action_tag).strip() if (action_tag is not None and str(action_tag).strip()) else str(sub_action)
    wheel_json_remote = f"{REMOTE_PILOT_V2_OUT_DIR}/wheel_install_pilot_v2_{eff_tag}.json"
    worker_src = (
        REMOTE_PILOT_V2_WORKER_TEMPLATE.replace('"__HF_HOME__"', json.dumps(str(hf_home)))
        .replace('"__PUBLIC_CACHE_DIR__"', json.dumps(str(public_cache_dir)))
        .replace('"__SUB_ACTION__"', json.dumps(str(sub_action)))
        .replace('"__ACTION_TAG__"', json.dumps(eff_tag))
        .replace('"__CFG_PATH__"', json.dumps(str(cfg_remote_path)))
        .replace('"__WHEEL_JSON_PATH__"', json.dumps(wheel_json_remote))
        .replace("__STAGE15_ARGV_JSON__", json.dumps(list(stage15_argv)))
    )
    driver_src = (
        REMOTE_PILOT_V2_DRIVER_TEMPLATE.replace('"__HF_HOME__"', json.dumps(str(hf_home)))
        .replace('"__PUBLIC_CACHE_DIR__"', json.dumps(str(public_cache_dir)))
        .replace('"__SUB_ACTION__"', json.dumps(str(sub_action)))
        .replace('"__ACTION_TAG__"', json.dumps(eff_tag))
        .replace('"__CFG_PATH__"', json.dumps(str(cfg_remote_path)))
        .replace('"__STAGE14B_SHA256__"', json.dumps(EXPECTED_STAGE14B_FULL_SHA256))
        .replace('"__EXPECTED_INIT_SHA256__"', json.dumps(str(exp_init_sha)))
        .replace('"__EXPECTED_PILOT_SHA256__"', json.dumps(str(exp_pilot_sha)))
        .replace('"__EXPECTED_BRIDGE_SHA256__"', json.dumps(str(exp_bridge_sha)))
        .replace("__NEEDS_PUBLIC_IQ__", "True" if needs_public_iq else "False")
    )
    compile(worker_src, f"<remote_worker_pilot_v2_{eff_tag}>", "exec")
    compile(driver_src, f"<remote_driver_pilot_v2_{eff_tag}>", "exec")
    _validate_pilot_v2_inline_c_payloads(driver_src, eff_tag=eff_tag)
    return driver_src, worker_src


def _run_pilot_v2(args: argparse.Namespace) -> int:
    from .stage15_train import run_m3b_select_curve

    repo = Path(args.repo_root).resolve()
    out_rel = (
        args.out_dir
        if args.out_dir != "research/stage14_open_signal/results_stage15_pilot"
        else "research/stage14_open_signal/results_stage15"
    )
    out_dir = Path(out_rel)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    cfg_path = Path(args.config)
    if not cfg_path.is_absolute():
        cfg_path = repo / cfg_path
    cfg = json.loads(cfg_path.read_text(encoding="utf-8"))

    sub_action = str(args.sub_action)
    if sub_action == "select_curve":
        doses_arg = args.doses if args.doses else None
        res = run_m3b_select_curve(
            config_path=cfg_path,
            output_dir=out_dir,
            doses=doses_arg,
        )
        print(f"[CLI-V2] select_curve status={res.get('status')} selection={res.get('curve_selection')}", flush=True)
        return 0

    if sub_action == "diagnostic" and args.diagnostic_kind not in ("delay_dependent", "zero_gap_failure"):
        print("[CLI-V2] --diagnostic-kind delay_dependent|zero_gap_failure is required for --sub-action diagnostic", flush=True)
        return 2

    ext_cache = default_external_cache_dir(repo)
    ext_v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    ext_v2_dir.mkdir(parents=True, exist_ok=True)
    doses_str = str(args.doses) if getattr(args, "doses", None) else "250000,500000,750000"
    doses_list = [int(p.strip()) for p in doses_str.split(",") if p.strip()]

    try:
        resolved_arm, resolved_target_tokens, curve_sel_local = _resolve_pilot_v2_curve_selection(
            sub_action=sub_action,
            out_dir=out_dir,
            curve_selection_json=str(getattr(args, "curve_selection_json", "") or ""),
            arm=getattr(args, "arm", None),
            target_tokens=getattr(args, "target_tokens", None),
        )
        verified = _verify_pilot_v2_local_artifacts(
            repo=repo,
            cfg=cfg,
            ext_cache=ext_cache,
            out_dir=out_dir,
            sub_action=sub_action,
            arm=resolved_arm,
            target_tokens=resolved_target_tokens,
            doses=doses_list,
            resume=bool(args.resume),
            resume_checkpoint=str(args.resume_checkpoint),
            arm_b_checkpoint=str(args.arm_b_checkpoint),
            bridge_checkpoint=str(args.bridge_checkpoint),
            public_cache_dir_override=str(args.public_cache_dir),
            curve_selection_json=str(getattr(args, "curve_selection_json", "") or ""),
        )
    except Exception as exc:
        print(f"[CLI-V2] Local artifact preflight failed: {exc}", flush=True)
        return 2

    action_tag = _pilot_v2_action_tag(sub_action, arm=resolved_arm)
    pools = _resolve_bf16_pools_for_target(str(args.gpu_target))
    max_rounds = max(int(args.bf16_rounds), int(args.a100_rounds)) if str(args.gpu_target).lower() in ("both", "bf16", "a100") else int(args.bf16_rounds)
    session_name = f"stage15_v2_{action_tag}"
    colab_exe = resolve_colab_exe()
    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()

    try:
        ctx = ColabBF16Session(
            colab_exe,
            session_name,
            reuse_session=args.reuse_session,
            pools=pools,
            max_rounds=max(1, max_rounds),
            sleep_between_rounds_s=float(args.sleep_between_rounds_s),
        )
    except Exception as exc:
        print(f"[CLI-V2] {exc}", flush=True)
        return 2

    rc = 1
    dl_ok = False
    remote_rc: int | None = None
    synced_ckpts: list[dict[str, Any]] = []
    cache_cfg_dict: dict[str, Any] = {}
    gpu_tier_prov: str | None = None
    probe_log_clean: list[str] = []

    try:
        with ctx as sess:
            if sess.gpu_tier is None:
                print("[CLI-V2] No qualifying BF16 GPU pool available; exiting cleanly (75).", flush=True)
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
            cache_cfg_dict = {
                "drive_mounted": cache_cfg.drive_mounted,
                "hf_home": cache_cfg.hf_home,
                "public_cache_dir": cache_cfg.public_cache_dir,
            }

            try:
                run_remote_prep(colab_exe, live_sess, REMOTE_PREP_SCRIPT_V2, max_attempts=2, timeout_s=120)

                bundle_files = _build_stage14_bundle_files(repo)
                with tempfile.TemporaryDirectory() as td:
                    empty_init = Path(td) / "__init__.py"
                    empty_init.write_text("", encoding="utf-8")
                    bundle_files.insert(0, (empty_init, "research/__init__.py"))
                    upload_tar_bundle_with_retries(
                        colab_exe,
                        live_sess,
                        bundle_files,
                        REMOTE_WORK_ROOT,
                        max_attempts=3,
                        timeout_s=240,
                    )

                upload_files_with_retries(
                    colab_exe,
                    live_sess,
                    [(verified["s14b_ckpt"], f"{REMOTE_INPUTS_DIR}/stage14b_full_final.pt")],
                    max_attempts=3,
                    timeout_s=600,
                )

                manifest_pairs: list[tuple[Path, str]] = []
                if verified["pilot_stream_p"] is not None:
                    manifest_pairs.append((verified["pilot_stream_p"], "m3b_pretokenized_stream_manifest.pt"))
                if verified["bridge_stream_p"] is not None:
                    manifest_pairs.append((verified["bridge_stream_p"], "m3b_bridge_pretokenized_stream.pt"))
                if manifest_pairs:
                    upload_tar_bundle_with_retries(
                        colab_exe,
                        live_sess,
                        manifest_pairs,
                        REMOTE_SHARED_ARTIFACTS_DIR,
                        max_attempts=3,
                        timeout_s=300,
                    )
                if verified["shared_init_p"] is not None:
                    _chunked_upload_file(
                        colab_exe,
                        live_sess,
                        verified["shared_init_p"],
                        REMOTE_SHARED_ARTIFACTS_DIR,
                        "stage15_pilot_v2_shared_init.pt",
                    )

                staged_ckpt_names: set[str] = set()
                for ckpt_p in verified["stage_ckpts"]:
                    staged_ckpt_names.add(ckpt_p.name)
                    if ckpt_p.stat().st_size > 16_777_216:
                        _chunked_upload_file(
                            colab_exe,
                            live_sess,
                            ckpt_p,
                            REMOTE_PILOT_V2_CKPT_DIR,
                            ckpt_p.name,
                        )
                    else:
                        upload_files_with_retries(
                            colab_exe,
                            live_sess,
                            [(ckpt_p, f"{REMOTE_PILOT_V2_CKPT_DIR}/{ckpt_p.name}")],
                            max_attempts=3,
                            timeout_s=300,
                        )

                if sub_action in ("eval_curve", "eval_qual") and verified["frozen_baseline_local"] is not None:
                    upload_files_with_retries(
                        colab_exe,
                        live_sess,
                        [(verified["frozen_baseline_local"], f"{REMOTE_PILOT_V2_OUT_DIR}/m3b_frozen_baseline.json")],
                        max_attempts=3,
                        timeout_s=120,
                    )

                curve_sel_remote: str | None = None
                if sub_action in ("eval_qual", "train_bridge", "eval_qual_bridge", "diagnostic") and curve_sel_local is not None and curve_sel_local.is_file():
                    curve_sel_remote = f"{REMOTE_PILOT_V2_OUT_DIR}/pilot_v2_curve_selection.json"
                    upload_files_with_retries(
                        colab_exe,
                        live_sess,
                        [(curve_sel_local, curve_sel_remote)],
                        max_attempts=3,
                        timeout_s=120,
                    )
                if sub_action == "diagnostic":
                    diag_uploads: list[tuple[Path, str]] = []
                    seen_diag_names: set[str] = set()
                    search_dirs = [out_dir]
                    if curve_sel_local is not None:
                        search_dirs.append(curve_sel_local.parent)
                    for q_fname in ("pilot_v2_qual_report.json", "pilot_v2_bridge_qual_report.json"):
                        for sd in search_dirs:
                            cand_q = sd / q_fname
                            if cand_q.is_file() and q_fname not in seen_diag_names:
                                seen_diag_names.add(q_fname)
                                diag_uploads.append((cand_q, f"{REMOTE_PILOT_V2_OUT_DIR}/{q_fname}"))
                                break
                    if diag_uploads:
                        upload_files_with_retries(
                            colab_exe,
                            live_sess,
                            diag_uploads,
                            max_attempts=3,
                            timeout_s=120,
                        )

                cfg_rel = repo_rel_posix(cfg_path, repo)
                cfg_remote = f"{REMOTE_WORK_ROOT}/{cfg_rel}"
                stage15_argv = _build_pilot_v2_stage15_argv(
                    sub_action=sub_action,
                    cfg_remote_path=cfg_remote,
                    public_cache_dir=cache_cfg.public_cache_dir,
                    arm=resolved_arm,
                    target_tokens=resolved_target_tokens,
                    doses=doses_str,
                    pilot_max_wall_s=args.pilot_max_wall_s,
                    save_every_updates=int(args.save_every_updates),
                    resume_remote_path=(
                        f"{REMOTE_PILOT_V2_CKPT_DIR}/{verified['resolved_resume_p'].name}"
                        if verified["resolved_resume_p"] is not None
                        else None
                    ),
                    arm_b_remote_path=(
                        f"{REMOTE_PILOT_V2_CKPT_DIR}/{verified['resolved_arm_b_p'].name}"
                        if verified["resolved_arm_b_p"] is not None
                        else None
                    ),
                    bridge_remote_path=(
                        f"{REMOTE_PILOT_V2_CKPT_DIR}/{verified['resolved_bridge_p'].name}"
                        if verified["resolved_bridge_p"] is not None
                        else None
                    ),
                    diagnostic_kind=str(args.diagnostic_kind),
                    curve_selection_remote_path=curve_sel_remote,
                )
                driver_src, worker_src = _build_pilot_v2_driver_and_worker_sources(
                    hf_home=cache_cfg.hf_home,
                    public_cache_dir=cache_cfg.public_cache_dir,
                    cfg_remote_path=cfg_remote,
                    sub_action=sub_action,
                    action_tag=action_tag,
                    exp_init_sha=verified["exp_init_sha"],
                    exp_pilot_sha=verified["exp_pilot_sha"],
                    exp_bridge_sha=verified["exp_bridge_sha"],
                    needs_public_iq=bool(verified["needs_public_iq"]),
                    stage15_argv=stage15_argv,
                )

                remote_drv_path = f"/content/_driver_pilot_v2_{action_tag}.py"
                remote_wrk_path = f"/content/_worker_pilot_v2_{action_tag}.py"
                remote_stdout_path = f"/content/_driver_pilot_v2_{action_tag}.stdout"
                remote_pid_path = f"/content/_driver_pilot_v2_{action_tag}.pid"
                with tempfile.TemporaryDirectory() as td:
                    drv_p = Path(td) / f"_driver_pilot_v2_{action_tag}.py"
                    wrk_p = Path(td) / f"_worker_pilot_v2_{action_tag}.py"
                    drv_p.write_text(driver_src, encoding="utf-8")
                    wrk_p.write_text(worker_src, encoding="utf-8")
                    upload_files_with_retries(
                        colab_exe,
                        live_sess,
                        [(drv_p, remote_drv_path), (wrk_p, remote_wrk_path)],
                        max_attempts=3,
                        timeout_s=120,
                    )

                launch_src = (
                    "import subprocess, sys\n"
                    "from pathlib import Path\n"
                    f"log_p = Path({remote_stdout_path!r})\n"
                    f"pid_p = Path({remote_pid_path!r})\n"
                    "done_p = Path('/content/pilot_v2_out/_driver_done.json')\n"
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
                    "print(f'LAUNCHED_PID={proc.pid}', flush=True)\n"
                )
                run_remote_prep(colab_exe, live_sess, launch_src, max_attempts=3, timeout_s=120)

                offset = 0
                poll_failures = 0
                dead_polls = 0
                poll_deadline = time.monotonic() + float(args.poll_timeout_s)
                with tempfile.TemporaryDirectory() as td_poll:
                    poll_script_p = Path(td_poll) / f"_poll_v2_{action_tag}.py"
                    while time.monotonic() < poll_deadline:
                        poll_src = (
                            "import base64, json, os\n"
                            "from pathlib import Path\n"
                            f"off = {offset}\n"
                            f"log_p = Path({remote_stdout_path!r})\n"
                            f"pid_p = Path({remote_pid_path!r})\n"
                            "done_p = Path('/content/pilot_v2_out/_driver_done.json')\n"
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
                            "        stat_p = Path(f'/proc/{pid}/stat')\n"
                            "        if stat_p.is_file():\n"
                            "            st_txt = stat_p.read_text(encoding='utf-8', errors='ignore')\n"
                            "            rp = st_txt.rfind(')')\n"
                            "            state = st_txt[rp + 2 : rp + 3] if rp >= 0 else ''\n"
                            "            alive = state != 'Z'\n"
                            "        else:\n"
                            "            alive = True\n"
                            "    except Exception:\n"
                            "        alive = False\n"
                            "meta = {'offset': new_off, 'done': done, 'alive': alive, 'chunk_b64': base64.b64encode(chunk).decode('ascii')}\n"
                            "print('__POLL_META__=' + json.dumps(meta), flush=True)\n"
                        )
                        poll_script_p.write_text(poll_src, encoding="utf-8")
                        try:
                            cp = run_cmd(
                                [colab_exe, "exec", "-s", live_sess, "--timeout", "60", "-f", str(poll_script_p)],
                                check=False,
                                stream=False,
                                timeout=90,
                            )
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
                            txt = base64.b64decode(b64).decode("utf-8", errors="replace")
                            if txt:
                                print(txt, end="", flush=True)
                        if meta.get("done"):
                            break
                        if not meta.get("alive"):
                            dead_polls += 1
                            if dead_polls >= 2:
                                print(f"[CLI-V2] Remote driver exited without _driver_done.json.", flush=True)
                                break
                            time.sleep(5.0)
                        else:
                            dead_polls = 0
                            time.sleep(20.0)
            finally:
                dl_ok, remote_rc = download_tar_and_extract(
                    colab_exe,
                    live_sess,
                    REMOTE_PILOT_V2_TAR_PATH,
                    out_dir,
                    max_attempts=3,
                    timeout_s=300,
                )
                (out_dir / "remote_exit_code.txt").unlink(missing_ok=True)
                for p in out_dir.rglob("*"):
                    if p.is_file() and p.suffix in {".log", ".json", ".md"}:
                        sanitize_log_file(p)
                manifest_present = (out_dir / "_ckpt_sync_manifest.json").is_file()
                if dl_ok and not manifest_present:
                    print(
                        f"[CLI-V2] ERROR: _ckpt_sync_manifest.json missing after extracting {REMOTE_PILOT_V2_TAR_PATH}",
                        flush=True,
                    )
                synced_ckpts = _sync_remote_checkpoints_to_external_cache(
                    colab_exe=colab_exe,
                    session_name=live_sess,
                    out_dir=out_dir,
                    ext_v2_dir=ext_v2_dir,
                    skip_filenames=staged_ckpt_names,
                )

            ckpt_producing = sub_action in CKPT_PRODUCING_SUB_ACTIONS
            nonempty_ckpt_ok = True
            if ckpt_producing and remote_rc == 0:
                if len(synced_ckpts) == 0:
                    nonempty_ckpt_ok = False
                elif sub_action == "train_bridge" and not any(
                    "stage15_m3b_bridge_" in str(c.get("filename", "")) for c in synced_ckpts
                ):
                    nonempty_ckpt_ok = False
            if not nonempty_ckpt_ok:
                print(
                    f"[CLI-V2] ERROR: Checkpoint-producing sub-action {sub_action!r} exited 0 with missing/empty synced checkpoints: {synced_ckpts}",
                    flush=True,
                )

            all_ckpts_ok = (
                manifest_present
                and nonempty_ckpt_ok
                and all(bool(c.get("verified", False)) for c in synced_ckpts)
            )
            disp_ok = (out_dir / f"dispatch_assertion_{action_tag}.json").is_file()
            rc = 0 if (dl_ok and remote_rc == 0 and all_ckpts_ok and disp_ok) else (remote_rc if (remote_rc is not None and remote_rc != 0) else 1)

            meta_out = {
                "schema": "stage15_pilot_v2_colab_launcher_meta_v1",
                "sub_action": sub_action,
                "action_tag": action_tag,
                "arm": resolved_arm if sub_action in ARM_SCOPED_PILOT_V2_SUB_ACTIONS else None,
                "target_tokens": resolved_target_tokens,
                "started_utc": started_utc,
                "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "gpu_tier_provisioned": gpu_tier_prov,
                "drive_mounted": cache_cfg_dict.get("drive_mounted", False),
                "external_checkpoint_cache_label": "em_floatformer_stage14/checkpoints/stage15_pilot_v2",
                "out_dir_rel": repo_rel_posix(out_dir, repo),
                "download_ok": bool(dl_ok),
                "remote_rc": remote_rc,
                "dispatch_assertion_present": disp_ok,
                "ckpt_sync_manifest_present": manifest_present,
                "nonempty_checkpoints_ok": nonempty_ckpt_ok,
                "synced_checkpoints": synced_ckpts,
                "launcher_rc": rc,
                "probe_log": probe_log_clean,
            }
            write_sanitized_json(out_dir / f"launcher_meta_pilot_v2_{action_tag}.json", meta_out)
    except RuntimeError as exc:
        print(f"[CLI-V2] {exc}", flush=True)
        return 2

    return rc


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 15 Colab BF16 Launcher (Pilot v1 + M3B.1d Q7 + Pilot v2)")
    ap.add_argument("--mode", type=str, default="pilot_v1", choices=["pilot_v1", "m3b_1d_q7", "pilot_v2"])
    ap.add_argument("--gpu-target", type=str, default="both", choices=["l4", "a100", "both", "bf16"])
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--config", type=str, default="research/stage14_open_signal/configs/stage15_pilot_v2.json")
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_stage15_pilot")
    ap.add_argument("--bf16-rounds", type=int, default=4)
    ap.add_argument("--a100-rounds", type=int, default=10)
    ap.add_argument("--sleep-between-rounds-s", type=float, default=60.0)
    ap.add_argument("--max-wall-s", type=float, default=10000.0)
    ap.add_argument("--candidate-batch-size", type=int, default=8)
    ap.add_argument("--force-rebuild-artifacts", action="store_true")
    ap.add_argument("--sub-action", type=str, default="full_pipeline", choices=list(PILOT_V2_SUB_ACTIONS))
    ap.add_argument("--arm", type=str, default=None, choices=["arm_a", "arm_b"])
    ap.add_argument("--target-tokens", type=int, default=None)
    ap.add_argument("--doses", type=str, default=None)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--resume-checkpoint", type=str, default="")
    ap.add_argument("--arm-b-checkpoint", type=str, default="")
    ap.add_argument("--bridge-checkpoint", type=str, default="")
    ap.add_argument("--curve-selection-json", type=str, default="")
    ap.add_argument("--diagnostic-kind", type=str, default="", choices=["", "delay_dependent", "zero_gap_failure"])
    ap.add_argument("--poll-timeout-s", type=float, default=28800.0)
    ap.add_argument("--pilot-max-wall-s", type=float, default=None)
    ap.add_argument("--public-cache-dir", type=str, default="")
    ap.add_argument("--save-every-updates", type=int, default=25)
    ap.add_argument(
        "--use-drive-cache",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Mount Google Drive for persistent HF/checkpoint cache",
    )
    ap.add_argument("--require-drive", action="store_true", help="Fail if Google Drive mount is unavailable")
    ap.add_argument("--reuse-session", type=str, default="", help="Optional existing BF16 session name to reuse")
    args = ap.parse_args(argv)

    if args.mode == "pilot_v2":
        if args.arm is None and args.sub_action in ("train_arm", "eval_curve"):
            args.arm = "arm_a"
        if args.target_tokens is None:
            if args.sub_action == "diagnostic":
                args.target_tokens = 250000
            elif args.sub_action in ("frozen_baseline", "train_arm", "eval_curve", "full_pipeline"):
                args.target_tokens = 750000
        if args.doses is None and args.sub_action != "select_curve":
            args.doses = "250000,500000,750000"

    if args.mode == "pilot_v1":
        return _run_legacy_pilot_v1(args)
    if args.mode == "pilot_v2":
        return _run_pilot_v2(args)
    return _run_m3b_1d_q7(args)


if __name__ == "__main__":
    raise SystemExit(main())
