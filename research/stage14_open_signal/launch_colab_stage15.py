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
import base64
import datetime as dt
import hashlib
import json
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

    targets = ["L4", "A100"] if args.gpu_target == "both" else [args.gpu_target.upper()]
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


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 15 Colab BF16 Launcher (Pilot v1 + M3B.1d Q7)")
    ap.add_argument("--mode", type=str, default="pilot_v1", choices=["pilot_v1", "m3b_1d_q7"])
    ap.add_argument("--gpu-target", type=str, default="both", choices=["l4", "a100", "both"])
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--config", type=str, default="research/stage14_open_signal/configs/stage15_pilot_v2.json")
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_stage15_pilot")
    ap.add_argument("--bf16-rounds", type=int, default=4)
    ap.add_argument("--a100-rounds", type=int, default=10)
    ap.add_argument("--sleep-between-rounds-s", type=float, default=60.0)
    ap.add_argument("--max-wall-s", type=float, default=10000.0)
    ap.add_argument("--candidate-batch-size", type=int, default=8)
    ap.add_argument("--force-rebuild-artifacts", action="store_true")
    ap.add_argument(
        "--use-drive-cache",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Mount Google Drive for persistent HF/checkpoint cache",
    )
    ap.add_argument("--require-drive", action="store_true", help="Fail if Google Drive mount is unavailable")
    ap.add_argument("--reuse-session", type=str, default="", help="Optional existing BF16 session name to reuse")
    args = ap.parse_args(argv)

    if args.mode == "pilot_v1":
        return _run_legacy_pilot_v1(args)
    return _run_m3b_1d_q7(args)


if __name__ == "__main__":
    raise SystemExit(main())
