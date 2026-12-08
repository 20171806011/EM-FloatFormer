"""Zero-Leak Modal BF16 GPU Launcher for EM-FloatFormer Stage 15 Pilot v2 (M3B.2b / M3B.2c).

Policy & Guarantees:
  - Enforces Windows UTF-8 stdout/stderr reconfiguration and UTF-8 subprocess env
    before ``modal.enable_output()`` so Rich console output never fails on CP936/GBK.
  - Zero Windows drive-path literals, zero private directory literals, and zero user
    identifiers (``HYGIENE_HITS == 0``).
  - Strictly provisions ONLY native BF16 GPUs (``A100-40GB``, ``L4``, ``L40S``,
    ``A100-80GB``, ``H100``); strictly forbids ``T4`` or any non-BF16 GPU.
  - Strictly enforces ``60 <= timeout_s <= 86400`` and rejects legacy volumes
    (``stage4-results``, ``stage3d-results``, ``neural-compiler-results``).
  - Bakes pinned Q7 BF16 stack (``torch==2.14.1+cu130``, ``transformers==5.24.0``,
    ``fla-core==0.6.1``, ``flash-linear-attention==0.6.1``, zero ``causal-conv1d``)
    into a cached Modal ``Image`` and runs 3-phase ``DispatchTraceRecorder``
    (``partial_fla_only``, 24 ``linear_attn`` modules) + ``verify_clean_bypass_parity``
    (``clean_bypass_max_abs_diff == 0.0``) before any training or evaluation.
  - Writes live container logs to ``/tmp`` (outside ``/vol_work``) and wraps
    ``_save_m3b_full_checkpoint`` / ``_write_sanitized_json`` for race-free rolling
    ``work_vol.commit()`` + ``finally:`` checkpoint manifest & commit.
  - Enforces pre-GPU billing cap check (``< $27.50`` compute spend via
    ``modal billing summary --json``) and post-run zero lingering container check
    (``modal container list --json``).
"""
from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import gc
import hashlib
import importlib
import importlib.metadata
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import traceback
from pathlib import Path
from typing import Any, Mapping, Sequence

from . import launch_colab_stage15 as _colab_launcher
from .colab_utils import repo_rel_posix, sanitize_for_hygiene, sanitize_log_file
from .launch_colab_stage15 import (
    EXPECTED_STAGE14B_FULL_SHA256,
    _expected_public_asset_filename,
    _extract_v2_checkpoint_token_progress,
    _resolve_latest_v2_checkpoint,
    _resolve_pilot_v2_curve_selection,
    _sha256_file,
)
from .public_datasets import default_external_cache_dir
from .q7_kernel_benchmark import _sanitize_text_and_emails, write_sanitized_json

MODAL_SUB_ACTIONS: tuple[str, ...] = (
    "sync_assets",
    "frozen_baseline",
    "train_arm",
    "eval_curve",
    "select_curve",
    "eval_qual",
    "train_bridge",
    "eval_qual_bridge",
    "diagnostic",
)
MODAL_ARM_SCOPED_SUB_ACTIONS: tuple[str, ...] = ("train_arm", "eval_curve", "eval_qual")
MODAL_CKPT_PRODUCING_SUB_ACTIONS: tuple[str, ...] = ("train_arm", "train_bridge", "diagnostic")

ALLOWED_MODAL_BF16_GPUS: tuple[str, ...] = (
    "A100-40GB",
    "L4",
    "L40S",
    "A100-80GB",
    "H100",
)
LEGACY_FORBIDDEN_VOLUMES: frozenset[str] = frozenset(
    {
        "stage4-results",
        "stage3d-results",
        "neural-compiler-results",
    }
)

DEFAULT_WORK_VOLUME = "stage15-open-signal-work"
DEFAULT_HF_VOLUME = "qwen3-model-cache"
DEFAULT_APP_NAME = "em-floatformer-stage15-pilot-v2"
DEFAULT_BILLING_CAP_USD = 27.50
MIN_TIMEOUT_S = 60
MAX_TIMEOUT_S = 86400

MODAL_REMOTE_CODE_ROOT = "/root/work"
MODAL_REMOTE_HF_ROOT = "/vol_hf"
MODAL_REMOTE_WORK_ROOT = "/vol_work"
MODAL_REMOTE_OUT_DIR = "/vol_work/results_stage15"
MODAL_REMOTE_CKPT_DIR = "/vol_work/checkpoints/stage15_pilot_v2"
MODAL_REMOTE_INPUTS_DIR = "/vol_work/inputs"
MODAL_REMOTE_SHARED_DIR = "/vol_work/shared_artifacts"
MODAL_REMOTE_PUB_DIR = "/vol_work/public_datasets"
MODAL_REMOTE_META_DIR = "/vol_work/meta"

MODAL_IMAGE_IGNORE_PATTERNS: tuple[str, ...] = (
    "__pycache__",
    "__pycache__/**",
    ".pytest_cache",
    ".pytest_cache/**",
    "results_stage*",
    "results_stage*/**",
    "*.pyc",
    "*.pyo",
    "*.pt",
    "*.pth",
    "*.ckpt",
    "*.log",
)

EXPECTED_STACK_PINS: dict[str, str] = {
    "torch": "2.14.1+cu130",
    "cuda": "13.0",
    "transformers": "5.24.0",
    "fla_core": "0.6.1",
    "flash_linear_attention": "0.6.1",
}


def _configure_windows_utf8() -> None:
    """Reconfigure stdout/stderr to UTF-8 (errors='replace') for Rich/Modal output."""
    os.environ["PYTHONUTF8"] = "1"
    os.environ["PYTHONIOENCODING"] = "utf-8"
    os.environ["PYTHONUNBUFFERED"] = "1"
    for stream in (sys.stdout, sys.stderr):
        if stream is not None and hasattr(stream, "reconfigure"):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except Exception:
                pass


def _modal_subprocess_env() -> dict[str, str]:
    """Return subprocess environment enforcing UTF-8 and unbuffered IO."""
    env = dict(os.environ)
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUNBUFFERED"] = "1"
    return env


def resolve_modal_exe() -> str:
    """Dynamically locate the ``modal`` CLI executable without hardcoded drive paths."""
    found = shutil.which("modal")
    if found:
        return found
    env_bin = os.environ.get("MODAL_CLI_BIN", "").strip()
    if env_bin:
        return env_bin
    exe_dir = Path(sys.executable).resolve().parent
    for cand in (
        exe_dir / ("modal.exe" if os.name == "nt" else "modal"),
        exe_dir / "Scripts" / "modal.exe",
        exe_dir / "Scripts" / "modal",
    ):
        if cand.is_file():
            return str(cand)
    return "modal"


def _import_modal() -> Any:
    return importlib.import_module("modal")


def _validate_gpu_choice(gpu: str) -> str:
    g = str(gpu).strip()
    if g not in ALLOWED_MODAL_BF16_GPUS or "T4" in g.upper():
        raise ValueError(
            f"Unsupported or non-BF16 Modal GPU {gpu!r}; allowed BF16 GPUs: {ALLOWED_MODAL_BF16_GPUS}"
        )
    return g


def _validate_timeout_s(timeout_s: int) -> int:
    t = int(timeout_s)
    if t < MIN_TIMEOUT_S or t > MAX_TIMEOUT_S:
        raise ValueError(f"--timeout-s must satisfy {MIN_TIMEOUT_S} <= timeout_s <= {MAX_TIMEOUT_S}, got {t}")
    return t


def _validate_volume_names(work_volume: str, hf_volume: str) -> tuple[str, str]:
    wv = str(work_volume).strip()
    hv = str(hf_volume).strip()
    if not wv or not hv:
        raise ValueError("Volume names must be non-empty")
    if wv in LEGACY_FORBIDDEN_VOLUMES:
        raise ValueError(f"Refusing legacy volume for --work-volume: {wv!r}")
    if hv in LEGACY_FORBIDDEN_VOLUMES:
        raise ValueError(f"Refusing legacy volume for --hf-volume: {hv!r}")
    if wv == hv:
        raise ValueError(f"--work-volume and --hf-volume must be distinct, got {wv!r}")
    return wv, hv


def _parse_doses_arg(doses: str | Sequence[int] | None) -> list[int]:
    if doses is None:
        return []
    if isinstance(doses, str):
        return sorted({int(p.strip()) for p in doses.split(",") if p.strip()})
    return sorted({int(d) for d in doses})


def _modal_action_tag(
    sub_action: str,
    *,
    arm: str = "",
    target_tokens: int | None = None,
    doses: str | Sequence[int] | None = None,
    gpu: str = "",
) -> str:
    """Build collision-free dose/token/arm/gpu-scoped action tag for logs and metadata JSONs."""
    sa = str(sub_action).strip()
    arm_s = str(arm).strip()
    if sa in ("sync_assets", "select_curve"):
        return sa
    if sa == "frozen_baseline":
        g_norm = re.sub(r"[^a-z0-9]+", "_", str(gpu).strip().lower()).strip("_")
        return f"frozen_baseline_{g_norm}" if g_norm else "frozen_baseline"
    if sa == "train_arm":
        tok_part = f"_tok{int(target_tokens)}" if target_tokens is not None else ""
        return f"train_arm_{arm_s}{tok_part}"
    if sa == "eval_curve":
        d_list = _parse_doses_arg(doses)
        d_part = f"_d{'_'.join(str(d) for d in d_list)}" if d_list else ""
        return f"eval_curve_{arm_s}{d_part}"
    if sa == "eval_qual":
        tok_part = f"_tok{int(target_tokens)}" if target_tokens is not None else ""
        return f"eval_qual_{arm_s}{tok_part}"
    tok_part = f"_tok{int(target_tokens)}" if target_tokens is not None else ""
    return f"{sa}{tok_part}"


def _build_modal_stage15_argv(
    *,
    sub_action: str,
    cfg_remote_path: str,
    arm: str,
    target_tokens: int | None,
    doses: str | None,
    pilot_max_wall_s: float | None,
    save_every_updates: int,
    resume_remote_path: str | None = None,
    arm_b_remote_path: str | None = None,
    bridge_remote_path: str | None = None,
    diagnostic_kind: str = "",
    curve_selection_remote_path: str | None = None,
    frozen_baseline_remote_path: str | None = None,
    output_json_remote_path: str | None = None,
) -> list[str]:
    max_wall_str = (
        "none" if (pilot_max_wall_s is None or float(pilot_max_wall_s) <= 0.0) else str(float(pilot_max_wall_s))
    )
    shared_init_remote = f"{MODAL_REMOTE_SHARED_DIR}/stage15_pilot_v2_shared_init.pt"
    pilot_stream_remote = f"{MODAL_REMOTE_SHARED_DIR}/m3b_pretokenized_stream_manifest.pt"
    bridge_stream_remote = f"{MODAL_REMOTE_SHARED_DIR}/m3b_bridge_pretokenized_stream.pt"
    s14b_remote = f"{MODAL_REMOTE_INPUTS_DIR}/stage14b_full_final.pt"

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
    if sub_action not in mode_map:
        raise ValueError(f"sub_action={sub_action!r} does not map to a stage15_train CLI mode")

    argv = [
        "--mode", mode_map[sub_action],
        "--config", cfg_remote_path,
        "--stage14b-checkpoint", s14b_remote,
        "--output-dir", MODAL_REMOTE_OUT_DIR,
        "--checkpoint-dir", MODAL_REMOTE_CKPT_DIR,
        "--max-wall-s", max_wall_str,
    ]
    if sub_action in ("train_arm", "eval_curve", "eval_qual"):
        argv.extend(["--arm", str(arm)])
    if sub_action in ("train_arm", "eval_qual", "train_bridge", "eval_qual_bridge", "diagnostic"):
        if target_tokens is None:
            raise ValueError(f"target_tokens is required for sub_action={sub_action!r}")
        argv.extend(["--target-tokens", str(int(target_tokens))])
    if sub_action == "eval_curve":
        argv.extend(["--doses", str(doses or "250000,500000,750000")])
        if frozen_baseline_remote_path:
            argv.extend(["--frozen-baseline-json", frozen_baseline_remote_path])
    if sub_action in ("train_arm", "train_bridge"):
        argv.extend(["--save-every-updates", str(int(save_every_updates))])
        argv.extend(["--public-cache-dir", MODAL_REMOTE_PUB_DIR])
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
        argv.extend(["--public-cache-dir", MODAL_REMOTE_PUB_DIR])
        argv.extend(["--diagnostic-kind", diagnostic_kind])
        if curve_selection_remote_path:
            argv.extend(["--curve-selection-json", curve_selection_remote_path])
    if output_json_remote_path and sub_action in (
        "frozen_baseline",
        "train_arm",
        "select_curve",
        "eval_qual",
        "train_bridge",
        "eval_qual_bridge",
        "diagnostic",
    ):
        argv.extend(["--output-json", output_json_remote_path])
    return argv


def _build_modal_image(repo_root: Path, *, modal_mod: Any = None) -> Any:
    """Build cached Modal Debian 3.13 + PyTorch cu130 + Transformers 5.24.0 + FLA 0.6.1 Image."""
    m = modal_mod if modal_mod is not None else _import_modal()
    rr = Path(repo_root).resolve()
    s14_dir = rr / "research" / "stage14_open_signal"
    s10_common_dir = rr / "research" / "stage10" / "common"
    ignore_list = list(MODAL_IMAGE_IGNORE_PATTERNS)

    return (
        m.Image.debian_slim(python_version="3.13")
        .apt_install("gcc", "libc6-dev")
        .pip_install("torch==2.14.1+cu130", index_url="https://download.pytorch.org/whl/cu130")
        .pip_install(
            "transformers==5.24.0",
            "accelerate>=1.1.0",
            "safetensors>=0.8.0",
            "peft>=0.14.0",
            "scipy",
            "matplotlib",
            "einops>=0.8.0",
        )
        .pip_install(
            "fla-core==0.6.1",
            "flash-linear-attention==0.6.1",
            extra_options="--only-binary :all: --no-deps",
        )
        .env(
            {
                "HF_HOME": MODAL_REMOTE_HF_ROOT,
                "HF_HUB_CACHE": f"{MODAL_REMOTE_HF_ROOT}/hub",
                "STAGE14_PUBLIC_CACHE_DIR": MODAL_REMOTE_WORK_ROOT,
                "TOKENIZERS_PARALLELISM": "false",
                "PYTORCH_CUDA_ALLOC_CONF": "expandable_segments:True",
                "PYTHONPATH": MODAL_REMOTE_CODE_ROOT,
                "PYTHONUTF8": "1",
                "PYTHONIOENCODING": "utf-8",
            }
        )
        .add_local_dir(
            s14_dir,
            f"{MODAL_REMOTE_CODE_ROOT}/research/stage14_open_signal",
            copy=False,
            ignore=ignore_list,
        )
        .add_local_dir(
            s10_common_dir,
            f"{MODAL_REMOTE_CODE_ROOT}/research/stage10/common",
            copy=False,
            ignore=ignore_list,
        )
    )


def _build_sync_image(repo_root: Path, *, modal_mod: Any = None) -> Any:
    """Lightweight CPU image matching host Python major.minor for sync_assets."""
    m = modal_mod if modal_mod is not None else _import_modal()
    py_ver = f"{sys.version_info.major}.{sys.version_info.minor}"
    return m.Image.debian_slim(python_version=py_ver).env(
        {"PYTHONUTF8": "1", "PYTHONIOENCODING": "utf-8"}
    )


def _run_modal_cli_json(
    modal_exe: str,
    args: Sequence[str],
    *,
    timeout_s: int = 60,
) -> Any:
    cp = subprocess.run(
        [modal_exe, *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=_modal_subprocess_env(),
        timeout=timeout_s,
        check=False,
    )
    if cp.returncode != 0:
        raise RuntimeError(
            f"modal {' '.join(args)} failed (rc={cp.returncode}): {(cp.stderr or cp.stdout or '').strip()}"
        )
    raw = (cp.stdout or "").strip()
    if not raw:
        raise RuntimeError(f"modal {' '.join(args)} returned empty output")
    return json.loads(raw)


def _parse_modal_billing_summary(data: Mapping[str, Any]) -> dict[str, Any]:
    """Compute non-storage compute spend from ``modal billing summary --json``."""
    metered_cost = float(data.get("metered_cost", 0.0) or 0.0)
    billed_cost = float(data.get("billed_cost", 0.0) or 0.0)
    breakdown = data.get("metered_cost_breakdown") or {}
    adjustments = data.get("adjustments") or {}
    volumes_cost = float(breakdown.get("volumes", 0.0) or 0.0)
    free_storage = float(adjustments.get("free_storage", 0.0) or 0.0)
    if "volumes" in breakdown:
        compute_spend_usd = max(0.0, metered_cost - volumes_cost)
    else:
        compute_spend_usd = max(0.0, metered_cost + free_storage)
    return {
        "metered_cost_usd": round(metered_cost, 6),
        "volumes_cost_usd": round(volumes_cost, 6),
        "free_storage_usd": round(free_storage, 6),
        "billed_cost_usd": round(billed_cost, 6),
        "compute_spend_usd": round(compute_spend_usd, 6),
    }


def _check_modal_billing_guardrail(
    modal_exe: str,
    *,
    cap_usd: float = DEFAULT_BILLING_CAP_USD,
) -> dict[str, Any]:
    raw_data = _run_modal_cli_json(modal_exe, ["billing", "summary", "--json"], timeout_s=60)
    parsed = _parse_modal_billing_summary(raw_data)
    parsed["cap_usd"] = float(cap_usd)
    parsed["within_cap"] = bool(
        parsed["compute_spend_usd"] < float(cap_usd)
        and parsed["billed_cost_usd"] < float(cap_usd)
    )
    if not parsed["within_cap"]:
        raise RuntimeError(
            f"Modal spend exceeded cap: compute_spend=${parsed['compute_spend_usd']:.4f}, "
            f"billed_cost=${parsed['billed_cost_usd']:.4f} >= cap ${float(cap_usd):.2f}. "
            "Pause Modal execution and probe Colab BF16 or escalate."
        )
    return parsed


def _check_zero_lingering_containers(
    modal_exe: str,
    *,
    app_name: str = "",
) -> dict[str, Any]:
    containers = _run_modal_cli_json(modal_exe, ["container", "list", "--json"], timeout_s=60)
    if not isinstance(containers, list):
        raise RuntimeError(f"Unexpected modal container list --json payload: {type(containers).__name__}")
    apps = _run_modal_cli_json(modal_exe, ["app", "list", "--json"], timeout_s=60)
    if not isinstance(apps, list):
        raise RuntimeError(f"Unexpected modal app list --json payload: {type(apps).__name__}")

    running_apps = [
        a
        for a in apps
        if isinstance(a, Mapping)
        and (
            str(a.get("state", "")).lower() not in ("", "stopped")
            or int(a.get("tasks", 0) or 0) > 0
        )
        and (
            not app_name
            or str(a.get("description") or a.get("Description") or a.get("name") or "") == app_name
        )
    ]
    return {
        "lingering_containers": len(containers),
        "containers": containers,
        "lingering_apps": len(running_apps),
        "running_apps": running_apps,
        "clean": bool(len(containers) == 0 and len(running_apps) == 0),
    }


def _verify_pilot_v2_local_artifacts(**kwargs: Any) -> dict[str, Any]:
    """Delegate to launch_colab_stage15._verify_pilot_v2_local_artifacts with synced SHA constant."""
    prev_sha = _colab_launcher.EXPECTED_STAGE14B_FULL_SHA256
    _colab_launcher.EXPECTED_STAGE14B_FULL_SHA256 = EXPECTED_STAGE14B_FULL_SHA256
    try:
        return _colab_launcher._verify_pilot_v2_local_artifacts(**kwargs)
    finally:
        _colab_launcher.EXPECTED_STAGE14B_FULL_SHA256 = prev_sha


def _collect_locked_assets_spec(
    *,
    repo: Path,
    cfg: Mapping[str, Any],
    ext_cache: Path,
    public_cache_dir_override: str = "",
) -> list[dict[str, Any]]:
    """Verify and enumerate all 38 locked external artifacts (4 core + 34 public IQ)."""
    ext_v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    ext_pub_dir = (
        Path(public_cache_dir_override).resolve()
        if str(public_cache_dir_override).strip()
        else (ext_cache / "public_datasets")
    )
    pre = cfg.get("pretrain_artifacts", {})
    specs: list[dict[str, Any]] = []

    s14b_p = ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    if not s14b_p.is_file():
        raise FileNotFoundError(f"Missing external Stage 14B checkpoint: {s14b_p.name}")
    s14b_sha = _sha256_file(s14b_p)
    if s14b_sha != EXPECTED_STAGE14B_FULL_SHA256:
        raise RuntimeError(f"Stage 14B checkpoint SHA-256 mismatch: {s14b_sha} != {EXPECTED_STAGE14B_FULL_SHA256}")
    specs.append(
        {
            "key": "stage14b_full_final",
            "local_path": s14b_p,
            "remote_rel": "inputs/stage14b_full_final.pt",
            "sha256": s14b_sha,
            "size_bytes": int(s14b_p.stat().st_size),
        }
    )

    for cfg_key, default_fname, remote_dir in (
        ("shared_lora_init", "stage15_pilot_v2_shared_init.pt", "shared_artifacts"),
        ("pilot_stream_manifest", "m3b_pretokenized_stream_manifest.pt", "shared_artifacts"),
        ("bridge_stream_manifest", "m3b_bridge_pretokenized_stream.pt", "shared_artifacts"),
    ):
        entry = pre.get(cfg_key, {})
        fname = str(entry.get("filename", default_fname))
        lp = ext_v2_dir / fname
        if not lp.is_file():
            raise FileNotFoundError(f"Missing external artifact {fname}")
        act_sha = _sha256_file(lp)
        exp_sha = str(entry.get("file_sha256", ""))
        if exp_sha and act_sha != exp_sha:
            raise RuntimeError(f"{cfg_key} SHA-256 mismatch: {act_sha} != {exp_sha}")
        specs.append(
            {
                "key": cfg_key,
                "local_path": lp,
                "remote_rel": f"{remote_dir}/{fname}",
                "sha256": act_sha,
                "size_bytes": int(lp.stat().st_size),
            }
        )

    if not ext_pub_dir.is_dir():
        raise FileNotFoundError(f"Missing public_datasets cache directory: {ext_pub_dir.name}")
    manifests_rep_p = repo / str(
        pre.get("manifests_report", "research/stage14_open_signal/results_stage15/m3b_pretrain_manifests.json")
    )
    expected_asset_shas: dict[str, str] = {}
    if manifests_rep_p.is_file():
        try:
            m_rep = json.loads(manifests_rep_p.read_text(encoding="utf-8"))
            for rec in m_rep.get("prefetch_iq_audit", {}).get("assets", []):
                if rec.get("asset_id") and rec.get("sha256"):
                    expected_asset_shas[str(rec["asset_id"])] = str(rec["sha256"])
        except Exception:
            expected_asset_shas = {}

    for aid in cfg.get("training", {}).get("real_iq_train_assets", []):
        aid_s = str(aid)
        fname = _expected_public_asset_filename(aid_s)
        ap = ext_pub_dir / fname
        if not ap.is_file():
            raise FileNotFoundError(f"Missing public_datasets asset {fname} for {aid_s}")
        act_sha = _sha256_file(ap)
        if aid_s in expected_asset_shas and act_sha != expected_asset_shas[aid_s]:
            raise RuntimeError(f"Public IQ asset {fname} SHA-256 mismatch: {act_sha} != {expected_asset_shas[aid_s]}")
        specs.append(
            {
                "key": aid_s,
                "local_path": ap,
                "remote_rel": f"public_datasets/{fname}",
                "sha256": act_sha,
                "size_bytes": int(ap.stat().st_size),
            }
        )
    return specs


def _volume_listdir_map(vol: Any, remote_dir: str = "/", *, recursive: bool = True) -> dict[str, int]:
    """Return {normalized_rel_path: size_bytes} for regular files on a Modal Volume."""
    out: dict[str, int] = {}
    try:
        entries = vol.listdir(remote_dir, recursive=recursive)
    except Exception:
        return out
    for entry in entries:
        e_type = getattr(entry, "type", None)
        e_type_val = getattr(e_type, "value", e_type)
        # FileEntryType.FILE == 1; allow objects without type if size >= 0 and not trailing slash
        if e_type is not None and e_type_val not in (1, "FILE", "file"):
            continue
        rel = str(getattr(entry, "path", "")).lstrip("/")
        if rel:
            out[rel] = int(getattr(entry, "size", 0))
    return out


def _read_volume_json_if_exists(vol: Any, remote_path: str) -> dict[str, Any] | None:
    try:
        chunks = list(vol.read_file(remote_path))
        if not chunks:
            return None
        return json.loads(b"".join(chunks).decode("utf-8"))
    except Exception:
        return None


def _verify_remote_assets_impl(
    expected_entries: Sequence[Mapping[str, Any]],
    *,
    work_vol: Any = None,
    work_root: Path | None = None,
) -> dict[str, Any]:
    """Container-side pure-stdlib SHA-256 verification of all staged assets on /vol_work."""
    w_root = work_root if work_root is not None else Path(MODAL_REMOTE_WORK_ROOT)
    if work_vol is not None:
        work_vol.reload()

    verified_records: list[dict[str, Any]] = []
    for entry in expected_entries:
        rel = str(entry["remote_rel"]).lstrip("/")
        exp_sha = str(entry["sha256"])
        exp_size = int(entry["size_bytes"])
        p = w_root / rel
        if not p.is_file():
            raise FileNotFoundError(f"Remote asset missing on volume: {rel}")
        act_size = int(p.stat().st_size)
        if act_size != exp_size:
            raise RuntimeError(f"Remote asset size mismatch for {rel}: {act_size} != {exp_size}")
        h = hashlib.sha256()
        with p.open("rb") as rf:
            while True:
                chunk = rf.read(8 * 1024 * 1024)
                if not chunk:
                    break
                h.update(chunk)
        act_sha = h.hexdigest()
        if act_sha != exp_sha:
            raise RuntimeError(f"Remote asset SHA-256 mismatch for {rel}: {act_sha} != {exp_sha}")
        verified_records.append(
            {
                "key": str(entry.get("key", rel)),
                "remote_rel": rel,
                "size_bytes": act_size,
                "sha256": act_sha,
            }
        )

    manifest = {
        "schema": "stage15_modal_assets_manifest_v1",
        "verified_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "total_files": len(verified_records),
        "total_bytes": sum(int(r["size_bytes"]) for r in verified_records),
        "assets": verified_records,
    }
    meta_dir = w_root / "meta"
    meta_dir.mkdir(parents=True, exist_ok=True)
    manifest_p = meta_dir / "assets_manifest.json"
    tmp_p = meta_dir / "assets_manifest.json.tmp"
    tmp_p.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    tmp_p.replace(manifest_p)
    if work_vol is not None:
        work_vol.commit()
    return manifest


def _make_modal_verify_assets_callable(
    work_vol_name: str,
    work_remote_root: str = MODAL_REMOTE_WORK_ROOT,
) -> Any:
    """Build a 100% self-contained pure-stdlib remote callable for sync_assets.

    Captures only plain ``str`` values and imports only stdlib + ``modal`` inside the
    function body so ``cloudpickle`` emits zero ``research.*`` module references under
    both ``python -m ...`` and module import.
    """
    vol_name_str = str(work_vol_name)
    root_str = str(work_remote_root)

    def _modal_verify_assets_entry(entries: list[dict[str, Any]]) -> dict[str, Any]:
        import datetime as dt
        import hashlib
        import importlib
        import json
        from pathlib import Path

        modal_mod = importlib.import_module("modal")
        work_vol = modal_mod.Volume.from_name(vol_name_str, create_if_missing=False)
        work_vol.reload()

        w_root = Path(root_str)
        verified_records: list[dict[str, Any]] = []
        for entry in entries:
            rel = str(entry["remote_rel"]).lstrip("/")
            exp_sha = str(entry["sha256"])
            exp_size = int(entry["size_bytes"])
            p = w_root / rel
            if not p.is_file():
                raise FileNotFoundError(f"Remote asset missing on volume: {rel}")
            act_size = int(p.stat().st_size)
            if act_size != exp_size:
                raise RuntimeError(f"Remote asset size mismatch for {rel}: {act_size} != {exp_size}")
            h = hashlib.sha256()
            with p.open("rb") as rf:
                while True:
                    chunk = rf.read(8 * 1024 * 1024)
                    if not chunk:
                        break
                    h.update(chunk)
            act_sha = h.hexdigest()
            if act_sha != exp_sha:
                raise RuntimeError(f"Remote asset SHA-256 mismatch for {rel}: {act_sha} != {exp_sha}")
            verified_records.append(
                {
                    "key": str(entry.get("key", rel)),
                    "remote_rel": rel,
                    "size_bytes": act_size,
                    "sha256": act_sha,
                }
            )

        manifest = {
            "schema": "stage15_modal_assets_manifest_v1",
            "verified_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "total_files": len(verified_records),
            "total_bytes": sum(int(r["size_bytes"]) for r in verified_records),
            "assets": verified_records,
        }
        meta_dir = w_root / "meta"
        meta_dir.mkdir(parents=True, exist_ok=True)
        manifest_p = meta_dir / "assets_manifest.json"
        tmp_p = meta_dir / "assets_manifest.json.tmp"
        tmp_p.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        tmp_p.replace(manifest_p)
        work_vol.commit()
        return manifest

    return _modal_verify_assets_entry


def _sync_assets_to_volume(
    *,
    work_vol: Any,
    asset_specs: Sequence[Mapping[str, Any]],
    force: bool = False,
    remote_verify_fn: Any = None,
) -> dict[str, Any]:
    """Idempotently upload missing/mismatched assets to Modal Volume and verify remote SHA-256s."""
    remote_sizes = _volume_listdir_map(work_vol, "/", recursive=True)
    existing_manifest = _read_volume_json_if_exists(work_vol, "meta/assets_manifest.json")
    manifest_shas: dict[str, str] = {}
    if isinstance(existing_manifest, Mapping):
        for rec in existing_manifest.get("assets", []):
            if rec.get("remote_rel") and rec.get("sha256"):
                manifest_shas[str(rec["remote_rel"]).lstrip("/")] = str(rec["sha256"])

    to_upload: list[Mapping[str, Any]] = []
    skipped: list[str] = []
    for spec in asset_specs:
        rel = str(spec["remote_rel"]).lstrip("/")
        exp_sha = str(spec["sha256"])
        exp_size = int(spec["size_bytes"])
        if (
            not force
            and remote_sizes.get(rel) == exp_size
            and manifest_shas.get(rel) == exp_sha
        ):
            skipped.append(rel)
        else:
            to_upload.append(spec)

    uploaded: list[str] = []
    if to_upload:
        with work_vol.batch_upload(force=True) as batch:
            for spec in to_upload:
                batch.put_file(str(spec["local_path"]), str(spec["remote_rel"]).lstrip("/"))
                uploaded.append(str(spec["remote_rel"]).lstrip("/"))

    verify_payload = [
        {
            "key": str(s["key"]),
            "remote_rel": str(s["remote_rel"]).lstrip("/"),
            "sha256": str(s["sha256"]),
            "size_bytes": int(s["size_bytes"]),
        }
        for s in asset_specs
    ]
    verified_manifest: dict[str, Any] | None = existing_manifest if isinstance(existing_manifest, dict) else None
    need_remote_verify = bool(uploaded or force or verified_manifest is None or len(manifest_shas) < len(asset_specs))
    if need_remote_verify and remote_verify_fn is not None:
        verified_manifest = remote_verify_fn(verify_payload)

    return {
        "total_assets": len(asset_specs),
        "uploaded_count": len(uploaded),
        "skipped_count": len(skipped),
        "uploaded": uploaded,
        "remote_verified": bool(not need_remote_verify or verified_manifest is not None),
        "assets_manifest": verified_manifest,
    }


def _download_volume_file_atomic(vol: Any, remote_rel: str, local_dest: Path) -> None:
    local_dest.parent.mkdir(parents=True, exist_ok=True)
    tmp_p = local_dest.with_name(f"{local_dest.name}.tmp")
    with tmp_p.open("wb") as wf:
        vol.read_file_into_fileobj(remote_rel.lstrip("/"), wf)
    tmp_p.replace(local_dest)


def _read_volume_bytes_sha256(vol: Any, remote_path: str) -> str | None:
    try:
        h = hashlib.sha256()
        saw_chunk = False
        for chunk in vol.read_file(remote_path.lstrip("/")):
            saw_chunk = True
            h.update(chunk)
        return h.hexdigest() if saw_chunk else None
    except Exception:
        return None


def _is_valid_torch_checkpoint(p: Path) -> bool:
    if not p.is_file() or p.stat().st_size <= 0:
        return False
    try:
        import torch

        payload = torch.load(p, map_location="cpu", weights_only=False)
        return isinstance(payload, Mapping)
    except Exception:
        return False


def _pull_newer_volume_resume_checkpoints(
    *,
    work_vol: Any,
    ext_v2_dir: Path,
    arm_tag: str,
    seed: int,
) -> list[str]:
    """Pull matching resume checkpoints from Volume into ext_v2_dir only when missing, corrupt, or strictly newer."""
    ext_v2_dir.mkdir(parents=True, exist_ok=True)
    remote_ckpts = _volume_listdir_map(work_vol, "checkpoints/stage15_pilot_v2", recursive=False)
    prefix = f"stage15_m3b_{arm_tag}_s{seed}_"
    pulled: list[str] = []
    for rel, _r_size in sorted(remote_ckpts.items()):
        fname = Path(rel).name
        if not (fname.startswith(prefix) and fname.endswith(".pt")):
            continue
        local_p = ext_v2_dir / fname
        tmp_p = ext_v2_dir / f".pull_{fname}.tmp"
        try:
            _download_volume_file_atomic(work_vol, rel, tmp_p)
            if not tmp_p.is_file() or tmp_p.stat().st_size <= 0:
                continue
            if not local_p.is_file() or local_p.stat().st_size <= 0:
                tmp_p.replace(local_p)
                pulled.append(fname)
                continue
            if _sha256_file(tmp_p) == _sha256_file(local_p):
                continue
            vol_tok = _extract_v2_checkpoint_token_progress(tmp_p)
            local_tok = _extract_v2_checkpoint_token_progress(local_p)
            if vol_tok > local_tok:
                tmp_p.replace(local_p)
                pulled.append(fname)
            elif vol_tok == local_tok and (not _is_valid_torch_checkpoint(local_p)) and _is_valid_torch_checkpoint(tmp_p):
                tmp_p.replace(local_p)
                pulled.append(fname)
        finally:
            if tmp_p.exists():
                try:
                    tmp_p.unlink()
                except Exception:
                    pass
    return pulled


def _sync_local_state_to_volume(
    *,
    work_vol: Any,
    out_dir: Path,
    sub_action: str,
    stage_ckpts: Sequence[Path],
    curve_sel_local: Path | None,
    extra_state_files: Sequence[str] = (),
) -> dict[str, Any]:
    """Upload missing/changed checkpoints and state JSONs to Volume and persist SHA-256 manifest."""
    remote_all = _volume_listdir_map(work_vol, "/", recursive=True)
    raw_ckpt_meta = _read_volume_json_if_exists(work_vol, "meta/staged_ckpts_sha256.json")
    existing_ckpt_meta: dict[str, str] = (
        {str(k): str(v) for k, v in raw_ckpt_meta.items()}
        if isinstance(raw_ckpt_meta, Mapping)
        else {}
    )
    uploads: list[tuple[Path, str]] = []
    staged_ckpt_names: list[str] = []
    ckpt_shas: dict[str, str] = {}

    for ckpt_p in stage_ckpts:
        staged_ckpt_names.append(ckpt_p.name)
        rel = f"checkpoints/stage15_pilot_v2/{ckpt_p.name}"
        c_sha = _sha256_file(ckpt_p)
        ckpt_shas[ckpt_p.name] = c_sha
        c_size = int(ckpt_p.stat().st_size)
        if remote_all.get(rel) == c_size and existing_ckpt_meta.get(ckpt_p.name) == c_sha:
            continue
        uploads.append((ckpt_p, rel))

    state_files: list[str] = []
    if sub_action in ("eval_curve", "eval_qual"):
        state_files.append("m3b_frozen_baseline.json")
    if sub_action in ("eval_qual", "train_bridge", "eval_qual_bridge", "diagnostic"):
        state_files.extend(
            [
                "pilot_v2_curve_selection.json",
                "pilot_v2_opened_panels.json",
                "pilot_v2_qual_report.json",
                "pilot_v2_bridge_qual_report.json",
            ]
        )
    for extra_f in extra_state_files:
        if str(extra_f).strip():
            state_files.append(Path(str(extra_f)).name)

    search_dirs = [out_dir]
    if curve_sel_local is not None and curve_sel_local.parent not in search_dirs:
        search_dirs.append(curve_sel_local.parent)

    seen_state: set[str] = set()
    for fname in state_files:
        if fname in seen_state:
            continue
        cand: Path | None = None
        if fname == "pilot_v2_curve_selection.json" and curve_sel_local is not None and curve_sel_local.is_file():
            cand = curve_sel_local
        else:
            for sd in search_dirs:
                p = sd / fname
                if p.is_file():
                    cand = p
                    break
        if cand is None:
            continue
        seen_state.add(fname)
        rel = f"results_stage15/{fname}"
        local_sha = _sha256_file(cand)
        remote_sha = _read_volume_bytes_sha256(work_vol, rel) if rel in remote_all else None
        if remote_sha != local_sha:
            uploads.append((cand, rel))

    merged_ckpt_meta = {**existing_ckpt_meta, **ckpt_shas}
    need_meta_upload = bool(ckpt_shas and merged_ckpt_meta != existing_ckpt_meta)
    uploaded_paths = [rp for _, rp in uploads]

    if uploads or need_meta_upload:
        with tempfile.TemporaryDirectory() as tmp_meta_dir:
            with work_vol.batch_upload(force=True) as batch:
                for lp, rp in uploads:
                    batch.put_file(str(lp), rp)
                if need_meta_upload:
                    meta_p = Path(tmp_meta_dir) / "staged_ckpts_sha256.json"
                    meta_p.write_text(json.dumps(merged_ckpt_meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
                    batch.put_file(str(meta_p), "meta/staged_ckpts_sha256.json")
                    uploaded_paths.append("meta/staged_ckpts_sha256.json")

    return {
        "uploaded_paths": uploaded_paths,
        "staged_ckpt_names": staged_ckpt_names,
        "staged_ckpt_sha256s": ckpt_shas,
    }


def _sync_outputs_from_volume(
    *,
    work_vol: Any,
    out_dir: Path,
    ext_v2_dir: Path,
    action_tag: str,
    skip_ckpt_sha256s: Mapping[str, str] | None = None,
) -> dict[str, Any]:
    """Download results_stage15/ artifacts and checkpoints/stage15_pilot_v2/*.pt safely."""
    out_dir.mkdir(parents=True, exist_ok=True)
    ext_v2_dir.mkdir(parents=True, exist_ok=True)

    remote_results = _volume_listdir_map(work_vol, "results_stage15", recursive=True)
    downloaded_results: list[str] = []
    allowed_suffixes = {".json", ".md", ".png", ".log"}
    for rel, _sz in sorted(remote_results.items()):
        rel_norm = rel.lstrip("/")
        sub_rel = rel_norm[len("results_stage15/") :] if rel_norm.startswith("results_stage15/") else Path(rel_norm).name
        if not sub_rel or sub_rel.startswith("_tmp_"):
            continue
        dest_p = out_dir / sub_rel
        if dest_p.suffix.lower() not in allowed_suffixes:
            continue
        _download_volume_file_atomic(work_vol, rel_norm, dest_p)
        if dest_p.suffix.lower() in {".json", ".md", ".log"}:
            sanitize_log_file(dest_p)
            raw_txt = dest_p.read_text(encoding="utf-8", errors="replace")
            cleaned_txt = _sanitize_text_and_emails(
                raw_txt,
                preserve_json_escapes=(dest_p.suffix.lower() == ".json"),
            )
            if cleaned_txt != raw_txt:
                dest_p.write_text(cleaned_txt, encoding="utf-8")
        downloaded_results.append(sub_rel)

    manifest_p = out_dir / f"_ckpt_sync_manifest_{action_tag}.json"
    manifest_present = manifest_p.is_file()
    manifest_data: dict[str, Any] = {}
    if manifest_present:
        manifest_data = json.loads(manifest_p.read_text(encoding="utf-8"))

    manifest_entries = {
        str(c["filename"]): str(c["sha256"])
        for c in manifest_data.get("checkpoints", [])
        if c.get("filename") and c.get("sha256")
    }
    remote_ckpts = _volume_listdir_map(work_vol, "checkpoints/stage15_pilot_v2", recursive=False)
    skip_map = dict(skip_ckpt_sha256s or {})

    synced_ckpts: list[dict[str, Any]] = []
    for rel, _sz in sorted(remote_ckpts.items()):
        fname = Path(rel).name
        if not fname.endswith(".pt"):
            continue
        local_dest = ext_v2_dir / fname
        exp_sha = manifest_entries.get(fname) or skip_map.get(fname)
        if exp_sha and local_dest.is_file() and _sha256_file(local_dest) == exp_sha:
            synced_ckpts.append(
                {"filename": fname, "sha256": exp_sha, "verified": True, "skipped_already_local": True}
            )
            continue
        _download_volume_file_atomic(work_vol, rel, local_dest)
        act_sha = _sha256_file(local_dest)
        sha_ok = bool(act_sha == exp_sha) if exp_sha else bool(local_dest.is_file() and local_dest.stat().st_size > 0)
        synced_ckpts.append(
            {"filename": fname, "sha256": act_sha, "verified": sha_ok, "skipped_already_local": False}
        )

    return {
        "downloaded_results": downloaded_results,
        "manifest_present": manifest_present,
        "remote_rc": manifest_data.get("overall_rc"),
        "synced_checkpoints": synced_ckpts,
    }


def _assert_container_gpu_and_stack(
    *,
    out_dir: Path,
    action_tag: str,
) -> dict[str, Any]:
    """Assert native BF16 GPU (SM>=8.0, non-T4), disable TF32, and verify Q7 package pins."""
    import torch

    if not torch.cuda.is_available():
        raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 15 Pilot v2")
    dev_name = str(torch.cuda.get_device_name(0))
    props = torch.cuda.get_device_properties(0)
    bf16_native = (
        bool(torch.cuda.is_bf16_supported(including_emulation=False))
        if "including_emulation" in getattr(torch.cuda.is_bf16_supported, "__code__", type("", (), {"co_varnames": ()})).co_varnames
        else bool(torch.cuda.is_bf16_supported())
    )
    if ("T4" in dev_name.upper()) or (int(props.major) < 8) or (not bf16_native):
        raise RuntimeError(
            f"Qualifying native BF16 GPU (SM>=8.0, non-T4) required; got {dev_name!r} "
            f"(sm={props.major}.{props.minor}, bf16_native={bf16_native})"
        )

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False

    import transformers

    torch_ver = str(torch.__version__)
    cuda_ver = str(getattr(torch.version, "cuda", "") or "")
    tf_ver = str(transformers.__version__)
    fla_core_ver = str(importlib.metadata.version("fla-core"))
    fla_ver = str(importlib.metadata.version("flash-linear-attention"))

    if torch_ver != EXPECTED_STACK_PINS["torch"]:
        raise RuntimeError(f"Expected torch=={EXPECTED_STACK_PINS['torch']}, got {torch_ver}")
    if cuda_ver != EXPECTED_STACK_PINS["cuda"]:
        raise RuntimeError(f"Expected CUDA=={EXPECTED_STACK_PINS['cuda']}, got {cuda_ver}")
    if tf_ver != EXPECTED_STACK_PINS["transformers"]:
        raise RuntimeError(f"Expected transformers=={EXPECTED_STACK_PINS['transformers']}, got {tf_ver}")
    if fla_core_ver != EXPECTED_STACK_PINS["fla_core"]:
        raise RuntimeError(f"Expected fla-core=={EXPECTED_STACK_PINS['fla_core']}, got {fla_core_ver}")
    if fla_ver != EXPECTED_STACK_PINS["flash_linear_attention"]:
        raise RuntimeError(f"Expected flash-linear-attention=={EXPECTED_STACK_PINS['flash_linear_attention']}, got {fla_ver}")

    try:
        importlib.metadata.distribution("causal-conv1d")
    except importlib.metadata.PackageNotFoundError:
        pass
    else:
        raise RuntimeError("causal-conv1d must NOT be installed (expected partial_fla_only stack)")

    wheel_info = {
        "schema": "stage15_modal_wheel_info_v1",
        "gpu_name": dev_name,
        "sm": f"{props.major}.{props.minor}",
        "vram_gb": round(float(props.total_memory) / float(1024**3), 2),
        "bf16_native": bf16_native,
        "tf32_disabled": True,
        "core_stack_pinned": True,
        "stack_versions": {
            "python": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
            "torch": torch_ver,
            "cuda": cuda_ver,
            "transformers": tf_ver,
        },
        "causal_conv1d": {"installed": False, "version": None},
        "flash_linear_attention": {
            "installed": True,
            "version": fla_ver,
            "fla_core_version": fla_core_ver,
        },
    }
    write_sanitized_json(out_dir / f"wheel_install_modal_{action_tag}.json", wheel_info)
    return wheel_info


def _run_container_dispatch_and_bypass_probe(
    *,
    cfg: Mapping[str, Any],
    wheel_info: Mapping[str, Any],
    out_dir: Path,
    sub_action: str,
    action_tag: str,
) -> dict[str, Any]:
    """Run 3-phase DispatchTraceRecorder (partial_fla_only) and verify_clean_bypass_parity."""
    import torch
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration
    import transformers.models.qwen3_5.modeling_qwen3_5 as modeling_qwen3_5

    from research.stage14_open_signal.gated_lora import (
        ConversationSignalSession,
        build_causal_gate_mask,
        inject_gated_lora_qwen35,
        modality_gate_context,
    )
    from research.stage14_open_signal.iq_frontend import TOTAL_PAGE_TOKENS
    from research.stage14_open_signal.q7_kernel_benchmark import DispatchTraceRecorder, evaluate_dispatch_trace
    from research.stage14_open_signal.run_stage14a_qwen_verify import _chunked_vocab_ce_loss
    from research.stage14_open_signal.stage15_train import verify_clean_bypass_parity

    lora_cfg = cfg["lora"]
    device = torch.device("cuda")
    dtype = torch.bfloat16

    probe_tok = AutoTokenizer.from_pretrained(
        str(cfg["model_id"]),
        revision=str(cfg["model_revision"]),
        trust_remote_code=False,
    )
    probe_tok.padding_side = "left"
    if probe_tok.pad_token_id is None:
        probe_tok.pad_token_id = probe_tok.eos_token_id or 0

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
            adapter_revision=f"modal_{action_tag}",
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
    st_tr, _ = build_causal_gate_mask(
        "prefix_latched", batch_size=1, seq_len=tr_seq, signal_token_mask=tr_smask, device=device
    )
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
    if not dispatch_eval["passed"]:
        raise RuntimeError(f"fast_stack dispatch assertion failed: {dispatch_eval}")
    if dispatch_eval["fast_stack_status"] != "partial_fla_only":
        raise RuntimeError(
            f"Expected fast_stack_status=='partial_fla_only', got {dispatch_eval['fast_stack_status']!r}"
        )

    bypass_res = verify_clean_bypass_parity(
        probe_model,
        probe_tok,
        emb_layer,
        device=device,
        embed_dtype=dtype,
        sample_prompt="Modal pre-run clean bypass parity check.",
        gate_mode="prefix_latched",
    )
    if not bypass_res["passed"] or float(bypass_res["clean_bypass_max_abs_diff"]) != 0.0:
        raise RuntimeError(f"Clean bypass parity failed: {bypass_res}")

    assertion_payload = {
        "schema": "stage15_modal_dispatch_assertion_v1",
        "sub_action": sub_action,
        "action_tag": action_tag,
        "dispatch_eval": dispatch_eval,
        "clean_bypass_parity": bypass_res,
        "trace_summary": trace_summary,
    }
    write_sanitized_json(out_dir / f"dispatch_assertion_{action_tag}.json", assertion_payload)

    del (
        ebq_sess,
        probe_model,
        probe_tok,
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
    if torch.cuda.is_available():
        torch.cuda.empty_cache()
    return assertion_payload


class _TeeTextStream(io.TextIOBase):
    def __init__(self, primary: Any, log_fp: Any) -> None:
        self._primary = primary
        self._log_fp = log_fp

    @property
    def encoding(self) -> str:
        return "utf-8"

    def writable(self) -> bool:
        return True

    def write(self, s: str) -> int:
        if self._primary is not None:
            self._primary.write(s)
            self._primary.flush()
        if self._log_fp is not None and not self._log_fp.closed:
            self._log_fp.write(s)
            self._log_fp.flush()
        return len(s)

    def flush(self) -> None:
        if self._primary is not None:
            self._primary.flush()
        if self._log_fp is not None and not self._log_fp.closed:
            self._log_fp.flush()


def _execute_remote_pilot_v2_impl(
    payload: Mapping[str, Any],
    *,
    work_vol: Any = None,
    work_root: Path | None = None,
    code_root: Path | None = None,
    tmp_log_dir: Path | None = None,
    skip_dispatch_probe: bool = False,
) -> dict[str, Any]:
    """Container-side Pilot v2 runner with rolling volume.commit() and /tmp live logging."""
    w_root = work_root if work_root is not None else Path(MODAL_REMOTE_WORK_ROOT)
    c_root = code_root if code_root is not None else Path(MODAL_REMOTE_CODE_ROOT)
    log_dir = tmp_log_dir if tmp_log_dir is not None else Path(tempfile.gettempdir())
    log_dir.mkdir(parents=True, exist_ok=True)

    if str(c_root) not in sys.path:
        sys.path.insert(0, str(c_root))

    os.environ["HF_HOME"] = str(payload.get("hf_home", MODAL_REMOTE_HF_ROOT))
    os.environ["HF_HUB_CACHE"] = f"{os.environ['HF_HOME']}/hub"
    os.environ["STAGE14_PUBLIC_CACHE_DIR"] = str(w_root)
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
    os.environ["PYTHONUTF8"] = "1"
    os.environ["PYTHONIOENCODING"] = "utf-8"

    if work_vol is not None:
        work_vol.reload()

    sub_action = str(payload["sub_action"])
    action_tag = str(payload["action_tag"])
    cfg_path = str(payload["cfg_remote_path"])
    stage15_argv = [str(a) for a in payload["stage15_argv"]]

    out_dir = w_root / "results_stage15"
    ckpt_dir = w_root / "checkpoints" / "stage15_pilot_v2"
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    tmp_log_path = log_dir / f"run_{action_tag}.log"
    remote_log_path = out_dir / f"run_{action_tag}.log"

    import research.stage14_open_signal.stage15_train as s15_mod

    def _copy_tmp_log_and_commit(reason: str, *, log_fp: Any = None) -> None:
        if log_fp is not None and not log_fp.closed:
            log_fp.flush()
        if tmp_log_path.is_file():
            data_bytes = tmp_log_path.read_bytes()
            tmp_copy = out_dir / f"_tmp_run_{action_tag}.log"
            with tmp_copy.open("wb") as wf:
                wf.write(data_bytes)
            tmp_copy.replace(remote_log_path)
        if work_vol is not None:
            try:
                work_vol.commit()
            except Exception as exc:
                print(f"[MODAL-V2-{action_tag}] WARN volume.commit({reason}) failed: {exc!r}", flush=True)

    overall_rc = 1
    with tmp_log_path.open("w", encoding="utf-8", errors="replace") as log_fp:
        tee_out = _TeeTextStream(sys.stdout, log_fp)
        tee_err = _TeeTextStream(sys.stderr, log_fp)
        with contextlib.redirect_stdout(tee_out), contextlib.redirect_stderr(tee_err):
            orig_save_ckpt = s15_mod._save_m3b_full_checkpoint
            orig_write_json = s15_mod._write_sanitized_json
            try:
                print(f"[MODAL-V2-{action_tag}] Starting sub_action={sub_action}", flush=True)
                wheel_info = _assert_container_gpu_and_stack(out_dir=out_dir, action_tag=action_tag)
                _copy_tmp_log_and_commit("wheel_info", log_fp=log_fp)

                for exp_rel, exp_sha in (payload.get("expected_sha256s") or {}).items():
                    if not exp_sha:
                        continue
                    fp = w_root / str(exp_rel).lstrip("/")
                    if not fp.is_file():
                        raise FileNotFoundError(f"Missing expected volume file: {exp_rel}")
                    act_sha = _sha256_file(fp)
                    if act_sha != exp_sha:
                        raise RuntimeError(f"Volume SHA-256 mismatch for {exp_rel}: {act_sha} != {exp_sha}")

                cfg = s15_mod.load_stage15_config(cfg_path)
                if not skip_dispatch_probe:
                    _run_container_dispatch_and_bypass_probe(
                        cfg=cfg,
                        wheel_info=wheel_info,
                        out_dir=out_dir,
                        sub_action=sub_action,
                        action_tag=action_tag,
                    )
                    _copy_tmp_log_and_commit("dispatch_assertion", log_fp=log_fp)

                def _wrapped_save_ckpt(*args: Any, **kwargs: Any) -> Any:
                    res = orig_save_ckpt(*args, **kwargs)
                    _copy_tmp_log_and_commit("checkpoint_saved", log_fp=log_fp)
                    return res

                def _wrapped_write_json(*args: Any, **kwargs: Any) -> Any:
                    res = orig_write_json(*args, **kwargs)
                    _copy_tmp_log_and_commit("json_written", log_fp=log_fp)
                    return res

                s15_mod._save_m3b_full_checkpoint = _wrapped_save_ckpt
                s15_mod._write_sanitized_json = _wrapped_write_json

                print(f"[MODAL-V2-{action_tag}] Invoking stage15_train.main({stage15_argv})", flush=True)
                try:
                    rc_val = s15_mod.main(stage15_argv)
                    overall_rc = int(rc_val) if rc_val is not None else 0
                except SystemExit as se:
                    code = se.code
                    overall_rc = int(code) if isinstance(code, int) else (0 if code is None else 1)
                except TimeoutError as te:
                    print(f"[MODAL-V2-{action_tag}] TimeoutError caught (rc=124): {te}", flush=True)
                    overall_rc = 124
                print(f"[MODAL-V2-{action_tag}] stage15_train exited with rc={overall_rc}", flush=True)
            except Exception as exc:
                overall_rc = 1
                print(f"[MODAL-V2-{action_tag}] ERROR: {exc!r}\n{traceback.format_exc()}", flush=True)
            finally:
                s15_mod._save_m3b_full_checkpoint = orig_save_ckpt
                s15_mod._write_sanitized_json = orig_write_json

                ckpt_entries: list[dict[str, Any]] = []
                for cp in sorted(ckpt_dir.glob("stage15_m3b_*.pt")):
                    if cp.is_file():
                        ckpt_entries.append(
                            {
                                "filename": cp.name,
                                "size_bytes": int(cp.stat().st_size),
                                "sha256": _sha256_file(cp),
                            }
                        )
                meta_dir = w_root / "meta"
                meta_dir.mkdir(parents=True, exist_ok=True)
                staged_meta_p = meta_dir / "staged_ckpts_sha256.json"
                existing_staged: dict[str, str] = {}
                if staged_meta_p.is_file():
                    try:
                        raw_m = json.loads(staged_meta_p.read_text(encoding="utf-8"))
                        if isinstance(raw_m, Mapping):
                            existing_staged = {str(k): str(v) for k, v in raw_m.items()}
                    except Exception:
                        existing_staged = {}
                for ce in ckpt_entries:
                    existing_staged[str(ce["filename"])] = str(ce["sha256"])
                if existing_staged:
                    write_sanitized_json(staged_meta_p, existing_staged)
                manifest = {
                    "schema": "stage15_modal_ckpt_sync_manifest_v1",
                    "action_tag": action_tag,
                    "sub_action": sub_action,
                    "overall_rc": overall_rc,
                    "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                    "checkpoints": ckpt_entries,
                }
                manifest_p = out_dir / f"_ckpt_sync_manifest_{action_tag}.json"
                write_sanitized_json(manifest_p, manifest)
                _copy_tmp_log_and_commit("finally", log_fp=log_fp)

    return {
        "action_tag": action_tag,
        "sub_action": sub_action,
        "overall_rc": overall_rc,
        "manifest": manifest,
    }


def _modal_gpu_entry(run_payload: dict[str, Any]) -> dict[str, Any]:
    """Module-level GPU container entrypoint (resolved via PACKAGE import, zero CodeType)."""
    modal_mod = _import_modal()
    work_vol = modal_mod.Volume.from_name(str(run_payload["work_volume"]), create_if_missing=False)
    return _execute_remote_pilot_v2_impl(run_payload, work_vol=work_vol)


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Stage 15 Pilot v2 Modal BF16 Launcher (M3B.2b / M3B.2c)"
    )
    ap.add_argument("--mode", type=str, default="pilot_v2", choices=["pilot_v2"])
    ap.add_argument("--sub-action", type=str, required=True, choices=list(MODAL_SUB_ACTIONS))
    ap.add_argument("--arm", type=str, default=None, choices=["arm_a", "arm_b"])
    ap.add_argument("--target-tokens", type=int, default=None)
    ap.add_argument("--doses", type=str, default=None)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--resume-checkpoint", type=str, default="")
    ap.add_argument("--arm-b-checkpoint", type=str, default="")
    ap.add_argument("--bridge-checkpoint", type=str, default="")
    ap.add_argument("--curve-selection-json", type=str, default="")
    ap.add_argument("--frozen-baseline-json", type=str, default="")
    ap.add_argument("--output-json", type=str, default="")
    ap.add_argument(
        "--diagnostic-kind",
        type=str,
        default="",
        choices=["", "delay_dependent", "zero_gap_failure"],
    )
    ap.add_argument("--save-every-updates", type=int, default=25)
    ap.add_argument("--pilot-max-wall-s", type=float, default=None)
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--config", type=str, default="research/stage14_open_signal/configs/stage15_pilot_v2.json")
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_stage15")
    ap.add_argument("--public-cache-dir", type=str, default="")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--force-sync-assets", action="store_true")
    ap.add_argument("--sync-outputs-only", action="store_true")
    ap.add_argument("--gpu", type=str, default="A100-40GB", choices=list(ALLOWED_MODAL_BF16_GPUS))
    ap.add_argument("--timeout-s", type=int, default=43200)
    ap.add_argument("--work-volume", type=str, default=DEFAULT_WORK_VOLUME)
    ap.add_argument("--hf-volume", type=str, default=DEFAULT_HF_VOLUME)
    ap.add_argument("--app-name", type=str, default=DEFAULT_APP_NAME)
    ap.add_argument("--billing-cap-usd", type=float, default=DEFAULT_BILLING_CAP_USD)
    ap.add_argument("--skip-billing-check", action="store_true")
    return ap


def parse_and_validate_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    args.gpu = _validate_gpu_choice(args.gpu)
    args.timeout_s = _validate_timeout_s(args.timeout_s)
    args.work_volume, args.hf_volume = _validate_volume_names(args.work_volume, args.hf_volume)

    if args.arm is None and args.sub_action in ("train_arm", "eval_curve"):
        args.arm = "arm_a"
    if args.target_tokens is None:
        if args.sub_action == "diagnostic":
            args.target_tokens = 250_000
        elif args.sub_action in ("frozen_baseline", "train_arm", "eval_curve"):
            args.target_tokens = 750_000
    if args.doses is None and args.sub_action == "eval_curve":
        args.doses = "250000,500000,750000"
    return args


def _run_modal_pilot_v2(args: argparse.Namespace) -> int:
    from .stage15_train import run_m3b_select_curve

    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    cfg_path = Path(args.config)
    if not cfg_path.is_absolute():
        cfg_path = repo / cfg_path
    cfg = json.loads(cfg_path.read_text(encoding="utf-8"))

    sub_action = str(args.sub_action)
    ext_cache = default_external_cache_dir(repo)
    ext_v2_dir = ext_cache / "checkpoints" / "stage15_pilot_v2"
    ext_v2_dir.mkdir(parents=True, exist_ok=True)

    if sub_action == "select_curve":
        if args.dry_run:
            plan = {
                "schema": "stage15_modal_dry_run_v1",
                "sub_action": sub_action,
                "action_tag": "select_curve",
                "local_cpu_only": True,
                "doses": args.doses if args.doses else None,
                "out_dir_rel": repo_rel_posix(out_dir, repo),
            }
            print(sanitize_for_hygiene(json.dumps(plan, indent=2)), flush=True)
            return 0
        if args.sync_outputs_only:
            modal_mod = _import_modal()
            work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)
            _sync_outputs_from_volume(
                work_vol=work_vol,
                out_dir=out_dir,
                ext_v2_dir=ext_v2_dir,
                action_tag="select_curve",
            )
        res = run_m3b_select_curve(
            config_path=cfg_path,
            output_dir=out_dir,
            doses=args.doses if args.doses else None,
        )
        print(f"[MODAL-CLI] select_curve status={res.get('status')} selection={res.get('curve_selection')}", flush=True)
        return 0

    if args.sync_outputs_only:
        modal_mod = _import_modal()
        work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)
        action_tag = _modal_action_tag(
            sub_action,
            arm=str(args.arm or ""),
            target_tokens=args.target_tokens,
            doses=args.doses,
            gpu=args.gpu if sub_action == "frozen_baseline" else "",
        )
        sync_res = _sync_outputs_from_volume(
            work_vol=work_vol,
            out_dir=out_dir,
            ext_v2_dir=ext_v2_dir,
            action_tag=action_tag,
        )
        print(sanitize_for_hygiene(json.dumps({"sync_outputs_only": True, **sync_res}, indent=2)), flush=True)
        return 0

    if sub_action == "diagnostic" and args.diagnostic_kind not in ("delay_dependent", "zero_gap_failure"):
        print(
            "[MODAL-CLI] --diagnostic-kind delay_dependent|zero_gap_failure is required for --sub-action diagnostic",
            flush=True,
        )
        return 2

    if sub_action == "sync_assets":
        try:
            asset_specs = _collect_locked_assets_spec(
                repo=repo,
                cfg=cfg,
                ext_cache=ext_cache,
                public_cache_dir_override=str(args.public_cache_dir or ""),
            )
        except Exception as exc:
            print(f"[MODAL-CLI] Local asset preflight failed: {exc}", flush=True)
            return 2

        if args.dry_run:
            plan = {
                "schema": "stage15_modal_dry_run_v1",
                "sub_action": "sync_assets",
                "action_tag": "sync_assets",
                "work_volume": args.work_volume,
                "hf_volume": args.hf_volume,
                "app_name": args.app_name,
                "total_assets": len(asset_specs),
                "total_bytes": sum(int(s["size_bytes"]) for s in asset_specs),
                "force_sync_assets": bool(args.force_sync_assets),
            }
            print(sanitize_for_hygiene(json.dumps(plan, indent=2)), flush=True)
            return 0

        modal_mod = _import_modal()
        work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)
        app = modal_mod.App(args.app_name)
        sync_image = _build_sync_image(repo, modal_mod=modal_mod)

        modal_verify_fn = app.function(
            image=sync_image,
            timeout=600,
            volumes={MODAL_REMOTE_WORK_ROOT: work_vol},
            serialized=True,
            include_source=False,
            name="_modal_verify_assets_entry",
        )(_make_modal_verify_assets_callable(args.work_volume, MODAL_REMOTE_WORK_ROOT))

        with modal_mod.enable_output():
            with app.run():
                sync_report = _sync_assets_to_volume(
                    work_vol=work_vol,
                    asset_specs=asset_specs,
                    force=bool(args.force_sync_assets),
                    remote_verify_fn=lambda entries: modal_verify_fn.remote(entries),
                )
        write_sanitized_json(out_dir / "modal_sync_assets_report.json", sync_report)
        print(
            f"[MODAL-CLI] sync_assets complete: uploaded={sync_report['uploaded_count']} "
            f"skipped={sync_report['skipped_count']} verified={sync_report['remote_verified']}",
            flush=True,
        )
        return 0

    doses_str = str(args.doses) if args.doses else "250000,500000,750000"
    doses_list = _parse_doses_arg(doses_str)
    seed = int(cfg.get("pilot", {}).get("seed", 15002))

    # If resuming without explicit --resume-checkpoint and not dry-run, pull any newer Volume checkpoints first.
    if args.resume and not str(args.resume_checkpoint).strip() and not args.dry_run:
        try:
            modal_mod = _import_modal()
            _vol_tmp = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)
            r_tag = "bridge" if sub_action == "train_bridge" else str(args.arm or "arm_a")
            _pull_newer_volume_resume_checkpoints(
                work_vol=_vol_tmp,
                ext_v2_dir=ext_v2_dir,
                arm_tag=r_tag,
                seed=seed,
            )
        except Exception as exc:
            print(f"[MODAL-CLI] WARN could not pre-check Volume resume checkpoints: {exc!r}", flush=True)

    try:
        resolved_arm, resolved_target_tokens, curve_sel_local = _resolve_pilot_v2_curve_selection(
            sub_action=sub_action,
            out_dir=out_dir,
            curve_selection_json=str(args.curve_selection_json or ""),
            arm=args.arm,
            target_tokens=args.target_tokens,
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
            public_cache_dir_override=str(args.public_cache_dir or ""),
            curve_selection_json=str(args.curve_selection_json or ""),
        )
    except Exception as exc:
        print(f"[MODAL-CLI] Local artifact preflight failed: {exc}", flush=True)
        return 2

    action_tag = _modal_action_tag(
        sub_action,
        arm=resolved_arm,
        target_tokens=resolved_target_tokens,
        doses=doses_list,
        gpu=args.gpu if sub_action == "frozen_baseline" else "",
    )
    cfg_rel = repo_rel_posix(cfg_path, repo)
    cfg_remote = f"{MODAL_REMOTE_CODE_ROOT}/{cfg_rel}"
    curve_sel_remote = (
        f"{MODAL_REMOTE_OUT_DIR}/pilot_v2_curve_selection.json"
        if (sub_action in ("eval_qual", "train_bridge", "eval_qual_bridge", "diagnostic") and curve_sel_local is not None and curve_sel_local.is_file())
        else None
    )
    frz_arg_raw = str(getattr(args, "frozen_baseline_json", "") or "").strip()
    if sub_action == "eval_curve":
        if frz_arg_raw:
            frozen_remote = (
                frz_arg_raw
                if frz_arg_raw.startswith(f"{MODAL_REMOTE_WORK_ROOT}/")
                else f"{MODAL_REMOTE_OUT_DIR}/{Path(frz_arg_raw).name}"
            )
        elif verified.get("frozen_baseline_local") is not None:
            frozen_remote = f"{MODAL_REMOTE_OUT_DIR}/m3b_frozen_baseline.json"
        else:
            frozen_remote = None
    else:
        frozen_remote = None
    out_json_arg_raw = str(getattr(args, "output_json", "") or "").strip()
    output_json_remote = (
        (
            out_json_arg_raw
            if out_json_arg_raw.startswith(f"{MODAL_REMOTE_WORK_ROOT}/")
            else f"{MODAL_REMOTE_OUT_DIR}/{Path(out_json_arg_raw).name}"
        )
        if out_json_arg_raw
        else None
    )
    stage15_argv = _build_modal_stage15_argv(
        sub_action=sub_action,
        cfg_remote_path=cfg_remote,
        arm=resolved_arm,
        target_tokens=resolved_target_tokens,
        doses=doses_str,
        pilot_max_wall_s=args.pilot_max_wall_s,
        save_every_updates=int(args.save_every_updates),
        resume_remote_path=(
            f"{MODAL_REMOTE_CKPT_DIR}/{verified['resolved_resume_p'].name}"
            if verified["resolved_resume_p"] is not None
            else None
        ),
        arm_b_remote_path=(
            f"{MODAL_REMOTE_CKPT_DIR}/{verified['resolved_arm_b_p'].name}"
            if verified["resolved_arm_b_p"] is not None
            else None
        ),
        bridge_remote_path=(
            f"{MODAL_REMOTE_CKPT_DIR}/{verified['resolved_bridge_p'].name}"
            if verified["resolved_bridge_p"] is not None
            else None
        ),
        diagnostic_kind=str(args.diagnostic_kind),
        curve_selection_remote_path=curve_sel_remote,
        frozen_baseline_remote_path=frozen_remote,
        output_json_remote_path=output_json_remote,
    )

    if args.dry_run:
        plan = {
            "schema": "stage15_modal_dry_run_v1",
            "sub_action": sub_action,
            "action_tag": action_tag,
            "arm": resolved_arm if sub_action in MODAL_ARM_SCOPED_SUB_ACTIONS else None,
            "target_tokens": resolved_target_tokens,
            "gpu": args.gpu,
            "timeout_s": int(args.timeout_s),
            "app_name": args.app_name,
            "work_volume": args.work_volume,
            "hf_volume": args.hf_volume,
            "billing_cap_usd": float(args.billing_cap_usd),
            "stage15_argv": stage15_argv,
            "out_dir_rel": repo_rel_posix(out_dir, repo),
            "verified_public_assets": verified["verified_public_assets"],
            "staged_checkpoints": [p.name for p in verified["stage_ckpts"]],
        }
        print(sanitize_for_hygiene(json.dumps(plan, indent=2)), flush=True)
        return 0

    modal_exe = resolve_modal_exe()
    billing_before: dict[str, Any] = {"skipped": True}
    if not args.skip_billing_check:
        try:
            billing_before = _check_modal_billing_guardrail(modal_exe, cap_usd=float(args.billing_cap_usd))
        except Exception as exc:
            print(f"[MODAL-CLI] Billing pre-check failed: {exc}", flush=True)
            return 2

    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    modal_mod = _import_modal()
    work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)
    hf_vol = modal_mod.Volume.from_name(args.hf_volume, create_if_missing=False)

    # Ensure required inputs/assets are synced to work_vol before container launch
    required_asset_specs: list[dict[str, Any]] = [
        {
            "key": "stage14b_full_final",
            "local_path": verified["s14b_ckpt"],
            "remote_rel": "inputs/stage14b_full_final.pt",
            "sha256": _sha256_file(verified["s14b_ckpt"]),
            "size_bytes": int(verified["s14b_ckpt"].stat().st_size),
        }
    ]
    if verified["shared_init_p"] is not None:
        p_init = verified["shared_init_p"]
        required_asset_specs.append(
            {
                "key": "shared_lora_init",
                "local_path": p_init,
                "remote_rel": f"shared_artifacts/{p_init.name}",
                "sha256": verified["exp_init_sha"],
                "size_bytes": int(p_init.stat().st_size),
            }
        )
    if verified["pilot_stream_p"] is not None:
        p_pil = verified["pilot_stream_p"]
        required_asset_specs.append(
            {
                "key": "pilot_stream_manifest",
                "local_path": p_pil,
                "remote_rel": f"shared_artifacts/{p_pil.name}",
                "sha256": verified["exp_pilot_sha"],
                "size_bytes": int(p_pil.stat().st_size),
            }
        )
    if verified["bridge_stream_p"] is not None:
        p_br = verified["bridge_stream_p"]
        required_asset_specs.append(
            {
                "key": "bridge_stream_manifest",
                "local_path": p_br,
                "remote_rel": f"shared_artifacts/{p_br.name}",
                "sha256": verified["exp_bridge_sha"],
                "size_bytes": int(p_br.stat().st_size),
            }
        )
    if verified["needs_public_iq"]:
        all_specs = _collect_locked_assets_spec(
            repo=repo,
            cfg=cfg,
            ext_cache=ext_cache,
            public_cache_dir_override=str(args.public_cache_dir or ""),
        )
        required_asset_specs = all_specs

    _sync_assets_to_volume(
        work_vol=work_vol,
        asset_specs=required_asset_specs,
        force=bool(args.force_sync_assets),
        remote_verify_fn=None,
    )
    state_sync = _sync_local_state_to_volume(
        work_vol=work_vol,
        out_dir=out_dir,
        sub_action=sub_action,
        stage_ckpts=verified["stage_ckpts"],
        curve_sel_local=curve_sel_local,
        extra_state_files=[Path(frz_arg_raw).name] if (sub_action == "eval_curve" and frz_arg_raw) else (),
    )

    expected_sha256s = {s["remote_rel"]: s["sha256"] for s in required_asset_specs}
    for ckpt_p in verified["stage_ckpts"]:
        expected_sha256s[f"checkpoints/stage15_pilot_v2/{ckpt_p.name}"] = state_sync["staged_ckpt_sha256s"][ckpt_p.name]

    payload = {
        "sub_action": sub_action,
        "action_tag": action_tag,
        "cfg_remote_path": cfg_remote,
        "hf_home": MODAL_REMOTE_HF_ROOT,
        "work_volume": args.work_volume,
        "stage15_argv": stage15_argv,
        "expected_sha256s": expected_sha256s,
    }

    image = _build_modal_image(repo, modal_mod=modal_mod)
    app = modal_mod.App(args.app_name)

    modal_gpu_fn = app.function(
        image=image,
        gpu=args.gpu,
        timeout=int(args.timeout_s),
        volumes={
            MODAL_REMOTE_HF_ROOT: hf_vol,
            MODAL_REMOTE_WORK_ROOT: work_vol,
        },
        serialized=False,
        include_source=False,
        name="_modal_gpu_entry",
    )(_modal_gpu_entry)

    remote_res: dict[str, Any] | None = None
    remote_exc_repr: str | None = None
    try:
        with modal_mod.enable_output():
            with app.run():
                remote_res = modal_gpu_fn.remote(payload)
    except Exception as exc:
        remote_exc_repr = repr(exc)
        print(f"[MODAL-CLI] Remote execution raised: {remote_exc_repr}", flush=True)
    finally:
        sync_back = _sync_outputs_from_volume(
            work_vol=work_vol,
            out_dir=out_dir,
            ext_v2_dir=ext_v2_dir,
            action_tag=action_tag,
            skip_ckpt_sha256s=state_sync["staged_ckpt_sha256s"],
        )

    remote_rc: int | None = (
        int(remote_res["overall_rc"])
        if isinstance(remote_res, Mapping) and remote_res.get("overall_rc") is not None
        else (int(sync_back["remote_rc"]) if sync_back.get("remote_rc") is not None else None)
    )
    synced_ckpts = list(sync_back["synced_checkpoints"])
    manifest_present = bool(sync_back["manifest_present"])

    ckpt_producing = sub_action in MODAL_CKPT_PRODUCING_SUB_ACTIONS
    nonempty_ckpt_ok = True
    if ckpt_producing and remote_rc == 0:
        if len(synced_ckpts) == 0:
            nonempty_ckpt_ok = False
        elif sub_action == "train_arm" and not any(
            f"stage15_m3b_{resolved_arm}_" in str(c.get("filename", "")) for c in synced_ckpts
        ):
            nonempty_ckpt_ok = False
        elif sub_action == "train_bridge" and not any(
            "stage15_m3b_bridge_" in str(c.get("filename", "")) for c in synced_ckpts
        ):
            nonempty_ckpt_ok = False
        elif sub_action == "diagnostic" and not any(
            "stage15_m3b_diag_" in str(c.get("filename", "")) for c in synced_ckpts
        ):
            nonempty_ckpt_ok = False

    all_ckpts_ok = (
        manifest_present
        and nonempty_ckpt_ok
        and all(bool(c.get("verified", False)) for c in synced_ckpts)
    )
    disp_ok = (out_dir / f"dispatch_assertion_{action_tag}.json").is_file()

    container_check: dict[str, Any] = {"clean": True, "lingering_containers": 0, "lingering_apps": 0}
    billing_after: dict[str, Any] = {"skipped": True}
    try:
        container_check = _check_zero_lingering_containers(modal_exe, app_name=args.app_name)
    except Exception as exc:
        container_check = {"clean": False, "error": repr(exc)}
    if not args.skip_billing_check:
        try:
            billing_after = _parse_modal_billing_summary(
                _run_modal_cli_json(modal_exe, ["billing", "summary", "--json"], timeout_s=60)
            )
        except Exception as exc:
            billing_after = {"error": repr(exc)}

    rc = (
        0
        if (
            remote_exc_repr is None
            and remote_rc == 0
            and all_ckpts_ok
            and disp_ok
            and bool(container_check.get("clean", False))
        )
        else (remote_rc if (remote_rc is not None and remote_rc != 0) else 1)
    )

    wheel_p = out_dir / f"wheel_install_modal_{action_tag}.json"
    wheel_data: dict[str, Any] = {}
    if wheel_p.is_file():
        try:
            loaded_w = json.loads(wheel_p.read_text(encoding="utf-8"))
            if isinstance(loaded_w, Mapping):
                wheel_data = dict(loaded_w)
        except Exception:
            wheel_data = {}

    meta_out = {
        "schema": "stage15_pilot_v2_modal_launcher_meta_v1",
        "sub_action": sub_action,
        "action_tag": action_tag,
        "arm": resolved_arm if sub_action in MODAL_ARM_SCOPED_SUB_ACTIONS else None,
        "target_tokens": resolved_target_tokens,
        "gpu": args.gpu,
        "gpu_requested": args.gpu,
        "gpu_provisioned": wheel_data.get("gpu_name"),
        "gpu_sm": wheel_data.get("sm"),
        "gpu_vram_gb": wheel_data.get("vram_gb"),
        "timeout_s": int(args.timeout_s),
        "app_name": args.app_name,
        "work_volume": args.work_volume,
        "hf_volume": args.hf_volume,
        "started_utc": started_utc,
        "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "external_checkpoint_cache_label": "em_floatformer_stage14/checkpoints/stage15_pilot_v2",
        "out_dir_rel": repo_rel_posix(out_dir, repo),
        "remote_rc": remote_rc,
        "remote_exception": remote_exc_repr,
        "dispatch_assertion_present": disp_ok,
        "ckpt_sync_manifest_present": manifest_present,
        "nonempty_checkpoints_ok": nonempty_ckpt_ok,
        "synced_checkpoints": synced_ckpts,
        "container_check": container_check,
        "billing_before": billing_before,
        "billing_after": billing_after,
        "launcher_rc": rc,
    }
    write_sanitized_json(out_dir / f"launcher_meta_modal_{action_tag}.json", meta_out)
    return rc


def main(argv: Sequence[str] | None = None) -> int:
    _configure_windows_utf8()
    try:
        args = parse_and_validate_args(argv)
    except ValueError as exc:
        print(f"[MODAL-CLI] Invalid arguments: {exc}", flush=True)
        return 2
    return _run_modal_pilot_v2(args)


if __name__ == "__main__":
    raise SystemExit(main())
