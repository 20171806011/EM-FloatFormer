"""Zero-Leak Modal L4 BF16 Launcher for Phase 1.5 (Option B(i)) S/P/A Causal Diagnostic.

Combines:
  - ``launch_modal_stage15.py``'s cached Q7 BF16 image (``torch==2.14.1+cu130``,
    ``transformers==5.24.0``, ``peft>=0.14.0``, ``fla-core==0.6.1``,
    ``flash-linear-attention==0.6.1``, zero ``causal-conv1d``) and dual volume mounts
    (``qwen3-model-cache`` -> ``/vol_hf``, ``stage15-open-signal-work`` -> ``/vol_work``)
    + ``partial_fla_only`` ``DispatchTraceRecorder`` & ``clean_bypass == 0.0`` check; AND
  - ``launch_modal_phase1_option_a.py``'s strict L4-only guardrails (``ALLOWED_GPUS=("L4",)``,
    ``retries=0``, ``concurrency=0`` / ``max_containers=1``, ``serialized=False``,
    ``include_source=False``, ``MAX_DELTA_CAP_USD=1.50``, ``MAX_TIMEOUT_S=4200``,
    pre-run & post-run ``modal billing summary --json`` checks, zero lingering containers,
    and ``.json``/``.md``-only output sync capped at ``4 MiB``).
"""
from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import gc
import hashlib
import importlib
import importlib.metadata
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
from pathlib import Path
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _pkg_root = str(Path(__file__).resolve().parents[2])
    if _pkg_root not in sys.path:
        sys.path.insert(0, _pkg_root)
    __package__ = "research.stage14_open_signal"

from .colab_utils import repo_rel_posix, sanitize_for_hygiene, sanitize_log_file
from .phase1_option_a_cpu_controls import STAGE14B_EXPECTED_SHA256
from .public_datasets import default_external_cache_dir
from .stage14b_align import PINNED_MODEL_ID, PINNED_REVISION

MODAL_SUB_ACTIONS: tuple[str, ...] = (
    "sync_checkpoint",
    "run_phase1_5",
    "sync_outputs_only",
)
MODAL_MODES: tuple[str, ...] = ("legacy", "dev-micro", "clean-rerun")

MODE_CONFIGS: dict[str, dict[str, Any]] = {
    "legacy": {
        "out_dir": "research/stage14_open_signal/results_phase1_5",
        "remote_subdir": "results_phase1_5",
        "timeout_s": 4200,
        "max_timeout_s": 4200,
        "delta_cap_usd": 1.50,
        "max_delta_cap_usd": 1.50,
        "amp_allowed": True,
        "sealed_split": "phase1_5_sealed",
        "action_prefix": "phase1_5",
    },
    "dev-micro": {
        "out_dir": "research/stage14_open_signal/results_phase1_5_dev_micro",
        "remote_subdir": "results_phase1_5_dev_micro",
        "timeout_s": 600,
        "max_timeout_s": 600,
        "delta_cap_usd": 0.40,
        "max_delta_cap_usd": 0.40,
        "amp_allowed": False,
        "sealed_split": None,
        "action_prefix": "phase1_5_dev_micro",
    },
    "clean-rerun": {
        "out_dir": "research/stage14_open_signal/results_phase1_5_v2",
        "remote_subdir": "results_phase1_5_v2",
        "timeout_s": 4200,
        "max_timeout_s": 4200,
        "delta_cap_usd": 1.50,
        "max_delta_cap_usd": 1.50,
        "amp_allowed": True,
        "sealed_split": "phase1_5_v2_sealed",
        "action_prefix": "phase1_5_v2",
    },
}

ALLOWED_GPUS: tuple[str, ...] = ("L4",)
LEGACY_FORBIDDEN_VOLUMES: frozenset[str] = frozenset(
    {
        "stage4-results",
        "stage3d-results",
        "neural-compiler-results",
    }
)

DEFAULT_APP_NAME = "em-floatformer-phase1-5-host-spa"
DEFAULT_WORK_VOLUME = "stage15-open-signal-work"
DEFAULT_HF_VOLUME = "qwen3-model-cache"
DEFAULT_GPU = "L4"

RATE_USD_PER_S = 0.00030324
OVERHEAD_USD = 0.15
MAX_DELTA_CAP_USD = 1.50
DEFAULT_DELTA_CAP_USD = 1.50
DEFAULT_BILLING_CAP_USD = 27.50
MIN_TIMEOUT_S = 60
MAX_TIMEOUT_S = 4200
DEFAULT_TIMEOUT_S = 4200
MAX_SYNC_FILE_BYTES = 4 * 1024 * 1024  # 4 MiB strict cap

MODAL_REMOTE_CODE_ROOT = "/root/work"
MODAL_REMOTE_HF_ROOT = "/vol_hf"
MODAL_REMOTE_WORK_ROOT = "/vol_work"
MODAL_REMOTE_OUT_DIR = "/vol_work/results_phase1_5"
MODAL_REMOTE_INPUTS_DIR = "/vol_work/inputs"
MODAL_REMOTE_META_DIR = "/vol_work/meta"
PHASE1_5_ASSETS_MANIFEST_REL = "meta/phase1_5_assets_manifest.json"
PHASE1_ASSETS_MANIFEST_REL = "meta/phase1_assets_manifest.json"
OPTION_A_ASSETS_MANIFEST_REL = "meta/phase1_option_a_assets_manifest.json"

MODAL_IMAGE_IGNORE_PATTERNS: tuple[str, ...] = (
    "__pycache__",
    "__pycache__/**",
    ".pytest_cache",
    ".pytest_cache/**",
    "results_stage*",
    "results_stage*/**",
    "results_phase1",
    "results_phase1/**",
    "results_phase1_option_a",
    "results_phase1_option_a/**",
    "results_phase1_option_a_cpu",
    "results_phase1_option_a_cpu/**",
    "results_phase1_5",
    "results_phase1_5/**",
    "results_phase1_5_dev_micro",
    "results_phase1_5_dev_micro/**",
    "results_phase1_5_v2",
    "results_phase1_5_v2/**",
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

_GENERIC_SYSTEM_USERS: frozenset[str] = frozenset(
    {
        "runner",
        "root",
        "ubuntu",
        "github",
        "actions",
        "vscode",
        "codespace",
        "admin",
        "administrator",
        "user",
        "docker",
        "circleci",
        "jenkins",
        "build",
        "ci",
    }
)
_EMAIL_RE = re.compile(r"[\w.%+-]+@[\w.-]+\.[A-Za-z]{2,}")


# ---------------------------------------------------------------------------
# Environment, Hygiene & Validation Helpers
# ---------------------------------------------------------------------------


def _configure_windows_utf8() -> None:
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
    env = dict(os.environ)
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUNBUFFERED"] = "1"
    return env


def resolve_modal_exe() -> str:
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


def _sanitize_text_and_emails(text: str, *, preserve_json_escapes: bool | None = None) -> str:
    cleaned = sanitize_for_hygiene(str(text), preserve_json_escapes=preserve_json_escapes)
    cleaned = _EMAIL_RE.sub("<EMAIL>", cleaned)
    for key in ("USERNAME", "USER"):
        u = os.environ.get(key, "").strip()
        if not u or u.lower() in _GENERIC_SYSTEM_USERS:
            continue
        if not u.isascii():
            cleaned = cleaned.replace(u, "<LOCAL_USER>")
        elif len(u) >= 4:
            cleaned = re.sub(rf"(?i)(?<!\w){re.escape(u)}(?!\w)", "<LOCAL_USER>", cleaned)
    return cleaned


def _sanitize_json_value(obj: Any) -> Any:
    if isinstance(obj, str):
        return _sanitize_text_and_emails(obj, preserve_json_escapes=False)
    if isinstance(obj, list):
        return [_sanitize_json_value(v) for v in obj]
    if isinstance(obj, tuple):
        return [_sanitize_json_value(v) for v in obj]
    if isinstance(obj, Mapping):
        return {
            _sanitize_text_and_emails(str(k), preserve_json_escapes=False): _sanitize_json_value(v)
            for k, v in obj.items()
        }
    if isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float in JSON payload: {obj!r}")
    return obj


def write_sanitized_json(path: Path, payload: Any) -> None:
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    clean_obj = _sanitize_json_value(payload)
    txt = json.dumps(clean_obj, indent=2, allow_nan=False)
    tmp_p = p.with_name(f"{p.name}.tmp")
    tmp_p.write_text(txt + "\n", encoding="utf-8")
    tmp_p.replace(p)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as rf:
        while True:
            chunk = rf.read(8 * 1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _validate_gpu_choice(gpu: str) -> str:
    g = str(gpu).strip()
    if g not in ALLOWED_GPUS or "T4" in g.upper() or "L40" in g.upper():
        raise ValueError(f"Phase 1.5 requires L4 BF16 GPU ONLY; got {gpu!r} (allowed: {ALLOWED_GPUS})")
    return g


def _validate_delta_cap_usd(delta_cap_usd: float) -> float:
    d = float(delta_cap_usd)
    if (not math.isfinite(d)) or d <= OVERHEAD_USD or d > MAX_DELTA_CAP_USD + 1e-12:
        raise ValueError(
            f"--delta-cap-usd must satisfy {OVERHEAD_USD:.2f} < delta_cap_usd <= {MAX_DELTA_CAP_USD:.2f}, got {delta_cap_usd!r}"
        )
    return d


def _validate_billing_cap_usd(billing_cap_usd: float) -> float:
    b = float(billing_cap_usd)
    if (not math.isfinite(b)) or b <= 0.0 or b > DEFAULT_BILLING_CAP_USD + 1e-12:
        raise ValueError(
            f"--billing-cap-usd must satisfy 0 < billing_cap_usd <= {DEFAULT_BILLING_CAP_USD:.2f}, got {billing_cap_usd!r}"
        )
    return b


def _validate_timeout_s(timeout_s: int, *, delta_cap_usd: float) -> int:
    t = int(timeout_s)
    rate_bound = int((float(delta_cap_usd) - OVERHEAD_USD) / RATE_USD_PER_S)
    eff_max = min(MAX_TIMEOUT_S, rate_bound)
    if t < MIN_TIMEOUT_S or t > eff_max:
        raise ValueError(
            f"--timeout-s must satisfy {MIN_TIMEOUT_S} <= timeout_s <= {eff_max} "
            f"(hard ceiling {MAX_TIMEOUT_S}s and delta_cap ${delta_cap_usd:.2f} @ ${RATE_USD_PER_S:.8f}/s + ${OVERHEAD_USD:.2f} overhead), got {t}"
        )
    return t


def _validate_volume_names(work_volume: str, hf_volume: str) -> tuple[str, str]:
    wv = str(work_volume).strip()
    hv = str(hf_volume).strip()
    if not wv or not hv:
        raise ValueError("--work-volume and --hf-volume must be non-empty")
    if wv in LEGACY_FORBIDDEN_VOLUMES or wv == "qwen3-model-cache":
        raise ValueError(f"Refusing forbidden volume for --work-volume: {wv!r}")
    if hv in LEGACY_FORBIDDEN_VOLUMES or hv != DEFAULT_HF_VOLUME:
        raise ValueError(f"Refusing non-HF volume for --hf-volume: {hv!r}")
    return wv, hv


# ---------------------------------------------------------------------------
# Modal Image, Billing & Container Guards
# ---------------------------------------------------------------------------


def _build_phase1_5_modal_image(repo_root: Path, *, modal_mod: Any = None) -> Any:
    """Build cached Q7 BF16 Modal image matching launch_modal_stage15.py + results_phase1_5 ignore."""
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


def _run_modal_cli_json(modal_exe: str, args: Sequence[str], *, timeout_s: int = 60) -> Any:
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
        raise RuntimeError(f"modal {' '.join(args)} failed (rc={cp.returncode}): {(cp.stderr or cp.stdout or '').strip()}")
    raw = (cp.stdout or "").strip()
    if not raw:
        raise RuntimeError(f"modal {' '.join(args)} returned empty output")
    return json.loads(raw)


def _parse_modal_billing_summary(data: Mapping[str, Any]) -> dict[str, Any]:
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
    delta_cap_usd: float = DEFAULT_DELTA_CAP_USD,
) -> dict[str, Any]:
    raw_data = _run_modal_cli_json(modal_exe, ["billing", "summary", "--json"], timeout_s=60)
    parsed = _parse_modal_billing_summary(raw_data)
    parsed["cap_usd"] = float(cap_usd)
    parsed["delta_cap_usd"] = float(delta_cap_usd)
    parsed["headroom_usd"] = round(float(cap_usd) - parsed["compute_spend_usd"], 6)
    parsed["within_cap"] = bool(
        parsed["compute_spend_usd"] < float(cap_usd)
        and parsed["billed_cost_usd"] < float(cap_usd)
        and (parsed["compute_spend_usd"] + float(delta_cap_usd)) < float(cap_usd)
    )
    if not parsed["within_cap"]:
        raise RuntimeError(
            f"Modal spend/headroom failed guardrail: compute_spend=${parsed['compute_spend_usd']:.4f}, "
            f"delta_cap=${float(delta_cap_usd):.2f}, cap=${float(cap_usd):.2f}."
        )
    return parsed


def _check_zero_lingering_containers(modal_exe: str, *, app_name: str = "") -> dict[str, Any]:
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
        and (str(a.get("state", "")).lower() not in ("", "stopped") or int(a.get("tasks", 0) or 0) > 0)
        and (not app_name or str(a.get("description") or a.get("Description") or a.get("name") or "") == app_name)
    ]
    return {
        "lingering_containers": len(containers),
        "containers": containers,
        "lingering_apps": len(running_apps),
        "running_apps": running_apps,
        "clean": bool(len(containers) == 0 and len(running_apps) == 0),
    }


# ---------------------------------------------------------------------------
# Volume Asset Reuse & Hygiene-Filtered Sync (.json / .md <= 4 MiB Only)
# ---------------------------------------------------------------------------


def _volume_listdir_map(vol: Any, prefix: str = "/", *, recursive: bool = True) -> dict[str, int]:
    out: dict[str, int] = {}
    try:
        entries = vol.listdir(prefix, recursive=recursive)
    except Exception:
        return out
    for ent in entries:
        ent_type = getattr(ent, "type", None)
        ent_type_val = getattr(ent_type, "value", ent_type)
        if ent_type is not None and ent_type_val not in (1, "FILE", "file"):
            continue
        p = str(getattr(ent, "path", "") or "").lstrip("/")
        if not p:
            continue
        out[p] = int(getattr(ent, "size", 0) or 0)
    return out


def _read_volume_json_if_exists(vol: Any, remote_rel: str) -> dict[str, Any] | None:
    try:
        chunks = list(vol.read_file(remote_rel.lstrip("/")))
        raw = b"".join(chunks).decode("utf-8", errors="replace")
        parsed = json.loads(raw)
        return dict(parsed) if isinstance(parsed, Mapping) else None
    except Exception:
        return None


def _sync_assets_to_volume(
    *,
    work_vol: Any,
    asset_specs: Sequence[Mapping[str, Any]],
    force: bool = False,
) -> dict[str, Any]:
    remote_sizes = _volume_listdir_map(work_vol, "/", recursive=True)
    manifests = [
        _read_volume_json_if_exists(work_vol, rel)
        for rel in (PHASE1_ASSETS_MANIFEST_REL, OPTION_A_ASSETS_MANIFEST_REL, PHASE1_5_ASSETS_MANIFEST_REL)
    ]
    manifest_shas: dict[str, str] = {}
    for mf in manifests:
        if isinstance(mf, Mapping):
            for rec in mf.get("assets", []):
                if rec.get("remote_rel") and rec.get("sha256"):
                    manifest_shas[str(rec["remote_rel"]).lstrip("/")] = str(rec["sha256"])

    to_upload: list[Mapping[str, Any]] = []
    skipped: list[str] = []
    for spec in asset_specs:
        rel = str(spec["remote_rel"]).lstrip("/")
        exp_sha = str(spec["sha256"])
        exp_size = int(spec["size_bytes"])
        if not force and remote_sizes.get(rel) == exp_size and manifest_shas.get(rel) == exp_sha:
            skipped.append(rel)
        else:
            to_upload.append(spec)

    uploaded: list[str] = []
    if to_upload:
        with work_vol.batch_upload(force=True) as batch:
            for spec in to_upload:
                batch.put_file(str(spec["local_path"]), str(spec["remote_rel"]).lstrip("/"))
                uploaded.append(str(spec["remote_rel"]).lstrip("/"))

    return {
        "total_assets": len(asset_specs),
        "uploaded_count": len(uploaded),
        "skipped_count": len(skipped),
        "uploaded": uploaded,
        "skipped": skipped,
    }


def _download_volume_file_atomic(vol: Any, remote_rel: str, local_dest: Path) -> None:
    local_dest.parent.mkdir(parents=True, exist_ok=True)
    tmp_p = local_dest.with_name(f"{local_dest.name}.tmp")
    with tmp_p.open("wb") as wf:
        vol.read_file_into_fileobj(remote_rel.lstrip("/"), wf)
    tmp_p.replace(local_dest)


def _sync_outputs_from_volume(
    *,
    work_vol: Any,
    out_dir: Path,
    max_file_bytes: int = MAX_SYNC_FILE_BYTES,
    remote_results_subdir: str = "results_phase1_5",
) -> dict[str, Any]:
    """Download strictly .json/.md outputs <= 4 MiB, skipping _logs/, .log, .pt, .pth, .ckpt."""
    out_dir.mkdir(parents=True, exist_ok=True)
    subdir = str(remote_results_subdir).strip("/")
    remote_results = _volume_listdir_map(work_vol, subdir, recursive=True)
    downloaded_results: list[str] = []
    skipped_files: list[str] = []
    allowed_suffixes = {".json", ".md"}
    prefix_slash = f"{subdir}/"

    for rel, sz in sorted(remote_results.items()):
        rel_norm = rel.lstrip("/")
        sub_rel = (
            rel_norm[len(prefix_slash) :]
            if rel_norm.startswith(prefix_slash)
            else Path(rel_norm).name
        )
        if not sub_rel or sub_rel.startswith("_tmp_") or sub_rel.startswith("_logs/") or "/_logs/" in sub_rel:
            skipped_files.append(sub_rel or rel_norm)
            continue
        dest_p = out_dir / sub_rel
        if dest_p.suffix.lower() not in allowed_suffixes:
            skipped_files.append(sub_rel)
            continue
        if int(sz) > int(max_file_bytes):
            skipped_files.append(f"{sub_rel} (size {sz} > {max_file_bytes})")
            continue

        _download_volume_file_atomic(work_vol, rel_norm, dest_p)
        sanitize_log_file(dest_p)
        raw_txt = dest_p.read_text(encoding="utf-8", errors="replace")
        cleaned_txt = _sanitize_text_and_emails(
            raw_txt,
            preserve_json_escapes=(dest_p.suffix.lower() == ".json"),
        )
        if cleaned_txt != raw_txt:
            dest_p.write_text(cleaned_txt, encoding="utf-8")
        downloaded_results.append(sub_rel)

    return {
        "downloaded_results": downloaded_results,
        "skipped_files": skipped_files,
    }


# ---------------------------------------------------------------------------
# Remote Container Execution
# ---------------------------------------------------------------------------


class _TeeStream:
    def __init__(self, primary: Any, secondary: Any) -> None:
        self._primary = primary
        self._secondary = secondary

    def write(self, data: str) -> int:
        if self._primary is not None:
            self._primary.write(data)
        if self._secondary is not None:
            self._secondary.write(data)
        return len(data)

    def flush(self) -> None:
        if self._primary is not None:
            self._primary.flush()
        if self._secondary is not None:
            self._secondary.flush()


def _assert_container_l4_bf16_gpu(*, out_dir: Path, action_tag: str) -> dict[str, Any]:
    import torch
    import transformers

    if not torch.cuda.is_available():
        raise RuntimeError("Qualifying CUDA L4 BF16 GPU is required for Phase 1.5 execution")
    dev_name = str(torch.cuda.get_device_name(0))
    props = torch.cuda.get_device_properties(0)
    bf16_native = (
        bool(torch.cuda.is_bf16_supported(including_emulation=False))
        if "including_emulation" in getattr(torch.cuda.is_bf16_supported, "__code__", type("", (), {"co_varnames": ()})).co_varnames
        else bool(torch.cuda.is_bf16_supported())
    )
    dev_upper = dev_name.upper()
    if ("T4" in dev_upper) or ("L40" in dev_upper) or ("L4" not in dev_upper) or (int(props.major) < 8) or (not bf16_native):
        raise RuntimeError(
            f"Phase 1.5 requires NVIDIA L4 native BF16 GPU (SM>=8.0, non-T4, non-L40); got {dev_name!r} "
            f"(sm={props.major}.{props.minor}, bf16_native={bf16_native})"
        )

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    if torch.backends.cuda.matmul.allow_tf32 or torch.backends.cudnn.allow_tf32:
        raise RuntimeError("Failed to disable TF32 inside container")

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

    info = {
        "schema": "phase1_5_modal_gpu_info_v1",
        "gpu_name": dev_name,
        "sm": f"{props.major}.{props.minor}",
        "vram_gb": round(float(props.total_memory) / float(1024**3), 2),
        "bf16_native": bf16_native,
        "tf32_disabled": True,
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
    write_sanitized_json(out_dir / f"gpu_info_phase1_5_{action_tag}.json", info)
    return info


def _restore_pristine_frozen_qwen35(model: Any) -> dict[str, Any]:
    """Restore a probe-mutated Qwen3.5 host model to 100% pristine frozen eval state."""
    import torch

    from .gated_lora import PrefixLatchedLoRALinear
    from .phase1_5_host_spa import validate_pristine_frozen_host_model

    for parent in model.modules():
        for child_name, child_mod in list(parent.named_children()):
            if isinstance(child_mod, PrefixLatchedLoRALinear):
                setattr(parent, child_name, child_mod.base_layer)

    if hasattr(model, "gradient_checkpointing_disable"):
        model.gradient_checkpointing_disable()
    if hasattr(model, "disable_input_require_grads"):
        model.disable_input_require_grads()
    for mod in model.modules():
        if hasattr(mod, "gradient_checkpointing"):
            mod.gradient_checkpointing = False
        mod_dict = getattr(mod, "__dict__", None)
        if isinstance(mod_dict, dict) and "_gradient_checkpointing_func" in mod_dict:
            del mod_dict["_gradient_checkpointing_func"]
        elif hasattr(mod, "_gradient_checkpointing_func"):
            try:
                delattr(mod, "_gradient_checkpointing_func")
            except Exception:
                try:
                    setattr(mod, "_gradient_checkpointing_func", None)
                except Exception:
                    pass

    if hasattr(model, "zero_grad"):
        model.zero_grad(set_to_none=True)
    for p in model.parameters():
        p.requires_grad_(False)
        p.grad = None
    model.eval()

    validate_pristine_frozen_host_model(model)

    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    with torch.no_grad():
        emb_w = model.get_input_embeddings().weight.detach().float()
        emb_norms = emb_w.norm(dim=-1)
        emb_stats = {
            "vocab_size": int(emb_w.shape[0]),
            "hidden_size": int(emb_w.shape[1]),
            "mean_l2_norm": float(emb_norms.mean().item()),
            "median_l2_norm": float(emb_norms.median().item()),
        }
    return emb_stats


def _run_phase1_5_dispatch_and_bypass_probe(
    *,
    cfg: Mapping[str, Any],
    wheel_info: Mapping[str, Any],
    out_dir: Path,
    sub_action: str,
    action_tag: str,
    reuse_host_out: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Run 3-phase DispatchTraceRecorder (partial_fla_only) & clean-bypass parity, optionally restoring host for reuse."""
    import torch
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration
    import transformers.models.qwen3_5.modeling_qwen3_5 as modeling_qwen3_5

    from .gated_lora import (
        ConversationSignalSession,
        build_causal_gate_mask,
        inject_gated_lora_qwen35,
        modality_gate_context,
    )
    from .iq_frontend import TOTAL_PAGE_TOKENS
    from .q7_kernel_benchmark import DispatchTraceRecorder, evaluate_dispatch_trace
    from .run_stage14a_qwen_verify import _chunked_vocab_ce_loss
    from .stage15_train import verify_clean_bypass_parity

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
    if reuse_host_out is not None:
        emb_stats = _restore_pristine_frozen_qwen35(probe_model)
        reuse_host_out.clear()
        reuse_host_out.update(
            {
                "model": probe_model,
                "tokenizer": probe_tok,
                "emb_stats": emb_stats,
            }
        )
    else:
        del probe_model, probe_tok
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
    return assertion_payload


def _execute_remote_phase1_5_impl(run_payload: Mapping[str, Any], *, work_vol: Any) -> dict[str, Any]:
    t_container_start = time.monotonic()
    from . import launch_modal_stage15 as _lms15
    from .gated_lora import _module_accepts_kwarg
    from .phase1_5_host_spa import main as p15_main

    if work_vol is not None:
        work_vol.reload()

    code_root = Path(MODAL_REMOTE_CODE_ROOT)
    if str(code_root) not in sys.path:
        sys.path.insert(0, str(code_root))

    out_dir = Path(str(run_payload.get("remote_out_dir", MODAL_REMOTE_OUT_DIR)))
    out_dir.mkdir(parents=True, exist_ok=True)
    action_tag = str(run_payload.get("action_tag", "phase1_5_run"))
    tmp_dir = Path("/tmp") if Path("/tmp").is_dir() else Path(tempfile.gettempdir())
    tmp_log_p = tmp_dir / f"phase1_5_{action_tag}.log"

    overall_rc = 1
    gpu_info: dict[str, Any] = {}
    dispatch_res: dict[str, Any] = {}
    reused_host: dict[str, Any] = {}
    with tmp_log_p.open("w", encoding="utf-8", errors="replace") as log_fp:
        tee_out = _TeeStream(sys.stdout, log_fp)
        tee_err = _TeeStream(sys.stderr, log_fp)
        with contextlib.redirect_stdout(tee_out), contextlib.redirect_stderr(tee_err):
            try:
                gpu_info = _assert_container_l4_bf16_gpu(out_dir=out_dir, action_tag=action_tag)
                ckpt_rel = str(run_payload.get("checkpoint_remote_rel", "")).lstrip("/")
                if ckpt_rel:
                    ckpt_p = Path(MODAL_REMOTE_WORK_ROOT) / ckpt_rel
                    if not ckpt_p.is_file():
                        raise FileNotFoundError(f"Remote checkpoint missing: {ckpt_rel}")
                    exp_sha = str(run_payload.get("expected_sha256", "")).strip()
                    if exp_sha:
                        act_sha = _sha256_file(ckpt_p)
                        if act_sha != exp_sha:
                            raise RuntimeError(f"Remote checkpoint SHA mismatch: {act_sha} != {exp_sha}")

                cfg_dispatch = {
                    "model_id": str(run_payload.get("model_id", PINNED_MODEL_ID)),
                    "model_revision": str(run_payload.get("revision", PINNED_REVISION)),
                    "lora": {"rank": 32, "alpha": 32.0, "dropout": 0.0},
                }
                s15_probe = getattr(_lms15, "_run_container_dispatch_and_bypass_probe", None)
                s15_is_custom = (
                    s15_probe is not None
                    and (
                        getattr(s15_probe, "__module__", None) != _lms15.__name__
                        or getattr(s15_probe, "__qualname__", None) != "_run_container_dispatch_and_bypass_probe"
                        or not hasattr(s15_probe, "__code__")
                        or Path(s15_probe.__code__.co_filename).resolve() != Path(_lms15.__file__).resolve()
                    )
                )
                if s15_is_custom:
                    probe_kw: dict[str, Any] = {
                        "cfg": cfg_dispatch,
                        "wheel_info": gpu_info,
                        "out_dir": out_dir,
                        "sub_action": "phase1_5_host_spa",
                        "action_tag": action_tag,
                    }
                    if _module_accepts_kwarg(s15_probe, "reuse_host_out"):
                        probe_kw["reuse_host_out"] = reused_host
                    dispatch_res = s15_probe(**probe_kw)
                else:
                    dispatch_res = _run_phase1_5_dispatch_and_bypass_probe(
                        cfg=cfg_dispatch,
                        wheel_info=gpu_info,
                        out_dir=out_dir,
                        sub_action="phase1_5_host_spa",
                        action_tag=action_tag,
                        reuse_host_out=reused_host,
                    )
                spa_argv = [str(x) for x in run_payload.get("spa_argv", [])]
                prior_elapsed_s = max(0.0, time.monotonic() - t_container_start)
                spa_argv.extend(["--prior-elapsed-s", f"{prior_elapsed_s:.3f}"])
                disp_json_p = out_dir / f"dispatch_assertion_{action_tag}.json"
                if disp_json_p.is_file() and "--dispatch-assertion-json" not in spa_argv:
                    spa_argv.extend(["--dispatch-assertion-json", str(disp_json_p)])
                receipt_content = run_payload.get("receipt_content")
                if isinstance(receipt_content, Mapping) and "--receipt-path" not in spa_argv:
                    staged_rcpt = out_dir / "staged_dev_micro_ready_receipt.json"
                    write_sanitized_json(staged_rcpt, dict(receipt_content))
                    spa_argv.extend(["--receipt-path", str(staged_rcpt)])
                main_kw: dict[str, Any] = {}
                if reused_host.get("model") is not None:
                    main_kw["preloaded_model"] = reused_host["model"]
                    main_kw["preloaded_tokenizer"] = reused_host["tokenizer"]
                    main_kw["preloaded_emb_stats"] = reused_host.get("emb_stats")
                if _module_accepts_kwarg(p15_main, "dispatch_summary"):
                    main_kw["dispatch_summary"] = dispatch_res
                overall_rc = int(p15_main(spa_argv, **main_kw))
            except Exception as exc:
                print(f"[MODAL-PHASE1.5] Remote exception: {exc!r}", flush=True)
                traceback.print_exc()
                overall_rc = 1
            finally:
                reused_host.clear()
                gc.collect()
                try:
                    import torch
                    if torch.cuda.is_available():
                        torch.cuda.empty_cache()
                except Exception:
                    pass
                if work_vol is not None:
                    work_vol.commit()

    return {
        "overall_rc": overall_rc,
        "gpu_info": gpu_info,
        "dispatch_passed": bool(dispatch_res.get("dispatch_eval", {}).get("passed", False)),
        "clean_bypass_max_abs_diff": dispatch_res.get("clean_bypass_parity", {}).get("clean_bypass_max_abs_diff"),
    }


def _modal_gpu_entry(run_payload: dict[str, Any]) -> dict[str, Any]:
    modal_mod = importlib.import_module("modal")
    work_vol_name = str(run_payload.get("work_volume", DEFAULT_WORK_VOLUME))
    work_vol = modal_mod.Volume.from_name(work_vol_name, create_if_missing=False)
    return _execute_remote_phase1_5_impl(run_payload, work_vol=work_vol)


# ---------------------------------------------------------------------------
# Local CLI Orchestration
# ---------------------------------------------------------------------------


def _locate_local_stage14b_checkpoint(repo: Path, explicit_path: str = "") -> Path:
    if explicit_path.strip():
        p = Path(explicit_path)
        if not p.is_absolute():
            p = repo / p
        if not p.is_file():
            raise FileNotFoundError(f"Explicit checkpoint not found: {p}")
        return p
    ext_cache = default_external_cache_dir(repo)
    for cand in (
        ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt",
        ext_cache / "stage14b_full_final.pt",
    ):
        if cand.is_file():
            return cand
    raise FileNotFoundError("Could not locate local stage14b_full_final.pt in external cache")


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="EM-FloatFormer Phase 1.5 Modal L4 BF16 Launcher")
    ap.add_argument("--mode", type=str, default="legacy", choices=list(MODAL_MODES))
    ap.add_argument("--sub-action", type=str, default="run_phase1_5", choices=list(MODAL_SUB_ACTIONS))
    ap.add_argument("--checkpoint", type=str, default="")
    ap.add_argument("--expected-sha256", type=str, default=STAGE14B_EXPECTED_SHA256)
    ap.add_argument("--include-amp-secondary", action="store_true")
    ap.add_argument("--amp-secondary-auto", action="store_true")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--out-dir", type=str, default=None)
    ap.add_argument("--gpu", type=str, default=DEFAULT_GPU)
    ap.add_argument("--timeout-s", type=int, default=None)
    ap.add_argument("--delta-cap-usd", type=float, default=None)
    ap.add_argument("--billing-cap-usd", type=float, default=DEFAULT_BILLING_CAP_USD)
    ap.add_argument("--work-volume", type=str, default=DEFAULT_WORK_VOLUME)
    ap.add_argument("--hf-volume", type=str, default=DEFAULT_HF_VOLUME)
    ap.add_argument("--app-name", type=str, default=DEFAULT_APP_NAME)
    ap.add_argument("--skip-billing-check", action="store_true")
    ap.add_argument("--force-sync-assets", action="store_true")
    ap.add_argument("--receipt-path", type=str, default=None)
    ap.add_argument("--declared-backend-pin", type=str, default="partial_fla_only")
    ap.add_argument("--dry-run", action="store_true")
    return ap


def parse_and_validate_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    mode = str(args.mode)
    if mode not in MODE_CONFIGS:
        raise ValueError(f"Unsupported --mode {mode!r}; expected one of {MODAL_MODES}")
    cfg = MODE_CONFIGS[mode]

    if args.out_dir is None:
        args.out_dir = str(cfg["out_dir"])
    if args.timeout_s is None:
        args.timeout_s = int(cfg["timeout_s"])
    if args.delta_cap_usd is None:
        args.delta_cap_usd = float(cfg["delta_cap_usd"])

    if mode in ("dev-micro", "clean-rerun"):
        out_name = Path(str(args.out_dir)).name
        if out_name == "results_phase1_5":
            raise ValueError(
                f"--mode {mode} refuses --out-dir resolving to legacy results_phase1_5 ({args.out_dir!r})"
            )

    if mode == "dev-micro":
        if args.include_amp_secondary or args.amp_secondary_auto:
            raise ValueError("--mode dev-micro forbids --include-amp-secondary and --amp-secondary-auto")
        if float(args.delta_cap_usd) > float(cfg["max_delta_cap_usd"]) + 1e-12:
            raise ValueError(
                f"--mode dev-micro requires --delta-cap-usd <= {cfg['max_delta_cap_usd']:.2f}, got {args.delta_cap_usd!r}"
            )
        if int(args.timeout_s) > int(cfg["max_timeout_s"]):
            raise ValueError(
                f"--mode dev-micro requires --timeout-s <= {cfg['max_timeout_s']}, got {args.timeout_s!r}"
            )

    args.gpu = _validate_gpu_choice(args.gpu)
    args.delta_cap_usd = _validate_delta_cap_usd(args.delta_cap_usd)
    args.billing_cap_usd = _validate_billing_cap_usd(args.billing_cap_usd)
    args.timeout_s = _validate_timeout_s(args.timeout_s, delta_cap_usd=args.delta_cap_usd)
    args.work_volume, args.hf_volume = _validate_volume_names(args.work_volume, args.hf_volume)
    args.expected_sha256 = str(args.expected_sha256 or "").strip()
    if (not args.dry_run) and str(args.sub_action) == "run_phase1_5":
        if args.skip_billing_check:
            raise ValueError("--skip-billing-check is forbidden on live GPU run_phase1_5")
        if not args.expected_sha256:
            raise ValueError("--expected-sha256 must be non-empty on live GPU run_phase1_5")
    return args


def _build_remote_spa_argv(args: argparse.Namespace) -> list[str]:
    mode = str(getattr(args, "mode", "legacy"))
    cfg = MODE_CONFIGS[mode]
    remote_out_dir = f"{MODAL_REMOTE_WORK_ROOT}/{cfg['remote_subdir']}"
    wall_reserve_s = min(120.0, max(45.0, 0.1 * float(args.timeout_s)))
    wall_cap_s = max(60.0, float(args.timeout_s) - wall_reserve_s)
    argv = [
        "--mode",
        mode,
        "--gpu-run",
        "--output-dir",
        remote_out_dir,
        "--ckpt-path",
        f"{MODAL_REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
        "--max-budget-usd",
        f"{float(args.delta_cap_usd):.2f}",
        "--rate-usd-per-s",
        f"{RATE_USD_PER_S:.8f}",
        "--overhead-usd",
        f"{OVERHEAD_USD:.2f}",
        "--max-wall-time-s",
        f"{wall_cap_s:.1f}",
        "--model-id",
        PINNED_MODEL_ID,
        "--revision",
        PINNED_REVISION,
    ]
    if args.include_amp_secondary:
        argv.append("--include-amp-secondary")
    if args.amp_secondary_auto:
        argv.append("--amp-secondary-auto")
    return argv


def _run_modal_phase1_5(args: argparse.Namespace) -> int:
    from .phase1_5_host_spa import (
        PHASE1_5_DEFAULT_RECEIPT_FILENAME,
        collect_phase1_5_provenance,
        verify_clean_rerun_receipt,
    )

    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir

    mode = str(getattr(args, "mode", "legacy"))
    cfg = MODE_CONFIGS[mode]
    remote_subdir = str(cfg["remote_subdir"])
    remote_out_dir = f"{MODAL_REMOTE_WORK_ROOT}/{remote_subdir}"
    sub_action = str(args.sub_action)
    action_tag = f"{cfg['action_prefix']}_{sub_action}"
    spa_argv = _build_remote_spa_argv(args)
    decl_pin = str(getattr(args, "declared_backend_pin", "partial_fla_only"))
    if "--declared-backend-pin" not in spa_argv:
        spa_argv.extend(["--declared-backend-pin", decl_pin])
    est_max_cost_usd = round(float(args.timeout_s) * RATE_USD_PER_S + OVERHEAD_USD, 6)

    receipt_gate: dict[str, Any] | None = None
    receipt_payload_for_remote: dict[str, Any] | None = None
    if mode == "clean-rerun" and sub_action == "run_phase1_5":
        receipt_arg = getattr(args, "receipt_path", None)
        if receipt_arg:
            rp = Path(str(receipt_arg))
            if not rp.is_absolute():
                rp = repo / rp
        else:
            rp = repo / "research" / "stage14_open_signal" / "results_phase1_5_dev_micro" / PHASE1_5_DEFAULT_RECEIPT_FILENAME
        cur_prov = collect_phase1_5_provenance(
            repo_root=repo,
            model_id=PINNED_MODEL_ID,
            revision=PINNED_REVISION,
            split_namespace="phase1_5_clean_v2",
            dev_split="phase1_5_v2_dev",
            sealed_split="phase1_5_v2_sealed",
            probe_train_split="phase1_5_v2_probe_train",
            declared_backend_pin=decl_pin,
            enforce_runtime_pins=False,
        )
        receipt_gate = verify_clean_rerun_receipt(rp, current_provenance=cur_prov)
        if (not args.dry_run) and (not receipt_gate["passed"]):
            raise RuntimeError(
                f"Modal clean-rerun refused ($0.00 GPU spend): dev_micro receipt failed ({rp}): "
                f"{receipt_gate.get('reason')}"
            )
        if receipt_gate["passed"] and rp.is_file():
            receipt_payload_for_remote = json.loads(rp.read_text(encoding="utf-8"))

    if args.dry_run:
        plan = {
            "schema": "phase1_5_modal_dry_run_v1",
            "mode": mode,
            "sub_action": sub_action,
            "action_tag": action_tag,
            "gpu": args.gpu,
            "allowed_gpus": list(ALLOWED_GPUS),
            "rate_usd_per_s": RATE_USD_PER_S,
            "overhead_usd": OVERHEAD_USD,
            "timeout_s": int(args.timeout_s),
            "est_max_cost_usd": est_max_cost_usd,
            "delta_cap_usd": float(args.delta_cap_usd),
            "billing_cap_usd": float(args.billing_cap_usd),
            "amp_allowed": bool(cfg["amp_allowed"]),
            "sealed_split": cfg["sealed_split"],
            "app_name": args.app_name,
            "work_volume": args.work_volume,
            "hf_volume": args.hf_volume,
            "remote_out_dir": remote_out_dir,
            "stack_pins": EXPECTED_STACK_PINS,
            "causal_conv1d_installed": False,
            "allowed_sync_suffixes": [".json", ".md"],
            "max_sync_file_bytes": MAX_SYNC_FILE_BYTES,
            "concurrency": 0,
            "max_containers": 1,
            "single_use_containers": True,
            "retries": 0,
            "serialized": False,
            "include_source": False,
            "receipt_gate": receipt_gate,
            "out_dir_rel": repo_rel_posix(out_dir, repo) if out_dir.is_relative_to(repo) else out_dir.name,
            "spa_argv": spa_argv,
        }
        print(_sanitize_text_and_emails(json.dumps(plan, indent=2)), flush=True)
        return 0

    out_dir.mkdir(parents=True, exist_ok=True)
    modal_exe = resolve_modal_exe()
    modal_mod = _import_modal()
    work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)
    hf_vol = modal_mod.Volume.from_name(args.hf_volume, create_if_missing=False)

    if sub_action == "sync_outputs_only":
        sync_res = _sync_outputs_from_volume(
            work_vol=work_vol, out_dir=out_dir, remote_results_subdir=remote_subdir
        )
        write_sanitized_json(out_dir / f"{cfg['action_prefix']}_sync_outputs_report.json", sync_res)
        return 0

    ckpt_local = _locate_local_stage14b_checkpoint(repo, str(args.checkpoint or ""))
    ckpt_sha = _sha256_file(ckpt_local)
    exp_sha = str(args.expected_sha256 or "").strip()
    if exp_sha and ckpt_sha != exp_sha:
        raise RuntimeError(f"Local checkpoint SHA-256 mismatch: {ckpt_sha} != {exp_sha}")

    asset_specs = [
        {
            "key": "stage14b_full_final",
            "local_path": ckpt_local,
            "remote_rel": "inputs/stage14b_full_final.pt",
            "sha256": ckpt_sha,
            "size_bytes": int(ckpt_local.stat().st_size),
        }
    ]
    sync_assets_res = _sync_assets_to_volume(
        work_vol=work_vol, asset_specs=asset_specs, force=bool(args.force_sync_assets)
    )
    if sub_action == "sync_checkpoint":
        write_sanitized_json(out_dir / f"{cfg['action_prefix']}_sync_checkpoint_report.json", sync_assets_res)
        return 0

    billing_before = _check_modal_billing_guardrail(
        modal_exe,
        cap_usd=float(args.billing_cap_usd),
        delta_cap_usd=float(args.delta_cap_usd),
    )

    payload = {
        "mode": mode,
        "sub_action": sub_action,
        "action_tag": action_tag,
        "remote_out_dir": remote_out_dir,
        "remote_results_subdir": remote_subdir,
        "work_volume": args.work_volume,
        "hf_volume": args.hf_volume,
        "checkpoint_remote_rel": "inputs/stage14b_full_final.pt",
        "expected_sha256": exp_sha,
        "model_id": PINNED_MODEL_ID,
        "revision": PINNED_REVISION,
        "spa_argv": spa_argv,
        "receipt_content": receipt_payload_for_remote,
    }
    image = _build_phase1_5_modal_image(repo, modal_mod=modal_mod)
    app = modal_mod.App(args.app_name)
    modal_gpu_fn = app.function(
        image=image,
        gpu=args.gpu,
        timeout=int(args.timeout_s),
        retries=0,
        max_containers=1,
        single_use_containers=True,
        volumes={
            MODAL_REMOTE_HF_ROOT: hf_vol,
            MODAL_REMOTE_WORK_ROOT: work_vol,
        },
        serialized=False,
        include_source=False,
        name="_modal_gpu_entry",
    )(_modal_gpu_entry)

    started_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    remote_res: dict[str, Any] | None = None
    remote_exc_repr: str | None = None
    try:
        with modal_mod.enable_output():
            with app.run():
                remote_res = modal_gpu_fn.remote(payload)
    except Exception as exc:
        remote_exc_repr = repr(exc)
        print(f"[MODAL-PHASE1.5] Remote execution raised: {remote_exc_repr}", flush=True)
    finally:
        sync_back = _sync_outputs_from_volume(
            work_vol=work_vol, out_dir=out_dir, remote_results_subdir=remote_subdir
        )

    remote_rc = (
        int(remote_res["overall_rc"])
        if isinstance(remote_res, Mapping) and remote_res.get("overall_rc") is not None
        else None
    )
    container_check = _check_zero_lingering_containers(modal_exe, app_name=args.app_name)
    billing_after = _parse_modal_billing_summary(
        _run_modal_cli_json(modal_exe, ["billing", "summary", "--json"], timeout_s=60)
    )
    compute_delta_usd = round(
        float(billing_after["compute_spend_usd"]) - float(billing_before["compute_spend_usd"]),
        6,
    )
    delta_within_cap = bool(compute_delta_usd <= float(args.delta_cap_usd) + 1e-6)
    billing_after_within_cap = bool(
        float(billing_after["compute_spend_usd"]) < float(args.billing_cap_usd)
        and float(billing_after["billed_cost_usd"]) < float(args.billing_cap_usd)
    )

    all_ok = (
        remote_exc_repr is None
        and remote_rc == 0
        and bool(container_check.get("clean", False))
        and delta_within_cap
        and billing_after_within_cap
    )
    rc = 0 if all_ok else (remote_rc if (remote_rc is not None and remote_rc != 0) else 1)
    meta_out = {
        "schema": "phase1_5_modal_launcher_meta_v1",
        "mode": mode,
        "sub_action": sub_action,
        "action_tag": action_tag,
        "gpu": args.gpu,
        "timeout_s": int(args.timeout_s),
        "delta_cap_usd": float(args.delta_cap_usd),
        "billing_cap_usd": float(args.billing_cap_usd),
        "remote_out_dir": remote_out_dir,
        "sealed_split": cfg["sealed_split"],
        "compute_delta_usd": compute_delta_usd,
        "delta_within_cap": delta_within_cap,
        "billing_after_within_cap": billing_after_within_cap,
        "started_utc": started_utc,
        "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "remote_rc": remote_rc,
        "remote_exception": remote_exc_repr,
        "downloaded_results": sync_back["downloaded_results"],
        "skipped_files": sync_back["skipped_files"],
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
        print(f"[MODAL-PHASE1.5] Invalid arguments: {exc}", flush=True)
        return 2
    return _run_modal_phase1_5(args)


if __name__ == "__main__":
    if __package__ in (None, "") or _modal_gpu_entry.__module__ != "research.stage14_open_signal.launch_modal_phase1_5":
        _pkg_mod = importlib.import_module("research.stage14_open_signal.launch_modal_phase1_5")
        raise SystemExit(_pkg_mod.main())
    raise SystemExit(main())
