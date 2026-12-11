"""Zero-Leak Modal NVIDIA L4 BF16 Launcher for EM-FloatFormer Phase 2 SSL Screen & Eval.

Combines:
  - ``launch_modal_phase1_5.py``'s 100%-cached base image layer chain
    (``debian_slim("3.13")`` -> ``apt_install("gcc", "libc6-dev")`` ->
    ``torch==2.14.1+cu130`` -> ``transformers==5.24.0`` stack ->
    ``fla-core==0.6.1`` / ``flash-linear-attention==0.6.1`` -> exact ``.env(...)``)
    so Modal hits 100% cached image layers with zero pip rebuilds;
  - Strict non-LLM volume isolation: mounts ONLY ``stage15-open-signal-work`` at
    ``/vol_work`` (NEVER mounts ``qwen3-model-cache``; rejects legacy volumes and
    ``qwen3-model-cache`` as ``--work-volume``);
  - ``launch_colab_phase2.py``'s exact 11-stage Phase 2 SSL + ``phase2_eval`` DAG,
    SHA-256 ``--resume`` skip guards, simplicity-first winner selection, and Seed-2
    verification;
  - Strict ``L4``-only BF16 + ``allow_tf32=False`` hardware locks, ``OMP_NUM_THREADS=1`` /
    ``MKL_NUM_THREADS=1``, ``<= $1.50`` per-run ``BudgetLedger`` wall/cost halts with
    incremental ``work_vol.commit()`` at every 512-step checkpoint and sub-step,
    pre/post ``modal billing summary --json`` guardrails (``< $27.50`` soft cap),
    zero lingering containers, and hygiene-filtered ``.json``/``.md``-only output sync.
"""
from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import gc
import hashlib
import importlib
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
from typing import Any, Callable, Mapping, Sequence

if __package__ in (None, ""):
    _pkg_root = str(Path(__file__).resolve().parents[2])
    if _pkg_root not in sys.path:
        sys.path.insert(0, _pkg_root)
    __package__ = "research.stage14_open_signal"

from .colab_utils import repo_rel_posix, sanitize_for_hygiene, sanitize_log_file
from .phase1_option_a_cpu_controls import STAGE14B_EXPECTED_SHA256
from .public_datasets import default_external_cache_dir

# ---------------------------------------------------------------------------
# Locked Phase 2 Modal Constants, Budget Caps & Paths
# ---------------------------------------------------------------------------

ALLOWED_GPUS: tuple[str, ...] = ("L4",)
LEGACY_FORBIDDEN_VOLUMES: frozenset[str] = frozenset(
    {
        "stage4-results",
        "stage3d-results",
        "neural-compiler-results",
    }
)

DEFAULT_APP_NAME = "em-floatformer-phase2-ssl"
DEFAULT_WORK_VOLUME = "stage15-open-signal-work"
DEFAULT_GPU = "L4"
EXPECTED_STAGE14B_FULL_SHA256 = STAGE14B_EXPECTED_SHA256

PHASE2_SUB_ACTIONS: tuple[str, ...] = (
    "sync_assets",
    "step1",
    "step2",
    "step12_eval",
    "step3",
    "step3_eval",
    "step4",
    "step4_eval",
    "seed2",
    "final_eval",
    "full_pipeline",
)
PHASE2_EVAL_SPLITS: tuple[str, ...] = (
    "phase2_promotion",
    "phase2_heldout_tpl",
    "phase2_ssl_eval_proxy",
)

L4_RATE_USD_PER_HR = 0.80
EFFECTIVE_RATE_USD_PER_S = 0.000236
OVERHEAD_USD = 0.06
MAX_DELTA_CAP_USD = 1.50
DEFAULT_DELTA_CAP_USD = 1.50
DEFAULT_BILLING_CAP_USD = 27.50
MIN_TIMEOUT_S = 60
DEFAULT_TIMEOUT_S = 6000
MAX_TIMEOUT_S = 6100
MAX_SYNC_FILE_BYTES = 5 * 1024 * 1024  # 5 MiB (< 25 MiB CI cap)

MODAL_REMOTE_CODE_ROOT = "/root/work"
MODAL_REMOTE_HF_ROOT = "/vol_hf"  # Kept solely for cached image .env parity; NOT mounted
MODAL_REMOTE_WORK_ROOT = "/vol_work"
MODAL_REMOTE_OUT_DIR = "/vol_work/results_phase2"
MODAL_REMOTE_CKPT_DIR = "/vol_work/checkpoints/phase2_ssl"
MODAL_REMOTE_LOGS_DIR = "/vol_work/checkpoints/phase2_ssl/logs"
MODAL_REMOTE_INPUTS_DIR = "/vol_work/inputs"
MODAL_REMOTE_STAGE14B_CKPT = "/vol_work/inputs/stage14b_full_final.pt"
MODAL_REMOTE_PUBLIC_DIR = "/vol_work/public_datasets"
MODAL_REMOTE_META_DIR = "/vol_work/meta"
MODAL_REMOTE_CONFIG_PATH = "/root/work/research/stage14_open_signal/configs/phase2_ssl_screen.json"

PHASE2_ASSETS_MANIFEST_REL = "meta/phase2_assets_manifest.json"
PHASE1_ASSETS_MANIFEST_REL = "meta/phase1_assets_manifest.json"
OPTION_A_ASSETS_MANIFEST_REL = "meta/phase1_option_a_assets_manifest.json"
PHASE1_5_ASSETS_MANIFEST_REL = "meta/phase1_5_assets_manifest.json"
EXISTING_ASSETS_MANIFEST_RELS: tuple[str, ...] = (
    PHASE1_ASSETS_MANIFEST_REL,
    OPTION_A_ASSETS_MANIFEST_REL,
    PHASE1_5_ASSETS_MANIFEST_REL,
    PHASE2_ASSETS_MANIFEST_REL,
)

MODAL_IMAGE_IGNORE_PATTERNS: tuple[str, ...] = (
    "__pycache__",
    "__pycache__/**",
    ".pytest_cache",
    ".pytest_cache/**",
    "results_stage*",
    "results_stage*/**",
    "results_phase1*",
    "results_phase1*/**",
    "results_phase2",
    "results_phase2/**",
    "results_phase2*",
    "results_phase2*/**",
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
)

STAGE_EST_BATCH_S: dict[str, float] = {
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

_ALL_SEED1_ARMS: tuple[str, ...] = (
    "qr_rho0",
    "const_nuisance",
    "rand_nuisance",
    "shuffled_mismatch",
    "global_recon_only",
    "global_recon_plus_op",
    "local_only_winning_obj",
    "winning_mixed_80_20_real",
)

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
    gu = g.upper()
    if g not in ALLOWED_GPUS or "T4" in gu or "L40" in gu:
        raise ValueError(f"Phase 2 requires NVIDIA L4 BF16 GPU ONLY; got {gpu!r} (allowed: {ALLOWED_GPUS})")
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
    rate_bound = int((float(delta_cap_usd) - OVERHEAD_USD) / EFFECTIVE_RATE_USD_PER_S)
    eff_max = min(MAX_TIMEOUT_S, rate_bound)
    if t < MIN_TIMEOUT_S or t > eff_max:
        raise ValueError(
            f"--timeout-s must satisfy {MIN_TIMEOUT_S} <= timeout_s <= {eff_max} "
            f"(hard ceiling {MAX_TIMEOUT_S}s and delta_cap ${delta_cap_usd:.2f} @ ${EFFECTIVE_RATE_USD_PER_S:.6f}/s + ${OVERHEAD_USD:.2f} overhead), got {t}"
        )
    return t


def _validate_volume_name(work_volume: str) -> str:
    wv = str(work_volume).strip()
    if not wv:
        raise ValueError("--work-volume must be non-empty")
    if wv in LEGACY_FORBIDDEN_VOLUMES or wv == "qwen3-model-cache":
        raise ValueError(f"Refusing forbidden volume for --work-volume: {wv!r}")
    return wv


def _compute_wall_cap_s(timeout_s: int) -> float:
    wall_reserve_s = min(120.0, max(45.0, 0.05 * float(timeout_s)))
    return max(60.0, float(timeout_s) - wall_reserve_s)


# ---------------------------------------------------------------------------
# Modal Cached Image, Pure-Stdlib Sync Image & Billing / Teardown Guards
# ---------------------------------------------------------------------------


def _build_modal_image(repo_root: Path, *, modal_mod: Any = None) -> Any:
    """Build 100%-cached base Modal image matching launch_modal_phase1_5.py:343-372."""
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


def _build_sync_image(*, modal_mod: Any = None) -> Any:
    """Lightweight pure-stdlib CPU image for sync_assets verification."""
    m = modal_mod if modal_mod is not None else _import_modal()
    py_ver = f"{sys.version_info.major}.{sys.version_info.minor}"
    return m.Image.debian_slim(python_version=py_ver).env(
        {"PYTHONUTF8": "1", "PYTHONIOENCODING": "utf-8"}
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
        raise RuntimeError(
            f"modal {' '.join(args)} failed (rc={cp.returncode}): {(cp.stderr or cp.stdout or '').strip()}"
        )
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


def _check_modal_phase2_billing_guardrail(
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
# Volume Asset Reuse, --resume Sync-Up & Hygiene-Filtered Output Sync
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


def _make_modal_verify_assets_callable(
    work_vol_name: str,
    work_remote_root: str = MODAL_REMOTE_WORK_ROOT,
) -> Callable[[list[dict[str, Any]]], dict[str, Any]]:
    """Pure-stdlib isolated remote callable for Phase 2 asset verification (zero research.* globals)."""
    vol_name_str = str(work_vol_name)
    root_str = str(work_remote_root)

    def _modal_verify_phase2_assets_entry(entries: list[dict[str, Any]]) -> dict[str, Any]:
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
            "schema": "phase2_modal_assets_manifest_v1",
            "verified_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "total_files": len(verified_records),
            "total_bytes": sum(int(r["size_bytes"]) for r in verified_records),
            "assets": verified_records,
        }
        meta_dir = w_root / "meta"
        meta_dir.mkdir(parents=True, exist_ok=True)
        manifest_p = meta_dir / "phase2_assets_manifest.json"
        tmp_p = meta_dir / "phase2_assets_manifest.json.tmp"
        tmp_p.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        tmp_p.replace(manifest_p)
        work_vol.commit()
        return manifest

    return _modal_verify_phase2_assets_entry


def _locate_local_stage14b_checkpoint(repo: Path, explicit_path: str = "") -> Path:
    if explicit_path.strip():
        p = Path(explicit_path)
        if not p.is_absolute():
            p = repo / p
        if not p.is_file():
            raise FileNotFoundError(f"Explicit Stage 14B checkpoint not found: {p.name}")
        return p
    ext_cache = default_external_cache_dir(repo)
    for cand in (
        ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt",
        ext_cache / "stage14b_full_final.pt",
    ):
        if cand.is_file():
            return cand
    raise FileNotFoundError("Could not locate local stage14b_full_final.pt in external cache")


def _collect_local_phase2_asset_specs(
    *,
    repo: Path,
    expected_stage14b_sha256: str,
    explicit_ckpt: str = "",
    include_public_datasets: bool = True,
) -> list[dict[str, Any]]:
    ckpt_local = _locate_local_stage14b_checkpoint(repo, explicit_ckpt)
    ckpt_sha = _sha256_file(ckpt_local)
    exp_sha = str(expected_stage14b_sha256 or "").strip()
    if exp_sha and ckpt_sha != exp_sha:
        raise RuntimeError(f"Local Stage 14B checkpoint SHA-256 mismatch: {ckpt_sha} != {exp_sha}")

    specs: list[dict[str, Any]] = [
        {
            "key": "stage14b_full_final",
            "local_path": ckpt_local,
            "remote_rel": "inputs/stage14b_full_final.pt",
            "sha256": ckpt_sha,
            "size_bytes": int(ckpt_local.stat().st_size),
        }
    ]
    if include_public_datasets:
        ext_cache = default_external_cache_dir(repo)
        pub_dir = ext_cache / "public_datasets"
        if pub_dir.is_dir():
            for fp in sorted(pub_dir.iterdir()):
                if not fp.is_file() or fp.name.startswith("."):
                    continue
                if fp.name.startswith("camras_iq_") or fp.name.startswith("cttc_"):
                    specs.append(
                        {
                            "key": f"public_dataset:{fp.name}",
                            "local_path": fp,
                            "remote_rel": f"public_datasets/{fp.name}",
                            "sha256": _sha256_file(fp),
                            "size_bytes": int(fp.stat().st_size),
                        }
                    )
    return specs


def _sync_assets_to_volume(
    *,
    work_vol: Any,
    asset_specs: Sequence[Mapping[str, Any]],
    force: bool = False,
    remote_verify_fn: Callable[[list[dict[str, Any]]], dict[str, Any]] | None = None,
) -> dict[str, Any]:
    remote_sizes = _volume_listdir_map(work_vol, "/", recursive=True)
    manifests = [_read_volume_json_if_exists(work_vol, rel) for rel in EXISTING_ASSETS_MANIFEST_RELS]

    manifest_shas: dict[str, str] = {}
    p2_manifest: dict[str, Any] | None = manifests[-1] if isinstance(manifests[-1], dict) else None
    for mf in manifests:
        if isinstance(mf, Mapping):
            for rec in mf.get("assets", []):
                if rec.get("remote_rel") and rec.get("sha256"):
                    manifest_shas[str(rec["remote_rel"]).lstrip("/")] = str(rec["sha256"])

    to_upload: list[Mapping[str, Any]] = []
    skipped: list[str] = []
    size_matched_unmanifested: list[str] = []
    for spec in asset_specs:
        rel = str(spec["remote_rel"]).lstrip("/")
        exp_sha = str(spec["sha256"])
        exp_size = int(spec["size_bytes"])
        if not force and remote_sizes.get(rel) == exp_size:
            if manifest_shas.get(rel) == exp_sha:
                skipped.append(rel)
                continue
            if rel.startswith("public_datasets/") and rel not in manifest_shas:
                # Already staged on volume with exact byte size; verify SHA remotely without re-uploading 500+ MiB.
                skipped.append(rel)
                size_matched_unmanifested.append(rel)
                continue
        to_upload.append(spec)

    uploaded: list[str] = []
    if to_upload:
        with work_vol.batch_upload(force=True) as batch:
            for spec in to_upload:
                rel = str(spec["remote_rel"]).lstrip("/")
                batch.put_file(str(spec["local_path"]), rel)
                uploaded.append(rel)

    verify_payload = [
        {
            "key": str(s["key"]),
            "remote_rel": str(s["remote_rel"]).lstrip("/"),
            "sha256": str(s["sha256"]),
            "size_bytes": int(s["size_bytes"]),
        }
        for s in asset_specs
    ]
    verified_manifest: dict[str, Any] | None = p2_manifest
    all_in_manifests = all(
        manifest_shas.get(str(s["remote_rel"]).lstrip("/")) == str(s["sha256"])
        for s in asset_specs
    )
    need_remote_verify = bool(uploaded or force or size_matched_unmanifested or not all_in_manifests)
    if need_remote_verify and remote_verify_fn is not None:
        verified_manifest = remote_verify_fn(verify_payload)

    return {
        "total_assets": len(asset_specs),
        "uploaded_count": len(uploaded),
        "skipped_count": len(skipped),
        "uploaded": uploaded,
        "skipped": skipped,
        "size_matched_verified": size_matched_unmanifested,
        "remote_verified": bool(not need_remote_verify or verified_manifest is not None),
        "assets_manifest": verified_manifest,
    }


def _sync_local_resume_state_to_volume(
    *,
    work_vol: Any,
    out_dir: Path,
    ext_ckpt_dir: Path,
) -> dict[str, Any]:
    """Upload local phase2_*.pt checkpoints and reports missing on /vol_work when --resume is set."""
    remote_all = _volume_listdir_map(work_vol, "/", recursive=True)
    uploads: list[tuple[Path, str]] = []
    if ext_ckpt_dir.is_dir():
        for cp in sorted(ext_ckpt_dir.glob("phase2_*.pt")):
            if not cp.is_file():
                continue
            rel = f"checkpoints/phase2_ssl/{cp.name}"
            if remote_all.get(rel) != int(cp.stat().st_size):
                uploads.append((cp, rel))
    if out_dir.is_dir():
        for rp in sorted(out_dir.iterdir()):
            if not rp.is_file() or rp.suffix.lower() not in {".json", ".md"}:
                continue
            if not (
                rp.name.startswith("phase2_")
                or rp.name.startswith("train_summary_")
            ):
                continue
            rel = f"results_phase2/{rp.name}"
            if remote_all.get(rel) != int(rp.stat().st_size):
                uploads.append((rp, rel))

    uploaded_rels: list[str] = []
    if uploads:
        with work_vol.batch_upload(force=True) as batch:
            for lp, rp in uploads:
                batch.put_file(str(lp), rp)
                uploaded_rels.append(rp)
    return {
        "uploaded_count": len(uploaded_rels),
        "uploaded_rels": uploaded_rels,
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
    remote_results_subdir: str = "results_phase2",
) -> dict[str, Any]:
    """Download strictly .json/.md outputs <= 5 MiB, skipping _logs/, .log, .pt, .pth, .ckpt."""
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
        sub_parts = Path(sub_rel).parts if sub_rel else ()
        if not sub_rel or any(part.startswith("_tmp_") or part == "_logs" for part in sub_parts):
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


def _sync_checkpoints_from_volume(
    *,
    work_vol: Any,
    ext_ckpt_dir: Path,
    sync_logs: bool = True,
) -> dict[str, Any]:
    """Download phase2_*.pt checkpoints & container logs strictly into external cache (never repo)."""
    ext_ckpt_dir.mkdir(parents=True, exist_ok=True)
    remote_ckpts = _volume_listdir_map(work_vol, "checkpoints/phase2_ssl", recursive=False)
    manifest_data = _read_volume_json_if_exists(work_vol, "results_phase2/_ckpt_sync_manifest_phase2.json") or {}
    manifest_shas = {
        str(c["filename"]): str(c["sha256"])
        for c in manifest_data.get("checkpoints", [])
        if isinstance(c, Mapping) and c.get("filename") and c.get("sha256")
    }

    synced_ckpts: list[dict[str, Any]] = []
    for rel, sz in sorted(remote_ckpts.items()):
        fname = Path(rel).name
        if not (fname.startswith("phase2_") and fname.endswith(".pt")):
            continue
        dest_p = ext_ckpt_dir / fname
        exp_sha = manifest_shas.get(fname)
        if exp_sha and dest_p.is_file() and _sha256_file(dest_p) == exp_sha:
            synced_ckpts.append(
                {"filename": fname, "sha256": exp_sha, "verified": True, "skipped_already_local": True}
            )
            continue
        if (not exp_sha) and dest_p.is_file() and int(dest_p.stat().st_size) == int(sz):
            synced_ckpts.append(
                {
                    "filename": fname,
                    "sha256": _sha256_file(dest_p),
                    "verified": True,
                    "skipped_already_local": True,
                }
            )
            continue
        _download_volume_file_atomic(work_vol, rel, dest_p)
        act_sha = _sha256_file(dest_p)
        sha_ok = bool(act_sha == exp_sha) if exp_sha else bool(dest_p.is_file() and dest_p.stat().st_size > 0)
        synced_ckpts.append(
            {
                "filename": fname,
                "sha256": act_sha,
                "verified": sha_ok,
                "skipped_already_local": False,
            }
        )

    synced_logs: list[str] = []
    if sync_logs:
        logs_dir = ext_ckpt_dir / "logs"
        remote_logs = _volume_listdir_map(work_vol, "checkpoints/phase2_ssl/logs", recursive=False)
        for rel, _sz in sorted(remote_logs.items()):
            fname = Path(rel).name
            if not fname.endswith(".log"):
                continue
            dest_log = logs_dir / fname
            _download_volume_file_atomic(work_vol, rel, dest_log)
            sanitize_log_file(dest_log)
            raw_txt = dest_log.read_text(encoding="utf-8", errors="replace")
            cleaned_txt = _sanitize_text_and_emails(raw_txt, preserve_json_escapes=False)
            if cleaned_txt != raw_txt:
                dest_log.write_text(cleaned_txt, encoding="utf-8")
            synced_logs.append(fname)

    return {
        "synced_checkpoints": synced_ckpts,
        "synced_logs": synced_logs,
    }


# ---------------------------------------------------------------------------
# In-Container GPU Guard, Resume Inspection & Budgeted 11-Stage Driver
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

    if not torch.cuda.is_available():
        raise RuntimeError("Qualifying CUDA NVIDIA L4 BF16 GPU is required for Phase 2 execution")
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
            f"Phase 2 requires NVIDIA L4 native BF16 GPU (SM>=8.0, non-T4, non-L40); got {dev_name!r} "
            f"(sm={props.major}.{props.minor}, bf16_native={bf16_native})"
        )

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    if torch.backends.cuda.matmul.allow_tf32 or torch.backends.cudnn.allow_tf32:
        raise RuntimeError("Failed to disable TF32 inside container")

    info = {
        "schema": "phase2_modal_gpu_info_v1",
        "gpu_name": dev_name,
        "sm": f"{props.major}.{props.minor}",
        "vram_gb": round(float(props.total_memory) / float(1024**3), 2),
        "bf16_native": bf16_native,
        "tf32_disabled": True,
        "omp_num_threads": os.environ.get("OMP_NUM_THREADS", ""),
        "mkl_num_threads": os.environ.get("MKL_NUM_THREADS", ""),
        "stage14_public_cache_dir": os.environ.get("STAGE14_PUBLIC_CACHE_DIR", ""),
        "python": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
        "torch": str(torch.__version__),
        "cuda": str(getattr(torch.version, "cuda", "") or ""),
    }
    write_sanitized_json(out_dir / f"gpu_info_phase2_{action_tag}.json", info)
    return info


def _ckpt_path(ckpt_dir: Path, arm_name: str, seed_val: int) -> Path:
    return ckpt_dir / f"phase2_{arm_name}_s{int(seed_val)}_exported.pt"


def _resume_ckpt_path(ckpt_dir: Path, arm_name: str, seed_val: int) -> Path:
    return ckpt_dir / f"phase2_{arm_name}_s{int(seed_val)}_resume.pt"


def _expected_ckpt_shas(
    arm_ckpts: Mapping[str, Path],
    *,
    primary_arm: str | None = None,
    seed2_ckpt: Path | None = None,
    stage14b_sha: str | None = None,
) -> dict[str, str] | None:
    out: dict[str, str] = {}
    for k, p in arm_ckpts.items():
        if not p.is_file():
            return None
        out[k] = _sha256_file(p)
    if seed2_ckpt is not None:
        if not primary_arm or not seed2_ckpt.is_file():
            return None
        out[f"{primary_arm}__seed2"] = _sha256_file(seed2_ckpt)
    if stage14b_sha:
        out["__stage14b__"] = str(stage14b_sha)
    return out


def _is_completed_eval_report(
    report_path: Path,
    *,
    expected_eval_split: str,
    expected_report_stem: str,
    required_arms: Sequence[str],
    required_ckpts: Sequence[Path],
    expected_primary_arm: str | None = None,
    expected_ckpt_sha256s: Mapping[str, str] | None = None,
    require_seed2: bool = False,
    require_dev_transfer: bool = False,
) -> bool:
    if not report_path.is_file():
        return False
    if any(not p.is_file() for p in required_ckpts):
        return False
    try:
        rep = json.loads(report_path.read_text(encoding="utf-8"))
    except Exception:
        return False
    if not isinstance(rep, dict):
        return False
    if rep.get("schema") != "phase2_promotion_report_v1":
        return False
    if rep.get("eval_split") != expected_eval_split:
        return False
    if rep.get("report_stem") not in (None, expected_report_stem):
        return False
    if not rep.get("verdict"):
        return False
    rep_primary = rep.get("primary_arm")
    if not isinstance(rep_primary, str) or not rep_primary.strip():
        return False
    if expected_primary_arm is not None and rep_primary != expected_primary_arm:
        return False
    rep_shas = rep.get("evaluated_ckpt_sha256s")
    if not isinstance(rep_shas, dict) or not rep_shas:
        return False
    if require_seed2 and f"{rep_primary}__seed2" not in rep_shas:
        return False
    if expected_ckpt_sha256s is not None:
        for ck_key, ck_sha in expected_ckpt_sha256s.items():
            if not isinstance(ck_sha, str) or not ck_sha:
                return False
            if rep_shas.get(ck_key) != ck_sha:
                return False
    if required_ckpts:
        rep_sha_vals = {str(v) for v in rep_shas.values() if isinstance(v, str)}
        for p in required_ckpts:
            if _sha256_file(p) not in rep_sha_vals:
                return False
    if require_seed2 and (bool(rep.get("seed2_skipped", False)) or rep.get("verdict") == "SINGLE_SEED_SCREEN_ONLY"):
        return False
    if require_dev_transfer and not isinstance(rep.get("dev_real_transfer"), dict):
        return False
    pp_file = rep.get("per_pair_records_file")
    if isinstance(pp_file, str) and pp_file.strip():
        if "/" in pp_file or "\\" in pp_file or ".." in pp_file:
            return False
        if not (report_path.parent / pp_file).is_file():
            return False
        if not report_path.with_suffix(".md").is_file():
            return False
    arm_results = rep.get("arm_results")
    if not isinstance(arm_results, dict) or not arm_results:
        return False
    for a in required_arms:
        if a not in arm_results or not isinstance(arm_results.get(a), dict):
            return False
    return True


def _is_pretrain_arm_completed(
    *,
    arm_name: str,
    seed_val: int,
    out_dir: Path,
    ckpt_dir: Path,
    expected_total_steps: int,
    is_control: bool = False,
) -> bool:
    exp_p = _ckpt_path(ckpt_dir, arm_name, seed_val)
    if not exp_p.is_file():
        return False
    if is_control:
        return True
    sum_p = out_dir / f"train_summary_{arm_name}_s{int(seed_val)}.json"
    res_p = _resume_ckpt_path(ckpt_dir, arm_name, seed_val)
    if not sum_p.is_file() or not res_p.is_file():
        return False
    try:
        sum_obj = json.loads(sum_p.read_text(encoding="utf-8"))
    except Exception:
        return False
    return (
        isinstance(sum_obj, Mapping)
        and int(sum_obj.get("total_steps", -1)) == int(expected_total_steps)
        and str(sum_obj.get("exported_checkpoint", "")) == exp_p.name
    )


def _is_step1_completed(*, out_dir: Path, ckpt_dir: Path, enc_seed_1: int, expected_total_steps: int) -> bool:
    for ctrl in ("qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch"):
        if not _is_pretrain_arm_completed(
            arm_name=ctrl,
            seed_val=enc_seed_1,
            out_dir=out_dir,
            ckpt_dir=ckpt_dir,
            expected_total_steps=0,
            is_control=True,
        ):
            return False
    return _is_pretrain_arm_completed(
        arm_name="global_recon_only",
        seed_val=enc_seed_1,
        out_dir=out_dir,
        ckpt_dir=ckpt_dir,
        expected_total_steps=expected_total_steps,
        is_control=False,
    )


def _build_pretrain_cli_argv(
    *,
    cfg_path: str,
    s14b_ckpt: str,
    out_dir: Path,
    ckpt_dir: Path,
    public_cache_dir: Path,
    step_name: str,
    arm_name: str | None = None,
    win_op_losses: bool | None = None,
    win_encoder_mode: str | None = None,
    win_real_rf_mix: bool | None = None,
    resume: bool = False,
) -> list[str]:
    av = [
        "--config", str(cfg_path),
        "--stage14b-ckpt", str(s14b_ckpt),
        "--output-dir", str(out_dir),
        "--ckpt-dir", str(ckpt_dir),
        "--public-cache-dir", str(public_cache_dir),
        "--step", str(step_name),
        "--device", "cuda",
    ]
    if arm_name:
        av.extend(["--arm", str(arm_name)])
    if win_op_losses is not None:
        av.append("--win-op-losses" if win_op_losses else "--no-win-op-losses")
    if win_encoder_mode is not None:
        av.extend(["--win-encoder-mode", str(win_encoder_mode)])
    if win_real_rf_mix is not None:
        av.append("--win-real-rf-mix" if win_real_rf_mix else "--no-win-real-rf-mix")
    if resume:
        av.append("--resume")
    return av


def _build_eval_cli_argv(
    *,
    cand_s1: Path,
    cand_s2: Path | None,
    s14b_ckpt: str,
    expected_sha256: str,
    out_dir: Path,
    public_cache_dir: Path,
    extra_arms: Sequence[str],
    eval_split: str,
    report_stem: str,
    skip_seed2: bool,
    eval_dev_transfer: bool = False,
    arm_cache_dir: Path | None = None,
    resume: bool = False,
    repo_root: str = MODAL_REMOTE_CODE_ROOT,
) -> list[str]:
    av = [
        "--candidate-ckpt", str(cand_s1),
        "--stage14b-ckpt", str(s14b_ckpt),
        "--expected-stage14b-sha256", str(expected_sha256),
        "--output-dir", str(out_dir),
        "--eval-split", str(eval_split),
        "--report-stem", str(report_stem),
        "--public-cache-dir", str(public_cache_dir),
        "--repo-root", str(repo_root),
        "--device", "cuda",
    ]
    if cand_s2 is not None:
        av.extend(["--candidate-seed2-ckpt", str(cand_s2)])
    if skip_seed2:
        av.append("--skip-seed2")
    if eval_dev_transfer:
        av.append("--eval-dev-real-transfer")
    if arm_cache_dir is not None:
        av.extend(["--arm-cache-dir", str(arm_cache_dir)])
    if resume:
        av.append("--resume")
    if extra_arms:
        av.append("--extra-candidate-ckpts")
        av.extend(str(spec) for spec in extra_arms)
    return av


def _planned_stages_for_sub_action(
    sub_action: str,
    *,
    eval_split: str = "all",
) -> list[str]:
    if sub_action == "sync_assets":
        return ["sync_assets"]
    if sub_action == "final_eval":
        if eval_split == "all":
            return [
                "final_eval_phase2_promotion",
                "final_eval_phase2_heldout_tpl",
                "final_eval_phase2_ssl_eval_proxy",
            ]
        return [f"final_eval_{eval_split}"]
    if sub_action == "full_pipeline":
        return [
            "step1",
            "step2",
            "step12_eval",
            "step3",
            "step3_eval",
            "step4",
            "step4_eval",
            "seed2",
            "final_eval_phase2_promotion",
            "final_eval_phase2_heldout_tpl",
            "final_eval_phase2_ssl_eval_proxy",
        ]
    return [sub_action]


def _execute_remote_phase2_impl(run_payload: Mapping[str, Any], *, work_vol: Any) -> dict[str, Any]:
    t_container_start = time.monotonic()

    # Enforce thread and cache env locks BEFORE importing numerical/dataset modules
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    os.environ["STAGE14_PUBLIC_CACHE_DIR"] = str(run_payload.get("work_root", MODAL_REMOTE_WORK_ROOT))
    os.environ["TOKENIZERS_PARALLELISM"] = "false"
    os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
    os.environ["PYTHONUTF8"] = "1"
    os.environ["PYTHONIOENCODING"] = "utf-8"

    if work_vol is not None:
        work_vol.reload()

    code_root = Path(str(run_payload.get("code_root", MODAL_REMOTE_CODE_ROOT)))
    if str(code_root) not in sys.path:
        sys.path.insert(0, str(code_root))

    from . import phase2_eval as p2_eval
    from . import phase2_ssl_pretrain as p2_pre
    from .phase1_5_host_spa import BudgetLedger

    work_root = Path(str(run_payload.get("work_root", MODAL_REMOTE_WORK_ROOT)))
    out_dir = Path(str(run_payload.get("remote_out_dir") or (work_root / "results_phase2")))
    ckpt_dir = Path(str(run_payload.get("remote_ckpt_dir") or (work_root / "checkpoints" / "phase2_ssl")))
    logs_dir = Path(str(run_payload.get("remote_logs_dir") or (ckpt_dir / "logs")))
    pub_dir = Path(str(run_payload.get("remote_public_dir") or (work_root / "public_datasets")))
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    logs_dir.mkdir(parents=True, exist_ok=True)
    pub_dir.mkdir(parents=True, exist_ok=True)

    # Verify STAGE14_PUBLIC_CACHE_DIR matches public_datasets.py's directory convention
    resolved_pub_dir = (default_external_cache_dir() / "public_datasets").resolve()
    if resolved_pub_dir != pub_dir.resolve():
        raise RuntimeError(
            f"STAGE14_PUBLIC_CACHE_DIR mismatch: default_external_cache_dir()/public_datasets={resolved_pub_dir} != {pub_dir.resolve()}"
        )

    sub_action = str(run_payload.get("sub_action", "full_pipeline"))
    action_tag = str(run_payload.get("action_tag", f"phase2_{sub_action}"))
    resume_flag = bool(run_payload.get("resume", False))
    cfg_path = str(run_payload.get("cfg_remote_path", MODAL_REMOTE_CONFIG_PATH))
    s14b_ckpt_str = str(run_payload.get("stage14b_remote_path", MODAL_REMOTE_STAGE14B_CKPT))
    exp_s14b_sha = str(run_payload.get("expected_sha256", EXPECTED_STAGE14B_FULL_SHA256)).strip()
    eval_split_opt = str(run_payload.get("eval_split", "all"))

    tmp_dir = Path("/tmp") if Path("/tmp").is_dir() else Path(tempfile.gettempdir())
    tmp_log_p = tmp_dir / f"phase2_{action_tag}.log"
    remote_log_p = logs_dir / f"phase2_{action_tag}.log"

    def _copy_tmp_log_and_commit(reason: str, *, log_fp: Any = None) -> None:
        if log_fp is not None and not getattr(log_fp, "closed", True):
            log_fp.flush()
        if tmp_log_p.is_file():
            logs_dir.mkdir(parents=True, exist_ok=True)
            tmp_copy = logs_dir / f"_tmp_phase2_{action_tag}.log"
            tmp_copy.write_bytes(tmp_log_p.read_bytes())
            tmp_copy.replace(remote_log_p)
        if work_vol is not None:
            try:
                work_vol.commit()
            except Exception as exc:
                print(f"[MODAL-PHASE2-{action_tag}] WARN work_vol.commit({reason}) failed: {exc!r}", flush=True)

    delta_cap_usd = float(run_payload.get("delta_cap_usd", DEFAULT_DELTA_CAP_USD))
    rate_usd_per_s = float(run_payload.get("rate_usd_per_s", EFFECTIVE_RATE_USD_PER_S))
    overhead_usd = float(run_payload.get("overhead_usd", OVERHEAD_USD))
    wall_cap_s = float(run_payload.get("wall_cap_s", _compute_wall_cap_s(DEFAULT_TIMEOUT_S)))

    ledger = BudgetLedger(
        max_budget_usd=delta_cap_usd,
        rate_usd_per_s=rate_usd_per_s,
        overhead_usd=overhead_usd,
        max_wall_time_s=wall_cap_s,
    )

    planned_stages = _planned_stages_for_sub_action(sub_action, eval_split=eval_split_opt)
    completed_stages: list[str] = []
    skipped_resume_stages: list[str] = []
    budget_halted_resumable = False
    halted_before_stage: str | None = None
    overall_rc = 1
    gpu_info: dict[str, Any] = {}
    ckpt_manifest: dict[str, Any] = {}

    with tmp_log_p.open("w", encoding="utf-8", errors="replace") as log_fp:
        tee_out = _TeeStream(sys.stdout, log_fp)
        tee_err = _TeeStream(sys.stderr, log_fp)
        with contextlib.redirect_stdout(tee_out), contextlib.redirect_stderr(tee_err):
            orig_torch_save = p2_pre.torch.save
            orig_export_ckpt = p2_pre.export_phase2_encoder_checkpoint
            orig_write_p2_json = p2_pre.write_phase2_sanitized_json
            orig_diag_fn = p2_pre.compute_representation_diagnostics
            orig_write_p1_json = p2_eval.write_phase1_sanitized_json
            orig_on_arm_complete = getattr(p2_eval, "on_arm_complete", None)
            known_resume_mtimes: dict[str, int] = {}

            def _commit_if_new_resume_ckpt() -> None:
                changed = False
                for rp in ckpt_dir.glob("phase2_*_resume.pt"):
                    try:
                        ns = int(rp.stat().st_mtime_ns)
                    except OSError:
                        continue
                    if known_resume_mtimes.get(rp.name) != ns:
                        known_resume_mtimes[rp.name] = ns
                        changed = True
                if changed:
                    _copy_tmp_log_and_commit("resume_ckpt_persisted", log_fp=log_fp)

            def _wrapped_torch_save(*args: Any, **kwargs: Any) -> Any:
                res = orig_torch_save(*args, **kwargs)
                _copy_tmp_log_and_commit("torch_save", log_fp=log_fp)
                return res

            def _wrapped_export_ckpt(*args: Any, **kwargs: Any) -> Any:
                res = orig_export_ckpt(*args, **kwargs)
                _commit_if_new_resume_ckpt()
                _copy_tmp_log_and_commit("export_ckpt", log_fp=log_fp)
                return res

            def _wrapped_write_p2_json(*args: Any, **kwargs: Any) -> Any:
                res = orig_write_p2_json(*args, **kwargs)
                _copy_tmp_log_and_commit("pretrain_json", log_fp=log_fp)
                return res

            def _wrapped_diag_fn(*args: Any, **kwargs: Any) -> Any:
                _commit_if_new_resume_ckpt()
                return orig_diag_fn(*args, **kwargs)

            def _wrapped_write_p1_json(*args: Any, **kwargs: Any) -> Any:
                res = orig_write_p1_json(*args, **kwargs)
                _copy_tmp_log_and_commit("eval_json", log_fp=log_fp)
                return res

            def _wrapped_on_arm_complete(*args: Any, **kwargs: Any) -> Any:
                _copy_tmp_log_and_commit("arm_eval_complete", log_fp=log_fp)
                if callable(orig_on_arm_complete):
                    return orig_on_arm_complete(*args, **kwargs)
                return None

            def _invoke_pretrain(argv: list[str]) -> None:
                rc_sub = p2_pre.main(argv)
                if rc_sub is not None and int(rc_sub) != 0:
                    raise RuntimeError(f"phase2_ssl_pretrain failed with rc={rc_sub}")
                _commit_if_new_resume_ckpt()

            def _invoke_eval(argv: list[str]) -> None:
                rc_sub = p2_eval.main(argv)
                if rc_sub is not None and int(rc_sub) != 0:
                    raise RuntimeError(f"phase2_eval failed with rc={rc_sub}")

            def _check_budget_or_halt(stage_name: str, est_batch_s: float) -> bool:
                nonlocal budget_halted_resumable, halted_before_stage
                elapsed_s = max(0.0, time.monotonic() - t_container_start)
                allowed, proj_cost = ledger.can_start_batch(
                    stage_name,
                    elapsed_s=elapsed_s,
                    est_batch_s=float(est_batch_s),
                )
                if not allowed:
                    budget_halted_resumable = True
                    halted_before_stage = stage_name
                    print(
                        f"[MODAL-PHASE2-{action_tag}] BudgetLedger halted before stage={stage_name}: "
                        f"elapsed_s={elapsed_s:.1f} est_batch_s={est_batch_s:.1f} "
                        f"proj_cost=${proj_cost:.4f} cap=${delta_cap_usd:.2f} wall_cap={wall_cap_s:.1f}s",
                        flush=True,
                    )
                    return False
                return True

            def _write_run_state() -> None:
                rem = [s for s in planned_stages if s not in completed_stages]
                state_obj = {
                    "schema": "phase2_modal_run_state_v1",
                    "action_tag": action_tag,
                    "sub_action": sub_action,
                    "resume": resume_flag,
                    "budget_halted_resumable": budget_halted_resumable,
                    "halted_before_stage": halted_before_stage,
                    "completed_stages": list(completed_stages),
                    "skipped_resume_stages": list(skipped_resume_stages),
                    "remaining_stages": rem,
                    "budget_ledger": ledger.to_dict(
                        final_elapsed_s=max(0.0, time.monotonic() - t_container_start)
                    ),
                    "updated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                }
                write_sanitized_json(out_dir / "phase2_modal_run_state.json", state_obj)

            try:
                p2_pre.torch.save = _wrapped_torch_save
                p2_pre.export_phase2_encoder_checkpoint = _wrapped_export_ckpt
                p2_pre.write_phase2_sanitized_json = _wrapped_write_p2_json
                p2_pre.compute_representation_diagnostics = _wrapped_diag_fn
                p2_eval.write_phase1_sanitized_json = _wrapped_write_p1_json
                p2_eval.on_arm_complete = _wrapped_on_arm_complete

                print(
                    f"[MODAL-PHASE2-{action_tag}] Starting sub_action={sub_action} resume={resume_flag} "
                    f"OMP={os.environ.get('OMP_NUM_THREADS')} MKL={os.environ.get('MKL_NUM_THREADS')}",
                    flush=True,
                )
                gpu_info = _assert_container_l4_bf16_gpu(out_dir=out_dir, action_tag=action_tag)
                _copy_tmp_log_and_commit("gpu_info", log_fp=log_fp)

                s14b_p = Path(s14b_ckpt_str)
                if not s14b_p.is_file():
                    raise FileNotFoundError(f"Missing remote Stage 14B checkpoint: {s14b_p.name}")
                act_s14b_sha = _sha256_file(s14b_p)
                if exp_s14b_sha and act_s14b_sha != exp_s14b_sha:
                    raise RuntimeError(f"Remote Stage 14B SHA-256 mismatch: {act_s14b_sha} != {exp_s14b_sha}")

                cfg = p2_pre.load_phase2_ssl_config(cfg_path)
                enc_seed_1 = int(cfg["seeds"]["enc_seed_1"])
                enc_seed_2 = int(cfg["seeds"]["enc_seed_2"])
                expected_total_steps = int(cfg["training"]["total_steps"])

                win_op_override = run_payload.get("win_op_losses")
                win_enc_override = run_payload.get("win_encoder_mode")
                win_mix_override = run_payload.get("win_real_rf_mix")

                def _resolve_win_op() -> bool:
                    if win_op_override is not None:
                        return bool(win_op_override)
                    r12 = out_dir / "phase2_step12_screen_report.json"
                    if not r12.is_file():
                        raise FileNotFoundError(
                            "phase2_step12_screen_report.json missing (pass --win-op-losses/--no-win-op-losses or run step12_eval first)"
                        )
                    return bool(p2_eval.select_phase2_step_winner_from_report(r12, step="step2"))

                def _resolve_win_enc(win_op: bool) -> str:
                    if win_enc_override is not None:
                        return str(win_enc_override)
                    r3 = out_dir / "phase2_step3_screen_report.json"
                    if not r3.is_file():
                        raise FileNotFoundError(
                            "phase2_step3_screen_report.json missing (pass --win-encoder-mode or run step3_eval first)"
                        )
                    return str(
                        p2_eval.select_phase2_step_winner_from_report(
                            r3, step="step3", win_op_losses=win_op
                        )
                    )

                def _resolve_win_mix(win_op: bool, win_enc: str) -> bool:
                    if win_mix_override is not None:
                        return bool(win_mix_override)
                    r4 = out_dir / "phase2_step4_screen_report.json"
                    if not r4.is_file():
                        raise FileNotFoundError(
                            "phase2_step4_screen_report.json missing (pass --win-real-rf-mix/--no-win-real-rf-mix or run step4_eval first)"
                        )
                    return bool(
                        p2_eval.select_phase2_step_winner_from_report(
                            r4,
                            step="step4",
                            win_op_losses=win_op,
                            win_encoder_mode=win_enc,
                        )
                    )

                def _run_step1() -> bool:
                    if resume_flag and _is_step1_completed(
                        out_dir=out_dir,
                        ckpt_dir=ckpt_dir,
                        enc_seed_1=enc_seed_1,
                        expected_total_steps=expected_total_steps,
                    ):
                        skipped_resume_stages.append("step1")
                        completed_stages.append("step1")
                        return True
                    if not _check_budget_or_halt("step1", STAGE_EST_BATCH_S["step1"]):
                        return False
                    _invoke_pretrain(
                        _build_pretrain_cli_argv(
                            cfg_path=cfg_path,
                            s14b_ckpt=s14b_ckpt_str,
                            out_dir=out_dir,
                            ckpt_dir=ckpt_dir,
                            public_cache_dir=pub_dir,
                            step_name="step1",
                            resume=resume_flag,
                        )
                    )
                    completed_stages.append("step1")
                    _write_run_state()
                    _copy_tmp_log_and_commit("step1_done", log_fp=log_fp)
                    return True

                def _run_step2() -> bool:
                    if resume_flag and _is_pretrain_arm_completed(
                        arm_name="global_recon_plus_op",
                        seed_val=enc_seed_1,
                        out_dir=out_dir,
                        ckpt_dir=ckpt_dir,
                        expected_total_steps=expected_total_steps,
                    ):
                        skipped_resume_stages.append("step2")
                        completed_stages.append("step2")
                        return True
                    if not _check_budget_or_halt("step2", STAGE_EST_BATCH_S["step2"]):
                        return False
                    _invoke_pretrain(
                        _build_pretrain_cli_argv(
                            cfg_path=cfg_path,
                            s14b_ckpt=s14b_ckpt_str,
                            out_dir=out_dir,
                            ckpt_dir=ckpt_dir,
                            public_cache_dir=pub_dir,
                            step_name="step2",
                            arm_name="global_recon_plus_op",
                            resume=resume_flag,
                        )
                    )
                    completed_stages.append("step2")
                    _write_run_state()
                    _copy_tmp_log_and_commit("step2_done", log_fp=log_fp)
                    return True

                def _run_step12_eval() -> bool:
                    extra_arms = ("qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch", "global_recon_plus_op")
                    req_arms = ["global_recon_only", *extra_arms]
                    req_ckpts = [_ckpt_path(ckpt_dir, a, enc_seed_1) for a in req_arms]
                    exp_shas = _expected_ckpt_shas(
                        {a: _ckpt_path(ckpt_dir, a, enc_seed_1) for a in req_arms},
                        stage14b_sha=act_s14b_sha,
                    )
                    rep_p = out_dir / "phase2_step12_screen_report.json"
                    if resume_flag and _is_completed_eval_report(
                        rep_p,
                        expected_eval_split="phase2_promotion",
                        expected_report_stem="phase2_step12_screen_report",
                        required_arms=req_arms,
                        required_ckpts=req_ckpts,
                        expected_primary_arm="global_recon_only",
                        expected_ckpt_sha256s=exp_shas,
                    ):
                        skipped_resume_stages.append("step12_eval")
                        completed_stages.append("step12_eval")
                        return True
                    if not _check_budget_or_halt("step12_eval", STAGE_EST_BATCH_S["step12_eval"]):
                        return False
                    _invoke_eval(
                        _build_eval_cli_argv(
                            cand_s1=_ckpt_path(ckpt_dir, "global_recon_only", enc_seed_1),
                            cand_s2=None,
                            s14b_ckpt=s14b_ckpt_str,
                            expected_sha256=act_s14b_sha,
                            out_dir=out_dir,
                            public_cache_dir=pub_dir,
                            extra_arms=[f"{a}={_ckpt_path(ckpt_dir, a, enc_seed_1)}" for a in extra_arms],
                            eval_split="phase2_promotion",
                            report_stem="phase2_step12_screen_report",
                            skip_seed2=True,
                            arm_cache_dir=out_dir / "_tmp_phase2_eval_cache",
                            resume=resume_flag,
                            repo_root=str(code_root),
                        )
                    )
                    completed_stages.append("step12_eval")
                    _write_run_state()
                    _copy_tmp_log_and_commit("step12_eval_done", log_fp=log_fp)
                    return True

                def _run_step3() -> tuple[bool, bool | None]:
                    win_op = _resolve_win_op()
                    if resume_flag and _is_pretrain_arm_completed(
                        arm_name="local_only_winning_obj",
                        seed_val=enc_seed_1,
                        out_dir=out_dir,
                        ckpt_dir=ckpt_dir,
                        expected_total_steps=expected_total_steps,
                    ):
                        skipped_resume_stages.append("step3")
                        completed_stages.append("step3")
                        return True, win_op
                    est = STAGE_EST_BATCH_S["step3_op"] if win_op else STAGE_EST_BATCH_S["step3_recon"]
                    if not _check_budget_or_halt("step3", est):
                        return False, win_op
                    _invoke_pretrain(
                        _build_pretrain_cli_argv(
                            cfg_path=cfg_path,
                            s14b_ckpt=s14b_ckpt_str,
                            out_dir=out_dir,
                            ckpt_dir=ckpt_dir,
                            public_cache_dir=pub_dir,
                            step_name="step3",
                            arm_name="local_only_winning_obj",
                            win_op_losses=win_op,
                            resume=resume_flag,
                        )
                    )
                    completed_stages.append("step3")
                    _write_run_state()
                    _copy_tmp_log_and_commit("step3_done", log_fp=log_fp)
                    return True, win_op

                def _run_step3_eval(win_op: bool) -> bool:
                    win_global = "global_recon_plus_op" if win_op else "global_recon_only"
                    extra_arms = (win_global, "qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch")
                    req_arms = ["local_only_winning_obj", *extra_arms]
                    req_ckpts = [_ckpt_path(ckpt_dir, a, enc_seed_1) for a in req_arms]
                    exp_shas = _expected_ckpt_shas(
                        {a: _ckpt_path(ckpt_dir, a, enc_seed_1) for a in req_arms},
                        stage14b_sha=act_s14b_sha,
                    )
                    rep_p = out_dir / "phase2_step3_screen_report.json"
                    if resume_flag and _is_completed_eval_report(
                        rep_p,
                        expected_eval_split="phase2_promotion",
                        expected_report_stem="phase2_step3_screen_report",
                        required_arms=req_arms,
                        required_ckpts=req_ckpts,
                        expected_primary_arm="local_only_winning_obj",
                        expected_ckpt_sha256s=exp_shas,
                    ):
                        skipped_resume_stages.append("step3_eval")
                        completed_stages.append("step3_eval")
                        return True
                    if not _check_budget_or_halt("step3_eval", STAGE_EST_BATCH_S["step3_eval"]):
                        return False
                    _invoke_eval(
                        _build_eval_cli_argv(
                            cand_s1=_ckpt_path(ckpt_dir, "local_only_winning_obj", enc_seed_1),
                            cand_s2=None,
                            s14b_ckpt=s14b_ckpt_str,
                            expected_sha256=act_s14b_sha,
                            out_dir=out_dir,
                            public_cache_dir=pub_dir,
                            extra_arms=[f"{a}={_ckpt_path(ckpt_dir, a, enc_seed_1)}" for a in extra_arms],
                            eval_split="phase2_promotion",
                            report_stem="phase2_step3_screen_report",
                            skip_seed2=True,
                            arm_cache_dir=out_dir / "_tmp_phase2_eval_cache",
                            resume=resume_flag,
                            repo_root=str(code_root),
                        )
                    )
                    completed_stages.append("step3_eval")
                    _write_run_state()
                    _copy_tmp_log_and_commit("step3_eval_done", log_fp=log_fp)
                    return True

                def _run_step4(win_op: bool) -> tuple[bool, str | None]:
                    win_enc = _resolve_win_enc(win_op)
                    if resume_flag and _is_pretrain_arm_completed(
                        arm_name="winning_mixed_80_20_real",
                        seed_val=enc_seed_1,
                        out_dir=out_dir,
                        ckpt_dir=ckpt_dir,
                        expected_total_steps=expected_total_steps,
                    ):
                        skipped_resume_stages.append("step4")
                        completed_stages.append("step4")
                        return True, win_enc
                    est = STAGE_EST_BATCH_S["step4_op"] if win_op else STAGE_EST_BATCH_S["step4_recon"]
                    if not _check_budget_or_halt("step4", est):
                        return False, win_enc
                    _invoke_pretrain(
                        _build_pretrain_cli_argv(
                            cfg_path=cfg_path,
                            s14b_ckpt=s14b_ckpt_str,
                            out_dir=out_dir,
                            ckpt_dir=ckpt_dir,
                            public_cache_dir=pub_dir,
                            step_name="step4",
                            arm_name="winning_mixed_80_20_real",
                            win_op_losses=win_op,
                            win_encoder_mode=win_enc,
                            resume=resume_flag,
                        )
                    )
                    completed_stages.append("step4")
                    _write_run_state()
                    _copy_tmp_log_and_commit("step4_done", log_fp=log_fp)
                    return True, win_enc

                def _run_step4_eval(win_op: bool, win_enc: str) -> bool:
                    win_global = "global_recon_plus_op" if win_op else "global_recon_only"
                    win_synth = "local_only_winning_obj" if win_enc == "local_only" else win_global
                    extra_arms = (win_synth, "qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch")
                    req_arms = ["winning_mixed_80_20_real", *extra_arms]
                    req_ckpts = [_ckpt_path(ckpt_dir, a, enc_seed_1) for a in req_arms]
                    exp_shas = _expected_ckpt_shas(
                        {a: _ckpt_path(ckpt_dir, a, enc_seed_1) for a in req_arms},
                        stage14b_sha=act_s14b_sha,
                    )
                    rep_p = out_dir / "phase2_step4_screen_report.json"
                    if resume_flag and _is_completed_eval_report(
                        rep_p,
                        expected_eval_split="phase2_promotion",
                        expected_report_stem="phase2_step4_screen_report",
                        required_arms=req_arms,
                        required_ckpts=req_ckpts,
                        expected_primary_arm="winning_mixed_80_20_real",
                        expected_ckpt_sha256s=exp_shas,
                        require_dev_transfer=True,
                    ):
                        skipped_resume_stages.append("step4_eval")
                        completed_stages.append("step4_eval")
                        return True
                    if not _check_budget_or_halt("step4_eval", STAGE_EST_BATCH_S["step4_eval"]):
                        return False
                    _invoke_eval(
                        _build_eval_cli_argv(
                            cand_s1=_ckpt_path(ckpt_dir, "winning_mixed_80_20_real", enc_seed_1),
                            cand_s2=None,
                            s14b_ckpt=s14b_ckpt_str,
                            expected_sha256=act_s14b_sha,
                            out_dir=out_dir,
                            public_cache_dir=pub_dir,
                            extra_arms=[f"{a}={_ckpt_path(ckpt_dir, a, enc_seed_1)}" for a in extra_arms],
                            eval_split="phase2_promotion",
                            report_stem="phase2_step4_screen_report",
                            skip_seed2=True,
                            eval_dev_transfer=True,
                            arm_cache_dir=out_dir / "_tmp_phase2_eval_cache",
                            resume=resume_flag,
                            repo_root=str(code_root),
                        )
                    )
                    completed_stages.append("step4_eval")
                    _write_run_state()
                    _copy_tmp_log_and_commit("step4_eval_done", log_fp=log_fp)
                    return True

                def _run_seed2(win_op: bool, win_enc: str) -> tuple[bool, bool | None]:
                    win_mix = _resolve_win_mix(win_op, win_enc)
                    if resume_flag and _is_pretrain_arm_completed(
                        arm_name="winner_seed2",
                        seed_val=enc_seed_2,
                        out_dir=out_dir,
                        ckpt_dir=ckpt_dir,
                        expected_total_steps=expected_total_steps,
                    ):
                        skipped_resume_stages.append("seed2")
                        completed_stages.append("seed2")
                        return True, win_mix
                    est = STAGE_EST_BATCH_S["seed2_op"] if win_op else STAGE_EST_BATCH_S["seed2_recon"]
                    if not _check_budget_or_halt("seed2", est):
                        return False, win_mix
                    _invoke_pretrain(
                        _build_pretrain_cli_argv(
                            cfg_path=cfg_path,
                            s14b_ckpt=s14b_ckpt_str,
                            out_dir=out_dir,
                            ckpt_dir=ckpt_dir,
                            public_cache_dir=pub_dir,
                            step_name="seed2",
                            win_op_losses=win_op,
                            win_encoder_mode=win_enc,
                            win_real_rf_mix=win_mix,
                            resume=resume_flag,
                        )
                    )
                    completed_stages.append("seed2")
                    _write_run_state()
                    _copy_tmp_log_and_commit("seed2_done", log_fp=log_fp)
                    return True, win_mix

                def _run_final_eval(win_op: bool, win_enc: str, win_mix: bool, *, splits_to_run: Sequence[str]) -> bool:
                    win_global = "global_recon_plus_op" if win_op else "global_recon_only"
                    win_synth = "local_only_winning_obj" if win_enc == "local_only" else win_global
                    win_s1_arm = "winning_mixed_80_20_real" if win_mix else win_synth
                    final_extra_arms = [a for a in _ALL_SEED1_ARMS if a != win_s1_arm and _ckpt_path(ckpt_dir, a, enc_seed_1).is_file()]
                    final_extra = [f"{a}={_ckpt_path(ckpt_dir, a, enc_seed_1)}" for a in final_extra_arms]
                    win_s1_ckpt = _ckpt_path(ckpt_dir, win_s1_arm, enc_seed_1)
                    win_s2_ckpt = _ckpt_path(ckpt_dir, "winner_seed2", enc_seed_2)
                    final_req_arms = [win_s1_arm, *final_extra_arms]
                    final_req_ckpts = [win_s1_ckpt, win_s2_ckpt] + [_ckpt_path(ckpt_dir, a, enc_seed_1) for a in final_extra_arms]
                    final_exp_shas = _expected_ckpt_shas(
                        {a: _ckpt_path(ckpt_dir, a, enc_seed_1) for a in final_req_arms},
                        primary_arm=win_s1_arm,
                        seed2_ckpt=win_s2_ckpt,
                        stage14b_sha=act_s14b_sha,
                    )
                    split_defs = [
                        ("phase2_promotion", "phase2_promotion_report", True),
                        ("phase2_heldout_tpl", "phase2_heldout_tpl_report", False),
                        ("phase2_ssl_eval_proxy", "phase2_ssl_eval_proxy_report", False),
                    ]
                    for ev_sp, r_stem, do_dev in split_defs:
                        if ev_sp not in splits_to_run:
                            continue
                        stage_tag = f"final_eval_{ev_sp}"
                        if resume_flag and _is_completed_eval_report(
                            out_dir / f"{r_stem}.json",
                            expected_eval_split=ev_sp,
                            expected_report_stem=r_stem,
                            required_arms=final_req_arms,
                            required_ckpts=final_req_ckpts,
                            expected_primary_arm=win_s1_arm,
                            expected_ckpt_sha256s=final_exp_shas,
                            require_seed2=True,
                            require_dev_transfer=do_dev,
                        ):
                            skipped_resume_stages.append(stage_tag)
                            completed_stages.append(stage_tag)
                            continue
                        if not _check_budget_or_halt(stage_tag, STAGE_EST_BATCH_S[stage_tag]):
                            return False
                        _invoke_eval(
                            _build_eval_cli_argv(
                                cand_s1=win_s1_ckpt,
                                cand_s2=win_s2_ckpt,
                                s14b_ckpt=s14b_ckpt_str,
                                expected_sha256=act_s14b_sha,
                                out_dir=out_dir,
                                public_cache_dir=pub_dir,
                                extra_arms=final_extra,
                                eval_split=ev_sp,
                                report_stem=r_stem,
                                skip_seed2=False,
                                eval_dev_transfer=do_dev,
                                arm_cache_dir=out_dir / "_tmp_phase2_eval_cache",
                                resume=resume_flag,
                                repo_root=str(code_root),
                            )
                        )
                        completed_stages.append(stage_tag)
                        _write_run_state()
                        _copy_tmp_log_and_commit(f"{stage_tag}_done", log_fp=log_fp)

                    if set(splits_to_run) == set(PHASE2_EVAL_SPLITS):
                        summary_obj = {
                            "schema": "phase2_full_pipeline_summary_v1",
                            "win_op_losses": win_op,
                            "win_encoder_mode": win_enc,
                            "win_real_rf_mix": win_mix,
                            "win_s1_arm": win_s1_arm,
                            "win_s2_arm": "winner_seed2",
                            "screen_reports": [
                                "phase2_step12_screen_report.json",
                                "phase2_step3_screen_report.json",
                                "phase2_step4_screen_report.json",
                            ],
                            "final_reports": [f"{stem}.json" for _, stem, _ in split_defs],
                        }
                        write_sanitized_json(out_dir / "phase2_full_pipeline_summary.json", summary_obj)
                    return True

                # Dispatch requested sub-action
                if sub_action == "step1":
                    _run_step1()
                elif sub_action == "step2":
                    _run_step2()
                elif sub_action == "step12_eval":
                    _run_step12_eval()
                elif sub_action == "step3":
                    _run_step3()
                elif sub_action == "step3_eval":
                    _run_step3_eval(_resolve_win_op())
                elif sub_action == "step4":
                    _run_step4(_resolve_win_op())
                elif sub_action == "step4_eval":
                    w_op = _resolve_win_op()
                    _run_step4_eval(w_op, _resolve_win_enc(w_op))
                elif sub_action == "seed2":
                    w_op = _resolve_win_op()
                    _run_seed2(w_op, _resolve_win_enc(w_op))
                elif sub_action == "final_eval":
                    w_op = _resolve_win_op()
                    w_enc = _resolve_win_enc(w_op)
                    w_mix = _resolve_win_mix(w_op, w_enc)
                    splits = list(PHASE2_EVAL_SPLITS) if eval_split_opt == "all" else [eval_split_opt]
                    _run_final_eval(w_op, w_enc, w_mix, splits_to_run=splits)
                elif sub_action == "full_pipeline":
                    if _run_step1() and _run_step2() and _run_step12_eval():
                        w_op = _resolve_win_op()
                        ok3, _ = _run_step3()
                        if ok3 and _run_step3_eval(w_op):
                            ok4, w_enc = _run_step4(w_op)
                            if ok4 and w_enc is not None and _run_step4_eval(w_op, w_enc):
                                ok_s2, w_mix = _run_seed2(w_op, w_enc)
                                if ok_s2 and w_mix is not None:
                                    _run_final_eval(w_op, w_enc, w_mix, splits_to_run=PHASE2_EVAL_SPLITS)
                else:
                    raise ValueError(f"Unsupported sub_action={sub_action!r}")

                _write_run_state()
                overall_rc = 0
            except Exception as exc:
                overall_rc = 1
                print(f"[MODAL-PHASE2-{action_tag}] ERROR: {exc!r}", flush=True)
                traceback.print_exc()
            finally:
                p2_pre.torch.save = orig_torch_save
                p2_pre.export_phase2_encoder_checkpoint = orig_export_ckpt
                p2_pre.write_phase2_sanitized_json = orig_write_p2_json
                p2_pre.compute_representation_diagnostics = orig_diag_fn
                p2_eval.write_phase1_sanitized_json = orig_write_p1_json
                p2_eval.on_arm_complete = orig_on_arm_complete

                ckpt_entries: list[dict[str, Any]] = []
                for cp in sorted(ckpt_dir.glob("phase2_*.pt")):
                    if cp.is_file():
                        ckpt_entries.append(
                            {
                                "filename": cp.name,
                                "size_bytes": int(cp.stat().st_size),
                                "sha256": _sha256_file(cp),
                            }
                        )
                ckpt_manifest = {
                    "schema": "phase2_modal_ckpt_sync_manifest_v1",
                    "action_tag": action_tag,
                    "sub_action": sub_action,
                    "overall_rc": overall_rc,
                    "budget_halted_resumable": budget_halted_resumable,
                    "halted_before_stage": halted_before_stage,
                    "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                    "checkpoints": ckpt_entries,
                }
                write_sanitized_json(out_dir / "_ckpt_sync_manifest_phase2.json", ckpt_manifest)
                gc.collect()
                try:
                    import torch

                    if torch.cuda.is_available():
                        torch.cuda.empty_cache()
                except Exception:
                    pass
                _copy_tmp_log_and_commit("finally", log_fp=log_fp)

    return {
        "overall_rc": overall_rc,
        "action_tag": action_tag,
        "sub_action": sub_action,
        "gpu_info": gpu_info,
        "budget_halted_resumable": budget_halted_resumable,
        "halted_before_stage": halted_before_stage,
        "completed_stages": completed_stages,
        "skipped_resume_stages": skipped_resume_stages,
        "budget_ledger": ledger.to_dict(final_elapsed_s=max(0.0, time.monotonic() - t_container_start)),
        "ckpt_manifest": ckpt_manifest,
    }


def _modal_gpu_entry(run_payload: dict[str, Any]) -> dict[str, Any]:
    """Module-level Modal GPU entrypoint (serialized=False, include_source=False)."""
    modal_mod = _import_modal()
    work_vol_name = str(run_payload.get("work_volume", DEFAULT_WORK_VOLUME))
    work_vol = modal_mod.Volume.from_name(work_vol_name, create_if_missing=False)
    return _execute_remote_phase2_impl(run_payload, work_vol=work_vol)


# ---------------------------------------------------------------------------
# Local CLI, Dry-Run & Orchestration
# ---------------------------------------------------------------------------


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="EM-FloatFormer Phase 2 Modal NVIDIA L4 BF16 Launcher")
    ap.add_argument("--sub-action", type=str, default="full_pipeline", choices=list(PHASE2_SUB_ACTIONS))
    ap.add_argument("--config", type=str, default="research/stage14_open_signal/configs/phase2_ssl_screen.json")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_phase2")
    ap.add_argument("--checkpoint", type=str, default="")
    ap.add_argument("--expected-stage14b-sha256", type=str, default=EXPECTED_STAGE14B_FULL_SHA256)
    ap.add_argument("--gpu", type=str, default=DEFAULT_GPU)
    ap.add_argument("--timeout-s", type=int, default=None)
    ap.add_argument("--delta-cap-usd", type=float, default=DEFAULT_DELTA_CAP_USD)
    ap.add_argument("--billing-cap-usd", type=float, default=DEFAULT_BILLING_CAP_USD)
    ap.add_argument("--work-volume", type=str, default=DEFAULT_WORK_VOLUME)
    ap.add_argument("--app-name", type=str, default=DEFAULT_APP_NAME)
    ap.add_argument("--eval-split", type=str, default="all", choices=[*PHASE2_EVAL_SPLITS, "all"])
    ap.add_argument("--win-op-losses", action=argparse.BooleanOptionalAction, default=None)
    ap.add_argument("--win-encoder-mode", type=str, default=None, choices=("global_4layer", "local_only"))
    ap.add_argument("--win-real-rf-mix", action=argparse.BooleanOptionalAction, default=None)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--skip-billing-check", action="store_true")
    ap.add_argument("--force-sync-assets", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    return ap


def parse_and_validate_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    args.gpu = _validate_gpu_choice(args.gpu)
    args.delta_cap_usd = _validate_delta_cap_usd(args.delta_cap_usd)
    args.billing_cap_usd = _validate_billing_cap_usd(args.billing_cap_usd)
    if args.timeout_s is None:
        rate_bound = int((float(args.delta_cap_usd) - OVERHEAD_USD) / EFFECTIVE_RATE_USD_PER_S)
        args.timeout_s = min(DEFAULT_TIMEOUT_S, rate_bound)
    args.timeout_s = _validate_timeout_s(args.timeout_s, delta_cap_usd=args.delta_cap_usd)
    args.work_volume = _validate_volume_name(args.work_volume)
    args.expected_stage14b_sha256 = str(args.expected_stage14b_sha256 or "").strip()

    is_live_gpu = (not args.dry_run) and (str(args.sub_action) != "sync_assets")
    if is_live_gpu:
        if args.skip_billing_check:
            raise ValueError(f"--skip-billing-check is forbidden on live GPU sub-action {args.sub_action!r}")
        if not args.expected_stage14b_sha256:
            raise ValueError(f"--expected-stage14b-sha256 must be non-empty on live GPU sub-action {args.sub_action!r}")
    return args


def _build_dry_run_plan(args: argparse.Namespace) -> dict[str, Any]:
    from .phase1_5_host_spa import BudgetLedger

    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir

    wall_cap_s = _compute_wall_cap_s(int(args.timeout_s))
    est_max_cost_usd = round(float(args.timeout_s) * EFFECTIVE_RATE_USD_PER_S + OVERHEAD_USD, 6)
    planned_stages = _planned_stages_for_sub_action(str(args.sub_action), eval_split=str(args.eval_split))

    preview_ledger = BudgetLedger(
        max_budget_usd=float(args.delta_cap_usd),
        rate_usd_per_s=EFFECTIVE_RATE_USD_PER_S,
        overhead_usd=OVERHEAD_USD,
        max_wall_time_s=wall_cap_s,
    )
    sim_elapsed = 0.0
    for st in planned_stages:
        if st == "sync_assets":
            continue
        est_key = (
            "step3_op" if st == "step3" and args.win_op_losses
            else "step3_recon" if st == "step3"
            else "step4_op" if st == "step4" and args.win_op_losses
            else "step4_recon" if st == "step4"
            else "seed2_op" if st == "seed2" and args.win_op_losses
            else "seed2_recon" if st == "seed2"
            else st
        )
        est_s = float(STAGE_EST_BATCH_S.get(est_key, 600.0))
        ok, _ = preview_ledger.can_start_batch(st, elapsed_s=sim_elapsed, est_batch_s=est_s)
        if ok:
            sim_elapsed += est_s

    return {
        "schema": "phase2_modal_dry_run_v1",
        "sub_action": str(args.sub_action),
        "resume": bool(args.resume),
        "gpu": str(args.gpu),
        "allowed_gpus": list(ALLOWED_GPUS),
        "l4_rate_usd_per_hr": L4_RATE_USD_PER_HR,
        "rate_usd_per_s": EFFECTIVE_RATE_USD_PER_S,
        "overhead_usd": OVERHEAD_USD,
        "timeout_s": int(args.timeout_s),
        "wall_cap_s": wall_cap_s,
        "est_max_cost_usd": est_max_cost_usd,
        "delta_cap_usd": float(args.delta_cap_usd),
        "billing_cap_usd": float(args.billing_cap_usd),
        "work_volume": str(args.work_volume),
        "llm_mounted": False,
        "hf_volume_mounted": False,
        "app_name": str(args.app_name),
        "remote_paths": {
            "out_dir": MODAL_REMOTE_OUT_DIR,
            "ckpt_dir": MODAL_REMOTE_CKPT_DIR,
            "logs_dir": MODAL_REMOTE_LOGS_DIR,
            "stage14b_ckpt": MODAL_REMOTE_STAGE14B_CKPT,
            "public_datasets": MODAL_REMOTE_PUBLIC_DIR,
            "assets_manifest": f"{MODAL_REMOTE_WORK_ROOT}/{PHASE2_ASSETS_MANIFEST_REL}",
        },
        "allowed_sync_suffixes": [".json", ".md"],
        "max_sync_file_bytes": MAX_SYNC_FILE_BYTES,
        "container_env_locks": {
            "OMP_NUM_THREADS": "1",
            "MKL_NUM_THREADS": "1",
            "STAGE14_PUBLIC_CACHE_DIR": MODAL_REMOTE_WORK_ROOT,
            "PYTHONUTF8": "1",
            "PYTHONIOENCODING": "utf-8",
        },
        "retries": 0,
        "max_containers": 1,
        "single_use_containers": True,
        "serialized": False,
        "include_source": False,
        "planned_stages": planned_stages,
        "stage_estimates_s": dict(STAGE_EST_BATCH_S),
        "budget_ledger_preview": preview_ledger.to_dict(final_elapsed_s=sim_elapsed),
        "out_dir_rel": repo_rel_posix(out_dir, repo) if out_dir.is_relative_to(repo) else out_dir.name,
        "gpu_launched": False,
    }


def _run_modal_phase2(args: argparse.Namespace) -> int:
    if args.dry_run:
        plan = _build_dry_run_plan(args)
        print(_sanitize_text_and_emails(json.dumps(plan, indent=2)), flush=True)
        return 0

    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    ext_cache = default_external_cache_dir(repo)
    ext_ckpt_dir = ext_cache / "checkpoints" / "phase2_ssl"
    ext_ckpt_dir.mkdir(parents=True, exist_ok=True)

    sub_action = str(args.sub_action)
    action_tag = f"phase2_{sub_action}"

    asset_specs = _collect_local_phase2_asset_specs(
        repo=repo,
        expected_stage14b_sha256=str(args.expected_stage14b_sha256),
        explicit_ckpt=str(args.checkpoint or ""),
        include_public_datasets=True,
    )

    modal_exe = resolve_modal_exe()
    modal_mod = _import_modal()
    work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)

    def _remote_verify_runner(entries: list[dict[str, Any]]) -> dict[str, Any]:
        verify_fn = _make_modal_verify_assets_callable(args.work_volume, MODAL_REMOTE_WORK_ROOT)
        sync_app = modal_mod.App(f"{args.app_name}-sync")
        remote_fn = sync_app.function(
            image=_build_sync_image(modal_mod=modal_mod),
            timeout=300,
            retries=0,
            max_containers=1,
            volumes={MODAL_REMOTE_WORK_ROOT: work_vol},
            serialized=True,
            include_source=False,
        )(verify_fn)
        with modal_mod.enable_output():
            with sync_app.run():
                return dict(remote_fn.remote(entries))

    sync_assets_res = _sync_assets_to_volume(
        work_vol=work_vol,
        asset_specs=asset_specs,
        force=bool(args.force_sync_assets),
        remote_verify_fn=_remote_verify_runner if sub_action == "sync_assets" else None,
    )
    if sub_action == "sync_assets":
        write_sanitized_json(out_dir / "phase2_sync_assets_report.json", sync_assets_res)
        return 0

    resume_upload_res: dict[str, Any] = {"uploaded_count": 0, "uploaded_rels": []}
    if args.resume:
        resume_upload_res = _sync_local_resume_state_to_volume(
            work_vol=work_vol,
            out_dir=out_dir,
            ext_ckpt_dir=ext_ckpt_dir,
        )

    billing_before = _check_modal_phase2_billing_guardrail(
        modal_exe,
        cap_usd=float(args.billing_cap_usd),
        delta_cap_usd=float(args.delta_cap_usd),
    )

    cfg_p = Path(args.config)
    cfg_rel = repo_rel_posix(cfg_p if cfg_p.is_absolute() else (repo / cfg_p), repo)
    cfg_remote_path = f"{MODAL_REMOTE_CODE_ROOT}/{cfg_rel}"
    wall_cap_s = _compute_wall_cap_s(int(args.timeout_s))

    payload: dict[str, Any] = {
        "sub_action": sub_action,
        "action_tag": action_tag,
        "resume": bool(args.resume),
        "work_volume": str(args.work_volume),
        "code_root": MODAL_REMOTE_CODE_ROOT,
        "work_root": MODAL_REMOTE_WORK_ROOT,
        "remote_out_dir": MODAL_REMOTE_OUT_DIR,
        "remote_ckpt_dir": MODAL_REMOTE_CKPT_DIR,
        "remote_logs_dir": MODAL_REMOTE_LOGS_DIR,
        "remote_public_dir": MODAL_REMOTE_PUBLIC_DIR,
        "cfg_remote_path": cfg_remote_path,
        "stage14b_remote_path": MODAL_REMOTE_STAGE14B_CKPT,
        "expected_sha256": str(args.expected_stage14b_sha256),
        "eval_split": str(args.eval_split),
        "win_op_losses": args.win_op_losses,
        "win_encoder_mode": args.win_encoder_mode,
        "win_real_rf_mix": args.win_real_rf_mix,
        "delta_cap_usd": float(args.delta_cap_usd),
        "rate_usd_per_s": EFFECTIVE_RATE_USD_PER_S,
        "overhead_usd": OVERHEAD_USD,
        "wall_cap_s": wall_cap_s,
    }

    image = _build_modal_image(repo, modal_mod=modal_mod)
    app = modal_mod.App(args.app_name)
    modal_gpu_fn = app.function(
        image=image,
        gpu=args.gpu,
        timeout=int(args.timeout_s),
        retries=0,
        max_containers=1,
        single_use_containers=True,
        volumes={MODAL_REMOTE_WORK_ROOT: work_vol},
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
        print(f"[MODAL-PHASE2] Remote execution raised: {remote_exc_repr}", flush=True)
    finally:
        sync_back = _sync_outputs_from_volume(
            work_vol=work_vol,
            out_dir=out_dir,
            max_file_bytes=MAX_SYNC_FILE_BYTES,
            remote_results_subdir="results_phase2",
        )
        ckpt_sync_back = _sync_checkpoints_from_volume(
            work_vol=work_vol,
            ext_ckpt_dir=ext_ckpt_dir,
            sync_logs=True,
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
        "schema": "phase2_modal_launcher_meta_v1",
        "sub_action": sub_action,
        "action_tag": action_tag,
        "resume": bool(args.resume),
        "gpu": str(args.gpu),
        "timeout_s": int(args.timeout_s),
        "wall_cap_s": wall_cap_s,
        "delta_cap_usd": float(args.delta_cap_usd),
        "billing_cap_usd": float(args.billing_cap_usd),
        "llm_mounted": False,
        "work_volume": str(args.work_volume),
        "remote_out_dir": MODAL_REMOTE_OUT_DIR,
        "remote_ckpt_dir": MODAL_REMOTE_CKPT_DIR,
        "compute_delta_usd": compute_delta_usd,
        "delta_within_cap": delta_within_cap,
        "billing_after_within_cap": billing_after_within_cap,
        "started_utc": started_utc,
        "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "remote_rc": remote_rc,
        "remote_exception": remote_exc_repr,
        "budget_halted_resumable": bool(remote_res.get("budget_halted_resumable", False)) if isinstance(remote_res, Mapping) else False,
        "halted_before_stage": remote_res.get("halted_before_stage") if isinstance(remote_res, Mapping) else None,
        "completed_stages": list(remote_res.get("completed_stages", [])) if isinstance(remote_res, Mapping) else [],
        "skipped_resume_stages": list(remote_res.get("skipped_resume_stages", [])) if isinstance(remote_res, Mapping) else [],
        "sync_assets_summary": {
            "total_assets": sync_assets_res["total_assets"],
            "uploaded_count": sync_assets_res["uploaded_count"],
            "skipped_count": sync_assets_res["skipped_count"],
        },
        "resume_upload_summary": resume_upload_res,
        "downloaded_results": sync_back["downloaded_results"],
        "skipped_files": sync_back["skipped_files"],
        "synced_checkpoints_count": len(ckpt_sync_back["synced_checkpoints"]),
        "synced_logs": ckpt_sync_back["synced_logs"],
        "container_check": container_check,
        "billing_before": billing_before,
        "billing_after": billing_after,
        "all_ok": bool(all_ok),
        "launcher_rc": rc,
    }
    write_sanitized_json(out_dir / f"launcher_meta_modal_{action_tag}.json", meta_out)
    return rc


def main(argv: Sequence[str] | None = None) -> int:
    _configure_windows_utf8()
    try:
        args = parse_and_validate_args(argv)
    except ValueError as exc:
        print(f"[MODAL-PHASE2] Invalid arguments: {exc}", flush=True)
        return 2
    return _run_modal_phase2(args)


if __name__ == "__main__":
    if __package__ in (None, "") or _modal_gpu_entry.__module__ != "research.stage14_open_signal.launch_modal_phase2":
        _pkg_mod = importlib.import_module("research.stage14_open_signal.launch_modal_phase2")
        raise SystemExit(_pkg_mod.main())
    raise SystemExit(main())
