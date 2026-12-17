"""Standalone Modal BF16 Launcher for EM-FloatFormer Phase 1 Legibility Probe.

Policy & Guarantees:
  - CPU-import-safe: zero top-level imports of ``modal``, ``transformers``, ``peft``, or ``fla``.
  - Completely standalone from Phase 0 (``stage15_train.py`` / ``launch_modal_stage15.py``).
  - Enforces Windows UTF-8 stdout/stderr and subprocess env before ``modal.enable_output()``.
  - Strictly provisions ONLY native BF16 GPUs (default ``L4``; forbids ``T4``).
  - Enforces ``60 <= timeout_s <= 86400`` and rejects legacy volumes.
  - Uses isolated ``meta/phase1_assets_manifest.json`` and ``/vol_work/results_phase1`` so
    Phase 0 Stage 15 manifests and outputs are never touched.
  - Module-level ``_modal_gpu_entry`` uses ``serialized=False, include_source=False``
    (PACKAGE resolution), and isolated sync helper emits zero ``research.*`` pickle opcodes.
  - Enforces pre-run Modal billing cap check (``< $27.50``), post-run zero lingering
    containers check, ``/tmp`` tee logging with ``work_vol.commit()``, and full hygiene
    sanitization on downloaded outputs.
"""
from __future__ import annotations

import argparse
import contextlib
import datetime as dt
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
import traceback
from pathlib import Path
from typing import Any, Mapping, Sequence

from .colab_utils import repo_rel_posix, sanitize_for_hygiene, sanitize_log_file
from .public_datasets import default_external_cache_dir

MODAL_SUB_ACTIONS: tuple[str, ...] = (
    "sync_checkpoint",
    "run_probe",
    "sync_outputs_only",
)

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

DEFAULT_APP_NAME = "em-floatformer-phase1-probe"
DEFAULT_WORK_VOLUME = "stage15-open-signal-work"
DEFAULT_GPU = "L4"
DEFAULT_TIMEOUT_S = 14400
DEFAULT_BILLING_CAP_USD = 27.50
MIN_TIMEOUT_S = 60
MAX_TIMEOUT_S = 86400

EXPECTED_STAGE14B_FULL_SHA256 = (
    "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"
)

MODAL_REMOTE_CODE_ROOT = "/root/work"
MODAL_REMOTE_WORK_ROOT = "/vol_work"
MODAL_REMOTE_OUT_DIR = "/vol_work/results_phase1"
MODAL_REMOTE_INPUTS_DIR = "/vol_work/inputs"
MODAL_REMOTE_META_DIR = "/vol_work/meta"
PHASE1_ASSETS_MANIFEST_REL = "meta/phase1_assets_manifest.json"

MODAL_IMAGE_IGNORE_PATTERNS: tuple[str, ...] = (
    "__pycache__",
    "__pycache__/**",
    ".pytest_cache",
    ".pytest_cache/**",
    "results_stage*",
    "results_stage*/**",
    "results_phase1",
    "results_phase1/**",
    "*.pyc",
    "*.pyo",
    "*.pt",
    "*.pth",
    "*.ckpt",
    "*.log",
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
# Environment, Sanitization & Validation Helpers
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
    if g not in ALLOWED_MODAL_BF16_GPUS or "T4" in g.upper():
        raise ValueError(
            f"Unsupported or non-BF16 Modal GPU {gpu!r}; allowed BF16 GPUs: {ALLOWED_MODAL_BF16_GPUS}"
        )
    return g


def _validate_timeout_s(timeout_s: int) -> int:
    t = int(timeout_s)
    if t < MIN_TIMEOUT_S or t > MAX_TIMEOUT_S:
        raise ValueError(
            f"--timeout-s must satisfy {MIN_TIMEOUT_S} <= timeout_s <= {MAX_TIMEOUT_S}, got {t}"
        )
    return t


def _validate_work_volume(work_volume: str) -> str:
    wv = str(work_volume).strip()
    if not wv:
        raise ValueError("--work-volume must be non-empty")
    if wv in LEGACY_FORBIDDEN_VOLUMES:
        raise ValueError(f"Refusing legacy volume for --work-volume: {wv!r}")
    return wv


# ---------------------------------------------------------------------------
# Modal Images, Billing & Container Guards
# ---------------------------------------------------------------------------


def _build_phase1_modal_image(repo_root: Path, *, modal_mod: Any = None) -> Any:
    """Build cached Modal Debian 3.13 + PyTorch cu130 + NumPy/SciPy Image for Phase 1."""
    m = modal_mod if modal_mod is not None else _import_modal()
    rr = Path(repo_root).resolve()
    s14_dir = rr / "research" / "stage14_open_signal"
    s10_common_dir = rr / "research" / "stage10" / "common"
    ignore_list = list(MODAL_IMAGE_IGNORE_PATTERNS)

    return (
        m.Image.debian_slim(python_version="3.13")
        .apt_install("gcc", "libc6-dev")
        .pip_install("torch==2.14.1+cu130", index_url="https://download.pytorch.org/whl/cu130")
        .pip_install("numpy", "scipy")
        .env(
            {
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
    """Lightweight CPU image matching host Python major.minor for isolated asset verification."""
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
            f"billed_cost=${parsed['billed_cost_usd']:.4f} >= cap ${float(cap_usd):.2f}."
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


# ---------------------------------------------------------------------------
# Modal Volume Asset Sync & Output Retrieval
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
) -> Any:
    """Pure-stdlib isolated remote callable for Phase 1 asset verification (zero research.* pickle refs)."""
    vol_name_str = str(work_vol_name)
    root_str = str(work_remote_root)

    def _modal_verify_phase1_assets_entry(entries: list[dict[str, Any]]) -> dict[str, Any]:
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
            "schema": "phase1_modal_assets_manifest_v1",
            "verified_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "total_files": len(verified_records),
            "total_bytes": sum(int(r["size_bytes"]) for r in verified_records),
            "assets": verified_records,
        }
        meta_dir = w_root / "meta"
        meta_dir.mkdir(parents=True, exist_ok=True)
        manifest_p = meta_dir / "phase1_assets_manifest.json"
        tmp_p = meta_dir / "phase1_assets_manifest.json.tmp"
        tmp_p.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        tmp_p.replace(manifest_p)
        work_vol.commit()
        return manifest

    return _modal_verify_phase1_assets_entry


def _sync_assets_to_volume(
    *,
    work_vol: Any,
    asset_specs: Sequence[Mapping[str, Any]],
    force: bool = False,
    remote_verify_fn: Any = None,
) -> dict[str, Any]:
    remote_sizes = _volume_listdir_map(work_vol, "/", recursive=True)
    existing_manifest = _read_volume_json_if_exists(work_vol, PHASE1_ASSETS_MANIFEST_REL)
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


def _sync_outputs_from_volume(
    *,
    work_vol: Any,
    out_dir: Path,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    remote_results = _volume_listdir_map(work_vol, "results_phase1", recursive=True)
    downloaded_results: list[str] = []
    allowed_suffixes = {".json", ".md", ".png", ".log"}
    for rel, _sz in sorted(remote_results.items()):
        rel_norm = rel.lstrip("/")
        sub_rel = rel_norm[len("results_phase1/") :] if rel_norm.startswith("results_phase1/") else Path(rel_norm).name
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

    return {"downloaded_results": downloaded_results}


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


def _assert_container_bf16_gpu(
    *,
    out_dir: Path,
    action_tag: str,
) -> dict[str, Any]:
    import torch

    if not torch.cuda.is_available():
        raise RuntimeError("Qualifying CUDA BF16 GPU is required for Phase 1 probe execution")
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

    info = {
        "schema": "phase1_modal_gpu_info_v1",
        "gpu_name": dev_name,
        "sm": f"{props.major}.{props.minor}",
        "vram_gb": round(float(props.total_memory) / float(1024**3), 2),
        "bf16_native": bf16_native,
        "tf32_disabled": True,
        "torch_version": str(torch.__version__),
    }
    write_sanitized_json(out_dir / f"gpu_info_phase1_{action_tag}.json", info)
    return info


def _execute_remote_phase1_impl(
    run_payload: Mapping[str, Any],
    *,
    work_vol: Any,
) -> dict[str, Any]:
    from .phase1_legibility_probe import main as phase1_main

    if work_vol is not None:
        work_vol.reload()

    code_root = Path(MODAL_REMOTE_CODE_ROOT)
    if str(code_root) not in sys.path:
        sys.path.insert(0, str(code_root))

    out_dir = Path(MODAL_REMOTE_OUT_DIR)
    out_dir.mkdir(parents=True, exist_ok=True)
    action_tag = str(run_payload.get("action_tag", "phase1_probe"))
    tmp_dir = Path("/tmp") if Path("/tmp").is_dir() else Path(tempfile.gettempdir())
    tmp_log_p = tmp_dir / f"phase1_{action_tag}.log"
    vol_log_p = out_dir / f"modal_{action_tag}.log"

    overall_rc = 1
    gpu_info: dict[str, Any] = {}
    tmp_log_p.parent.mkdir(parents=True, exist_ok=True)
    with tmp_log_p.open("w", encoding="utf-8", errors="replace") as log_fp:
        tee_out = _TeeStream(sys.stdout, log_fp)
        tee_err = _TeeStream(sys.stderr, log_fp)
        with contextlib.redirect_stdout(tee_out), contextlib.redirect_stderr(tee_err):
            try:
                gpu_info = _assert_container_bf16_gpu(out_dir=out_dir, action_tag=action_tag)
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
                        manifest_p = Path(MODAL_REMOTE_WORK_ROOT) / PHASE1_ASSETS_MANIFEST_REL
                        manifest_obj = {
                            "schema": "phase1_modal_assets_manifest_v1",
                            "verified_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                            "total_files": 1,
                            "total_bytes": int(ckpt_p.stat().st_size),
                            "assets": [
                                {
                                    "key": str(run_payload.get("checkpoint_key", "stage14b_full_final")),
                                    "remote_rel": ckpt_rel,
                                    "size_bytes": int(ckpt_p.stat().st_size),
                                    "sha256": act_sha,
                                }
                            ],
                        }
                        write_sanitized_json(manifest_p, manifest_obj)

                probe_argv = [str(a) for a in run_payload["probe_argv"]]
                overall_rc = int(phase1_main(probe_argv))
            except SystemExit as se:
                code = se.code
                overall_rc = (
                    int(code)
                    if (isinstance(code, int) and not isinstance(code, bool))
                    else (0 if code is None else 1)
                )
                if overall_rc != 0:
                    traceback.print_exc()
            except Exception:
                traceback.print_exc()
                overall_rc = 1
            finally:
                log_fp.flush()
                if tmp_log_p.is_file():
                    vol_log_p.write_text(tmp_log_p.read_text(encoding="utf-8", errors="replace"), encoding="utf-8")
                if work_vol is not None:
                    work_vol.commit()

    return {
        "action_tag": action_tag,
        "overall_rc": overall_rc,
        "gpu_info": gpu_info,
    }


def _modal_gpu_entry(run_payload: dict[str, Any]) -> dict[str, Any]:
    """Module-level GPU container entrypoint (PACKAGE resolution, zero CodeType)."""
    modal_mod = _import_modal()
    work_vol = modal_mod.Volume.from_name(str(run_payload["work_volume"]), create_if_missing=False)
    return _execute_remote_phase1_impl(run_payload, work_vol=work_vol)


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
    candidates = [
        ext_cache / "checkpoints" / "stage14b" / "stage14b_full_final.pt",
        ext_cache / "stage14b_full_final.pt",
    ]
    for cand in candidates:
        if cand.is_file():
            return cand
    raise FileNotFoundError("Could not locate local stage14b_full_final.pt in external cache")


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="EM-FloatFormer Phase 1 Modal BF16 Launcher")
    ap.add_argument("--sub-action", type=str, default="run_probe", choices=list(MODAL_SUB_ACTIONS))
    ap.add_argument("--checkpoint", type=str, default="")
    ap.add_argument("--expected-sha256", type=str, default=EXPECTED_STAGE14B_FULL_SHA256)
    ap.add_argument("--hidden-size", type=int, default=2560)
    ap.add_argument("--num-train-pairs", type=int, default=2048)
    ap.add_argument("--num-promo-pairs", type=int, default=512)
    ap.add_argument("--n-boot", type=int, default=20_000)
    ap.add_argument("--epochs", type=int, default=40)
    ap.add_argument("--batch-size", type=int, default=128)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_phase1")
    ap.add_argument("--gpu", type=str, default=DEFAULT_GPU)
    ap.add_argument("--timeout-s", type=int, default=DEFAULT_TIMEOUT_S)
    ap.add_argument("--work-volume", type=str, default=DEFAULT_WORK_VOLUME)
    ap.add_argument("--app-name", type=str, default=DEFAULT_APP_NAME)
    ap.add_argument("--billing-cap-usd", type=float, default=DEFAULT_BILLING_CAP_USD)
    ap.add_argument("--skip-billing-check", action="store_true")
    ap.add_argument("--force-sync-assets", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    return ap


def parse_and_validate_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    args.gpu = _validate_gpu_choice(args.gpu)
    args.timeout_s = _validate_timeout_s(args.timeout_s)
    args.work_volume = _validate_work_volume(args.work_volume)
    return args


def _build_remote_probe_argv(args: argparse.Namespace) -> list[str]:
    argv = [
        "--checkpoint",
        f"{MODAL_REMOTE_INPUTS_DIR}/stage14b_full_final.pt",
        "--hidden-size",
        str(int(args.hidden_size)),
        "--num-train-pairs",
        str(int(args.num_train_pairs)),
        "--num-promo-pairs",
        str(int(args.num_promo_pairs)),
        "--n-boot",
        str(int(args.n_boot)),
        "--epochs",
        str(int(args.epochs)),
        "--batch-size",
        str(int(args.batch_size)),
        "--lr",
        str(float(args.lr)),
        "--device",
        "cuda",
        "--out-dir",
        MODAL_REMOTE_OUT_DIR,
        "--repo-root",
        MODAL_REMOTE_CODE_ROOT,
    ]
    if str(args.expected_sha256).strip():
        argv.extend(["--expected-sha256", str(args.expected_sha256).strip()])
    return argv


def _run_modal_phase1(args: argparse.Namespace) -> int:
    repo = Path(args.repo_root).resolve()
    out_dir = Path(args.out_dir)
    if not out_dir.is_absolute():
        out_dir = repo / out_dir

    sub_action = str(args.sub_action)
    action_tag = f"phase1_{sub_action}"
    probe_argv = _build_remote_probe_argv(args)

    if args.dry_run:
        plan = {
            "schema": "phase1_modal_dry_run_v1",
            "sub_action": sub_action,
            "action_tag": action_tag,
            "gpu": args.gpu,
            "timeout_s": int(args.timeout_s),
            "app_name": args.app_name,
            "work_volume": args.work_volume,
            "billing_cap_usd": float(args.billing_cap_usd),
            "remote_out_dir": MODAL_REMOTE_OUT_DIR,
            "manifest_rel": PHASE1_ASSETS_MANIFEST_REL,
            "out_dir_rel": repo_rel_posix(out_dir, repo),
            "probe_argv": probe_argv,
        }
        print(_sanitize_text_and_emails(json.dumps(plan, indent=2)), flush=True)
        return 0

    out_dir.mkdir(parents=True, exist_ok=True)

    if sub_action == "sync_outputs_only":
        modal_mod = _import_modal()
        work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)
        sync_res = _sync_outputs_from_volume(work_vol=work_vol, out_dir=out_dir)
        write_sanitized_json(out_dir / "phase1_sync_outputs_report.json", sync_res)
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

    modal_exe = resolve_modal_exe()
    billing_before: dict[str, Any] = {"skipped": True}
    if not args.skip_billing_check:
        try:
            billing_before = _check_modal_billing_guardrail(modal_exe, cap_usd=float(args.billing_cap_usd))
        except Exception as exc:
            print(f"[MODAL-PHASE1] Billing pre-check failed: {exc}", flush=True)
            return 2

    modal_mod = _import_modal()
    work_vol = modal_mod.Volume.from_name(args.work_volume, create_if_missing=True)

    if sub_action == "sync_checkpoint":
        sync_img = _build_sync_image(repo, modal_mod=modal_mod)
        app_sync = modal_mod.App(f"{args.app_name}-sync")
        verify_callable = _make_modal_verify_assets_callable(args.work_volume, MODAL_REMOTE_WORK_ROOT)
        remote_verify_fn = app_sync.function(
            image=sync_img,
            timeout=600,
            volumes={MODAL_REMOTE_WORK_ROOT: work_vol},
            serialized=True,
            include_source=False,
            name="_modal_verify_phase1_assets_entry",
        )(verify_callable)
        with modal_mod.enable_output():
            with app_sync.run():
                sync_res = _sync_assets_to_volume(
                    work_vol=work_vol,
                    asset_specs=asset_specs,
                    force=bool(args.force_sync_assets),
                    remote_verify_fn=remote_verify_fn.remote,
                )
        write_sanitized_json(out_dir / "phase1_sync_checkpoint_report.json", sync_res)
        c_check = _check_zero_lingering_containers(modal_exe, app_name=f"{args.app_name}-sync")
        return 0 if bool(sync_res.get("remote_verified") and c_check.get("clean")) else 1

    # sub_action == "run_probe"
    _sync_assets_to_volume(
        work_vol=work_vol,
        asset_specs=asset_specs,
        force=bool(args.force_sync_assets),
        remote_verify_fn=None,
    )

    payload = {
        "sub_action": sub_action,
        "action_tag": action_tag,
        "work_volume": args.work_volume,
        "checkpoint_remote_rel": "inputs/stage14b_full_final.pt",
        "expected_sha256": exp_sha,
        "probe_argv": probe_argv,
    }
    image = _build_phase1_modal_image(repo, modal_mod=modal_mod)
    app = modal_mod.App(args.app_name)
    modal_gpu_fn = app.function(
        image=image,
        gpu=args.gpu,
        timeout=int(args.timeout_s),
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
        print(f"[MODAL-PHASE1] Remote execution raised: {remote_exc_repr}", flush=True)
    finally:
        sync_back = _sync_outputs_from_volume(work_vol=work_vol, out_dir=out_dir)

    remote_rc = (
        int(remote_res["overall_rc"])
        if isinstance(remote_res, Mapping) and remote_res.get("overall_rc") is not None
        else None
    )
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
        if (remote_exc_repr is None and remote_rc == 0 and bool(container_check.get("clean", False)))
        else (remote_rc if (remote_rc is not None and remote_rc != 0) else 1)
    )
    meta_out = {
        "schema": "phase1_modal_launcher_meta_v1",
        "sub_action": sub_action,
        "action_tag": action_tag,
        "gpu": args.gpu,
        "timeout_s": int(args.timeout_s),
        "app_name": args.app_name,
        "work_volume": args.work_volume,
        "started_utc": started_utc,
        "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "out_dir_rel": repo_rel_posix(out_dir, repo),
        "remote_rc": remote_rc,
        "remote_exception": remote_exc_repr,
        "downloaded_results": sync_back["downloaded_results"],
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
        print(f"[MODAL-PHASE1] Invalid arguments: {exc}", flush=True)
        return 2
    return _run_modal_phase1(args)


if __name__ == "__main__":
    raise SystemExit(main())
