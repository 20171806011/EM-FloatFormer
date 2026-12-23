"""Remote Colab L4 Python script renderers (`remote_stage_templates.py`).

Generates standalone, pure-LF, UTF-8 Python scripts for execution via `colab exec`:
1. `render_bootstrap_script(repo_url, branch, commit_sha, out_root, ...)`:
   Verifies CUDA GPU >= 20 GiB + BF16, locks TF32 off, checks out exact commit SHA,
   installs `flash-linear-attention`, attempts binary-only `causal-conv1d`, ensures
   `transformers` exposes `Qwen3_5ForConditionalGeneration`, downloads pinned
   `Qwen/Qwen3.5-4B` (`851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`) to `/content/hf_cache`,
   writes `bootstrap_env_manifest.json`, and archives receipts (never weights).
2. `render_stage_script(stage, out_root, extra_args=(), ...)`:
   Runs `python -B -u -m research.stage22_waveb_glue.waveb_q0_q5_pipeline --stage <stage>
   --device cuda --dtype bfloat16 --out-dir <out_root>` (via a thin `runpy` child
   trampoline that locks TF32=False and records real in-process peak CUDA allocated
   and reserved memory), streams stdout+stderr live to `<stage>.log` with periodic
   heartbeats, writes `<stage>.rc` + `<stage>_telemetry.json`, and creates a compact
   receipt tarball strictly excluding `.pt`/`.pth`/`.safetensors`/`.bin`/`.ckpt` files
   so checkpoints persist on `/content/` for downstream Q3 -> Q4 -> Q5.
3. `render_kernel_probe_script(stage=None, out_root=None)`:
   Lightweight JSON heartbeat probe for WebSocket reconnect recovery, optionally
   reporting remote stage PID liveness, exit code, and tarball readiness.
"""
from __future__ import annotations

import json
import re
from typing import Sequence

from . import (
    BANNED_CODEC_ALIASES,
    BLIND64_HOLD_STATUS,
    CHAMPION_LORA_ONLY_FILENAME,
    CHAMPION_LORA_VAULT_TAR_NAME,
    COLAB_DRIVER_SCHEMA_VERSION,
    COLAB_DRIVER_SPEC_ID,
    DEFAULT_HF_CACHE_DIR,
    DEFAULT_REMOTE_REPO_DIR,
    DETACHED_LAUNCH_BEGIN_MARKER,
    DETACHED_LAUNCH_END_MARKER,
    FORBIDDEN_SESSION_TOKENS,
    MIN_L4_VRAM_GIB,
    PINNED_QWEN35_REPO_ID,
    PINNED_QWEN35_REVISION,
    PROBE_BEGIN_MARKER,
    PROBE_END_MARKER,
    Q2_FROZEN_LIVE_MIN_STEPS,
    STAGE_STATUS_SCHEMA_VERSION,
    WAVEB_COMPUTE_STAGES,
)

_COMMIT_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
_SAFE_POSIX_PATH_RE = re.compile(r"^/[A-Za-z0-9._/\-]+$")
_SAFE_BRANCH_RE = re.compile(r"^[A-Za-z0-9._/\-]+$")
_SAFE_REPO_URL_RE = re.compile(r"^https://[A-Za-z0-9._:/\-]+$")
_SAFE_EXTRA_ARG_RE = re.compile(r"^[A-Za-z0-9._:/=,+\-]+$")
_SAFE_NONCE_RE = re.compile(r"^[A-Za-z0-9._\-]{1,64}$")
_INT_RE = re.compile(r"^-?[0-9]+$")
_FORBIDDEN_EXTRA_FLAGS: frozenset[str] = frozenset(
    {
        "--stage",
        "--device",
        "--dtype",
        "--out-dir",
        "--mock",
        "--q5-n-roots",
        "--q5-ctrl-n",
        "--n-roots",
        "--ctrl-n",
        "--base-split",
        "--q5-base-split",
        "--allow-exploratory-root-overlap",
    }
)
_Q0_OPT_IN_FLAGS: frozenset[str] = frozenset(
    {
        "--allow-diagnostic-q0-no-ckpt",
        "--allow-q0-sign-probe-only",
    }
)
_ALLOWED_EXTRA_FLAGS: frozenset[str] = frozenset(
    {
        "--q0-ckpt",
        "--attempt-build-causal-conv1d",
        "--q2-steps",
        "--q4-codecs",
        "--allow-diagnostic-q0-no-ckpt",
        "--allow-q0-sign-probe-only",
    }
)


class TemplateValidationError(ValueError):
    """Raised when template parameters violate Choice A or safety constraints."""


def _assert_no_forbidden_tokens(text: str, field_name: str) -> None:
    low = text.lower()
    for tok in sorted(FORBIDDEN_SESSION_TOKENS):
        pattern = r"(?<![a-z0-9])" + re.escape(tok) + r"(?![a-z0-9])"
        if re.search(pattern, low):
            raise TemplateValidationError(
                f"Forbidden Choice-A / sealed-split token {tok!r} rejected in {field_name}: {text!r}"
            )


def _validate_posix_path(value: str, field_name: str) -> str:
    if not isinstance(value, str) or not _SAFE_POSIX_PATH_RE.fullmatch(value):
        raise TemplateValidationError(f"Invalid POSIX path for {field_name}: {value!r}")
    if ".." in value.split("/"):
        raise TemplateValidationError(f"Path traversal rejected in {field_name}: {value!r}")
    _assert_no_forbidden_tokens(value, field_name)
    return value.rstrip("/") or "/"


def _validate_repo_url(repo_url: str) -> str:
    if not isinstance(repo_url, str) or not _SAFE_REPO_URL_RE.fullmatch(repo_url):
        raise TemplateValidationError(f"repo_url must be a clean https:// URL, got {repo_url!r}")
    if "@" in repo_url:
        raise TemplateValidationError("Embedded credentials or email-like '@' forbidden in repo_url")
    _assert_no_forbidden_tokens(repo_url, "repo_url")
    return repo_url


def _validate_branch(branch: str) -> str:
    if not isinstance(branch, str) or not _SAFE_BRANCH_RE.fullmatch(branch) or ".." in branch:
        raise TemplateValidationError(f"Invalid git branch name: {branch!r}")
    if branch.startswith("-") or branch.endswith("/"):
        raise TemplateValidationError(f"Malformed git branch name: {branch!r}")
    return branch


def _validate_commit_sha(commit_sha: str) -> str:
    if not isinstance(commit_sha, str):
        raise TemplateValidationError(f"commit_sha must be a 40-hex string, got {type(commit_sha).__name__}")
    sha = commit_sha.strip().lower()
    if not _COMMIT_SHA_RE.fullmatch(sha):
        raise TemplateValidationError(
            f"commit_sha must be an exact 40-character lowercase hex SHA-1, got {commit_sha!r}"
        )
    return sha


def _validate_q2_steps_value(raw_val: str, *, allow_preflight_step_override: bool = False) -> None:
    if not _INT_RE.fullmatch(raw_val):
        raise TemplateValidationError(f"--q2-steps must be an integer, got {raw_val!r}")
    steps = int(raw_val)
    if allow_preflight_step_override:
        if steps < 1 or steps > 4:
            raise TemplateValidationError(
                f"Preflight smoke mode requires 1 <= --q2-steps <= 4, got {steps}"
            )
        return
    if steps < Q2_FROZEN_LIVE_MIN_STEPS:
        raise TemplateValidationError(
            f"Downward tampering rejected: --q2-steps={steps} < frozen live minimum {Q2_FROZEN_LIVE_MIN_STEPS}"
        )


def _validate_q4_codecs_value(codec_spec: str) -> None:
    if not codec_spec:
        raise TemplateValidationError("--q4-codecs flag requires a non-empty codec list value")
    parts = codec_spec.split(",")
    for cname in parts:
        norm = cname.strip().lower()
        if not norm:
            raise TemplateValidationError(f"Empty codec entry rejected in --q4-codecs: {codec_spec!r}")
        if norm in BANNED_CODEC_ALIASES:
            raise TemplateValidationError(
                f"Disqualified codec alias {cname!r} is hard-banned in Q4/Q5/1B-T"
            )


def validate_extra_args(
    extra_args: Sequence[str] | None,
    *,
    stage: str,
    allow_preflight_step_override: bool = False,
) -> tuple[str, ...]:
    """Validate optional CLI arguments forwarded to `waveb_q0_q5_pipeline`."""
    if not extra_args:
        return ()
    st = str(stage).strip().lower()
    cleaned: list[str] = []
    pending_flag: str | None = None
    for raw in extra_args:
        if not isinstance(raw, str) or not raw:
            raise TemplateValidationError(f"extra_args entries must be non-empty strings, got {raw!r}")
        if not _SAFE_EXTRA_ARG_RE.fullmatch(raw):
            raise TemplateValidationError(f"Unsafe character rejected in extra_args entry: {raw!r}")
        _assert_no_forbidden_tokens(raw, f"extra_args[{st}]")
        if pending_flag is not None:
            if raw.startswith("--"):
                raise TemplateValidationError(f"{pending_flag} flag requires a value before {raw!r}")
            if pending_flag == "--q4-codecs":
                _validate_q4_codecs_value(raw)
            elif pending_flag == "--q2-steps":
                _validate_q2_steps_value(raw, allow_preflight_step_override=allow_preflight_step_override)
            elif pending_flag == "--q0-ckpt":
                if not raw.strip():
                    raise TemplateValidationError("--q0-ckpt requires a non-empty checkpoint path")
            pending_flag = None
            cleaned.append(raw)
            continue

        flag_head = raw.split("=", 1)[0]
        if flag_head in _FORBIDDEN_EXTRA_FLAGS:
            raise TemplateValidationError(
                f"Overriding locked pipeline / Q5-support flag {flag_head!r} is forbidden in live Wave-B Choice A"
            )
        if flag_head not in _ALLOWED_EXTRA_FLAGS:
            raise TemplateValidationError(
                f"Unrecognized or disallowed extra_args flag {flag_head!r} for live Choice-A stage {st!r}"
            )
        if flag_head in _Q0_OPT_IN_FLAGS:
            if st != "q1":
                raise TemplateValidationError(
                    f"Q0 diagnostic opt-in flag {flag_head!r} is only permitted for stage='q1', got stage={st!r}"
                )
            if "=" in raw:
                raise TemplateValidationError(f"Boolean flag {flag_head!r} must not take a value: {raw!r}")
        elif flag_head == "--attempt-build-causal-conv1d":
            if "=" in raw:
                raise TemplateValidationError(f"Boolean flag {flag_head!r} must not take a value: {raw!r}")
        elif flag_head == "--q4-codecs":
            if "=" in raw:
                _validate_q4_codecs_value(raw.split("=", 1)[1])
            else:
                pending_flag = "--q4-codecs"
        elif flag_head == "--q2-steps":
            if "=" in raw:
                _validate_q2_steps_value(
                    raw.split("=", 1)[1],
                    allow_preflight_step_override=allow_preflight_step_override,
                )
            else:
                pending_flag = "--q2-steps"
        elif flag_head == "--q0-ckpt":
            if "=" in raw:
                ckpt_val = raw.split("=", 1)[1].strip()
                if not ckpt_val:
                    raise TemplateValidationError("--q0-ckpt requires a non-empty checkpoint path")
            else:
                pending_flag = "--q0-ckpt"
        cleaned.append(raw)
    if pending_flag is not None:
        raise TemplateValidationError(f"{pending_flag} flag requires a value")
    return tuple(cleaned)


def _normalize_lf(text: str) -> str:
    return text.replace("\r\n", "\n").replace("\r", "\n").rstrip("\n") + "\n"


def _embed_config_json(cfg: dict[str, object]) -> str:
    raw = json.dumps(cfg, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False)
    # Single-quoted triple-quote literal avoids any backslash doubling in templates.
    return repr(raw)


_BOOTSTRAP_TEMPLATE = r'''"""Auto-generated Colab L4 bootstrap script for Stage 22 Wave-B (Choice A: Q0 -> Q5)."""
from __future__ import annotations

import hashlib
import importlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import time
import traceback
import uuid

CFG = json.loads(__CFG_JSON_EXPR__)
STAGE_DIR = Path(CFG["out_root"]) / "bootstrap"
LOG_PATH = STAGE_DIR / "bootstrap.log"
RC_PATH = STAGE_DIR / "bootstrap.rc"
STATUS_PATH = STAGE_DIR / "bootstrap_status.json"
MANIFEST_PATH = STAGE_DIR / "bootstrap_env_manifest.json"
TELEMETRY_PATH = STAGE_DIR / "bootstrap_telemetry.json"
TAR_PATH = STAGE_DIR / "bootstrap_receipts.tar.gz"
EXCLUDED_SUFFIXES = frozenset({".pt", ".pth", ".safetensors", ".bin", ".ckpt", ".onnx", ".gguf", ".whl", ".npz"})


def _log(msg: str) -> None:
    line = f"[bootstrap] {msg}\n"
    sys.stdout.write(line)
    sys.stdout.flush()
    STAGE_DIR.mkdir(parents=True, exist_ok=True)
    with LOG_PATH.open("a", encoding="utf-8", newline="\n") as fh:
        fh.write(line)


def _assert_finite(obj: object, ctx: str = "root") -> None:
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {ctx}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
        return
    raise TypeError(f"Unsupported JSON type at {ctx}: {type(obj).__name__}")


def _write_json_lf(path: Path, payload: dict) -> str:
    _assert_finite(payload, path.name)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def _pkg_version(dist_name: str) -> str | None:
    try:
        return importlib.metadata.version(dist_name)
    except importlib.metadata.PackageNotFoundError:
        return None


def _run_cmd(argv: list[str], *, cwd: Path | None = None, check: bool = True, timeout: int = 900) -> subprocess.CompletedProcess[str]:
    _log(f"RUN: {' '.join(argv)}")
    proc = subprocess.run(
        argv,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if proc.stdout:
        for ln in proc.stdout.splitlines()[-40:]:
            _log(f"  | {ln}")
    if proc.stderr:
        for ln in proc.stderr.splitlines()[-40:]:
            _log(f"  ! {ln}")
    if check and proc.returncode != 0:
        raise RuntimeError(f"Command failed rc={proc.returncode}: {' '.join(argv)}")
    return proc


def _check_qwen35_arch() -> dict:
    probe_code = (
        "import json, transformers; "
        "cls = getattr(transformers, 'Qwen3_5ForConditionalGeneration', None); "
        "print(json.dumps({'transformers_version': getattr(transformers, '__version__', None), "
        "'qwen35_arch_available': cls is not None}))"
    )
    proc = subprocess.run([sys.executable, "-B", "-c", probe_code], capture_output=True, text=True, timeout=120, check=False)
    if proc.returncode != 0:
        return {
            "transformers_version": _pkg_version("transformers"),
            "qwen35_arch_available": False,
            "probe_stderr": (proc.stderr or "")[-400:],
        }
    last = (proc.stdout or "").strip().splitlines()[-1]
    return json.loads(last)


def _receipt_file_digests() -> dict[str, str]:
    digests: dict[str, str] = {}
    for path in sorted(STAGE_DIR.rglob("*")):
        if not path.is_file() or path in (TAR_PATH, TELEMETRY_PATH, STATUS_PATH):
            continue
        if path.suffix.lower() in EXCLUDED_SUFFIXES:
            continue
        if path.suffix.lower() in (".json", ".jsonl", ".log", ".rc", ".txt"):
            arc = path.relative_to(CFG["out_root"]).as_posix()
            digests[arc] = hashlib.sha256(path.read_bytes()).hexdigest()
    return digests


def _tar_receipts() -> tuple[str, int, list[str]]:
    members: list[str] = []
    with tarfile.open(TAR_PATH, "w:gz") as tf:
        for path in sorted(STAGE_DIR.rglob("*")):
            if not path.is_file() or path == TAR_PATH:
                continue
            if path.suffix.lower() in EXCLUDED_SUFFIXES:
                continue
            if path.suffix.lower() in (".json", ".jsonl", ".log", ".rc", ".txt"):
                arc = path.relative_to(CFG["out_root"]).as_posix()
                tf.add(path, arcname=arc, recursive=False)
                members.append(arc)
    digest = hashlib.sha256(TAR_PATH.read_bytes()).hexdigest()
    return digest, int(TAR_PATH.stat().st_size), members


def main() -> int:
    t0 = time.monotonic()
    run_nonce = uuid.uuid4().hex[:12]
    STAGE_DIR.mkdir(parents=True, exist_ok=True)
    for stale_p in (LOG_PATH, RC_PATH, STATUS_PATH, TELEMETRY_PATH, TAR_PATH):
        if stale_p.is_file():
            stale_p.unlink()
    _write_json_lf(
        STATUS_PATH,
        {
            "schema_version": CFG["status_schema_version"],
            "spec_id": CFG["spec_id"],
            "stage": "bootstrap",
            "run_nonce": run_nonce,
            "state": "RUNNING",
            "pid": int(os.getpid()),
            "pid_alive": True,
            "rc": None,
            "error": None,
            "tar_ready": False,
            "tar_sha256": None,
            "vault_tar_ready": False,
            "vault_tar_sha256": None,
            "peak_vram_gib": 0.0,
            "elapsed_seconds": 0.0,
            "log_bytes": 0,
            "last_ckpt_relpath": None,
            "updated_unix": round(time.time(), 3),
        },
    )
    rc = 1
    manifest: dict = {
        "schema_version": CFG["schema_version"],
        "spec_id": CFG["spec_id"],
        "stage": "bootstrap",
        "blind64_status": CFG["blind64_status"],
        "repo_url": CFG["repo_url"],
        "branch": CFG["branch"],
        "expected_commit_sha": CFG["commit_sha"],
        "hf_repo_id": CFG["hf_repo_id"],
        "hf_revision": CFG["hf_revision"],
        "hf_cache_dir": CFG["hf_cache_dir"],
        "passed": False,
    }
    try:
        import torch

        cuda_ok = bool(torch.cuda.is_available())
        if not cuda_ok:
            raise RuntimeError("CUDA is NOT available on this Colab runtime")
        props = torch.cuda.get_device_properties(0)
        free_b, total_b = torch.cuda.mem_get_info(0)
        total_gib = float(total_b) / float(1024 ** 3)
        free_gib = float(free_b) / float(1024 ** 3)
        bf16_ok = bool(torch.cuda.is_bf16_supported())
        if total_gib < float(CFG["min_vram_gib"]):
            raise RuntimeError(f"Insufficient GPU VRAM: {total_gib:.3f} GiB < {CFG['min_vram_gib']:.3f} GiB")
        if not bf16_ok:
            raise RuntimeError("GPU does not report BF16 support")

        # Strict numeric determinism: disable TF32 explicitly.
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        torch.backends.cudnn.benchmark = False

        _log(f"GPU verified: {props.name} SM {props.major}.{props.minor} VRAM={total_gib:.3f} GiB free={free_gib:.3f} GiB BF16={bf16_ok}")

        # 1. Clone or update repository and lock exact commit SHA.
        repo_path = Path(CFG["repo_dir"])
        if (repo_path / ".git").is_dir():
            _run_cmd(["git", "-C", str(repo_path), "fetch", "--all", "--prune"], timeout=300)
        else:
            if repo_path.exists():
                shutil.rmtree(repo_path)
            _run_cmd(["git", "clone", "--branch", CFG["branch"], CFG["repo_url"], str(repo_path)], timeout=300)
        _run_cmd(["git", "-C", str(repo_path), "checkout", "--detach", CFG["commit_sha"]], timeout=120)
        actual_sha = _run_cmd(["git", "-C", str(repo_path), "rev-parse", "HEAD"], timeout=60).stdout.strip().lower()
        if actual_sha != CFG["commit_sha"]:
            raise RuntimeError(f"HEAD commit mismatch: got {actual_sha}, expected {CFG['commit_sha']}")

        # 2. Enforce exact IEEE FP32 PyTorch GDN reference by default (fla#1598 bypass)
        #    and attempt binary-only causal-conv1d.
        pip_cmd = [sys.executable, "-m", "pip", "install", "--no-cache-dir"]
        gdn_backend_req = os.environ.get("EMFF_QWEN35_GDN_BACKEND", "torch_ref").strip().lower()
        if gdn_backend_req == "fla":
            fla_install_rc = _run_cmd([*pip_cmd, "flash-linear-attention"], check=False, timeout=600).returncode
            if fla_install_rc != 0:
                raise RuntimeError(f"Failed to install flash-linear-attention (rc={fla_install_rc})")
            gdn_backend_policy = "FLA_OPT_IN"
        else:
            _log("Skipping flash-linear-attention (fla#1598 BF16 early-layer grad corruption on Qwen3.5-4B); using exact IEEE FP32 torch_chunk_gated_delta_rule")
            if _pkg_version("flash-linear-attention") is not None:
                _run_cmd([sys.executable, "-m", "pip", "uninstall", "-y", "flash-linear-attention"], check=False, timeout=180)
            gdn_backend_policy = "TORCH_REF_FP32_ACC_BYPASS_FLA_ISSUE_1598"

        conv1d_proc = _run_cmd([*pip_cmd, "--only-binary=:all:", "causal-conv1d"], check=False, timeout=300)
        causal_conv1d_binary_status = "INSTALLED_BINARY" if conv1d_proc.returncode == 0 else "BINARY_WHEEL_UNAVAILABLE"

        # 3. Ensure transformers exposes Qwen3_5ForConditionalGeneration.
        arch_info = _check_qwen35_arch()
        if not arch_info.get("qwen35_arch_available"):
            _log("Upgrading transformers for Qwen3_5ForConditionalGeneration support")
            _run_cmd([*pip_cmd, "--upgrade", "transformers", "huggingface_hub", "accelerate", "safetensors"], timeout=600)
            importlib.invalidate_caches()
            arch_info = _check_qwen35_arch()
        if not arch_info.get("qwen35_arch_available"):
            raise RuntimeError(f"transformers still lacks Qwen3_5ForConditionalGeneration: {arch_info}")

        # 4. Download pinned Qwen/Qwen3.5-4B snapshot into /content/hf_cache.
        hf_cache = Path(CFG["hf_cache_dir"])
        hf_cache.mkdir(parents=True, exist_ok=True)
        os.environ["HF_HOME"] = str(hf_cache)
        os.environ["HUGGINGFACE_HUB_CACHE"] = str(hf_cache / "hub")
        os.environ["TOKENIZERS_PARALLELISM"] = "false"

        from huggingface_hub import snapshot_download

        allow_patterns = ["*.json", "*.safetensors", "*.jinja", "vocab.json", "merges.txt"]
        local_model_dir = snapshot_download(
            repo_id=CFG["hf_repo_id"],
            revision=CFG["hf_revision"],
            allow_patterns=allow_patterns,
            cache_dir=str(hf_cache / "hub"),
        )
        model_p = Path(local_model_dir)
        shards = sorted(p.name for p in model_p.glob("*.safetensors"))
        if not shards or not (model_p / "chat_template.jinja").is_file():
            raise RuntimeError(f"Incomplete Qwen3.5-4B snapshot in {model_p}: shards={shards}")

        smi_proc = subprocess.run(
            ["nvidia-smi", "--query-gpu=name,driver_version,memory.total,memory.free", "--format=csv,noheader"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        nvidia_smi_line = (smi_proc.stdout or "").strip() if smi_proc.returncode == 0 else None

        manifest.update(
            {
                "commit_sha": actual_sha,
                "cuda_available": cuda_ok,
                "gpu_name": str(props.name),
                "sm_arch": f"{props.major}.{props.minor}",
                "bf16_supported": bf16_ok,
                "allow_tf32_matmul": bool(torch.backends.cuda.matmul.allow_tf32),
                "allow_tf32_cudnn": bool(torch.backends.cudnn.allow_tf32),
                "cudnn_benchmark": bool(torch.backends.cudnn.benchmark),
                "vram_total_gib": round(total_gib, 4),
                "vram_free_gib": round(free_gib, 4),
                "peak_cuda_allocated_gib": round(float(torch.cuda.max_memory_allocated(0)) / float(1024 ** 3), 6),
                "peak_cuda_reserved_gib": round(float(torch.cuda.max_memory_reserved(0)) / float(1024 ** 3), 6),
                "nvidia_smi": nvidia_smi_line,
                "python_version": platform.python_version(),
                "torch_version": str(torch.__version__),
                "cuda_runtime_version": getattr(torch.version, "cuda", None),
                "cudnn_version": torch.backends.cudnn.version() if torch.backends.cudnn.is_available() else None,
                "triton_version": _pkg_version("triton"),
                "transformers_version": arch_info.get("transformers_version") or _pkg_version("transformers"),
                "qwen35_arch_available": bool(arch_info.get("qwen35_arch_available")),
                "huggingface_hub_version": _pkg_version("huggingface_hub"),
                "flash_linear_attention_version": _pkg_version("flash-linear-attention"),
                "gdn_backend_policy": gdn_backend_policy,
                "causal_conv1d_version": _pkg_version("causal-conv1d"),
                "causal_conv1d_binary_status": causal_conv1d_binary_status,
                "numpy_version": _pkg_version("numpy"),
                "accelerate_version": _pkg_version("accelerate"),
                "safetensors_version": _pkg_version("safetensors"),
                "hf_snapshot_safetensors_count": len(shards),
                "hf_snapshot_has_chat_template": True,
                "passed": True,
                "verdict": "PASS",
                "wall_seconds": round(time.monotonic() - t0, 3),
            }
        )
        rc = 0
        _log("Bootstrap completed successfully")
    except Exception as exc:
        manifest["error"] = f"{type(exc).__name__}: {exc}"
        manifest["traceback_tail"] = traceback.format_exc()[-1500:]
        manifest["verdict"] = "FAIL_BOOTSTRAP"
        manifest["wall_seconds"] = round(time.monotonic() - t0, 3)
        _log(f"ERROR: {manifest['error']}")
        rc = 1
    finally:
        _write_json_lf(MANIFEST_PATH, manifest)
        RC_PATH.write_bytes(f"{rc}\n".encode("utf-8"))
        telemetry = {
            "schema_version": CFG["schema_version"],
            "stage": "bootstrap",
            "run_nonce": run_nonce,
            "exit_code": int(rc),
            "error": manifest.get("error") if rc != 0 else None,
            "wall_seconds": round(time.monotonic() - t0, 3),
            "peak_cuda_allocated_gib": manifest.get("peak_cuda_allocated_gib", 0.0),
            "peak_cuda_reserved_gib": manifest.get("peak_cuda_reserved_gib", 0.0),
            "excluded_suffixes": sorted(EXCLUDED_SUFFIXES),
            "receipt_files_sha256": _receipt_file_digests(),
        }
        _write_json_lf(TELEMETRY_PATH, telemetry)
        tar_sha, tar_bytes, tar_members = _tar_receipts()
        (STAGE_DIR / "bootstrap_receipts.tar.gz.sha256").write_bytes(
            f"{tar_sha}  bootstrap_receipts.tar.gz\n".encode("utf-8")
        )
        _write_json_lf(
            STATUS_PATH,
            {
                "schema_version": CFG["status_schema_version"],
                "spec_id": CFG["spec_id"],
                "stage": "bootstrap",
                "run_nonce": run_nonce,
                "state": "COMPLETED" if rc == 0 else "FAILED",
                "pid": int(os.getpid()),
                "pid_alive": False,
                "rc": int(rc),
                "error": manifest.get("error") if rc != 0 else None,
                "tar_ready": TAR_PATH.is_file(),
                "tar_sha256": tar_sha,
                "vault_tar_ready": False,
                "vault_tar_sha256": None,
                "peak_vram_gib": float(manifest.get("peak_cuda_allocated_gib", 0.0)),
                "elapsed_seconds": round(time.monotonic() - t0, 3),
                "log_bytes": int(LOG_PATH.stat().st_size) if LOG_PATH.is_file() else 0,
                "last_ckpt_relpath": None,
                "updated_unix": round(time.time(), 3),
            },
        )
        _log(f"Packaged {len(tar_members)} receipt files ({tar_bytes} bytes, sha256={tar_sha})")
    if rc != 0:
        raise RuntimeError(f"Bootstrap failed rc={rc}: {manifest.get('error')}")
    return rc


if __name__ == "__main__":
    main()
'''


_STAGE_TEMPLATE = r'''"""Auto-generated Colab L4 stage runner for Wave-B stage `__STAGE_NAME__` (Choice A: Q0 -> Q5)."""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import queue
import shutil
import subprocess
import sys
import tarfile
import threading
import time
import traceback
import uuid

CFG = json.loads(__CFG_JSON_EXPR__)
STAGE = str(CFG["stage"])
OUT_ROOT = Path(CFG["out_root"])
STAGE_DIR = OUT_ROOT / STAGE
LOG_PATH = STAGE_DIR / f"{STAGE}.log"
RC_PATH = STAGE_DIR / f"{STAGE}.rc"
PID_PATH = STAGE_DIR / f"{STAGE}.pid"
STATUS_PATH = STAGE_DIR / f"{STAGE}_status.json"
VRAM_PATH = STAGE_DIR / f"{STAGE}_vram_child.json"
TRAMPOLINE_PATH = STAGE_DIR / f"_run_{STAGE}_trampoline.py"
SUPERVISOR_PATH = STAGE_DIR / f"_supervisor_{STAGE}.py"
TELEMETRY_PATH = STAGE_DIR / f"{STAGE}_telemetry.json"
TAR_PATH = STAGE_DIR / f"{STAGE}_receipts.tar.gz"
VAULT_TAR_PATH = STAGE_DIR / str(CFG["vault_tar_name"])
LORA_ONLY_PATH = STAGE_DIR / str(CFG["lora_only_filename"])
EXCLUDED_SUFFIXES = frozenset({".pt", ".pth", ".safetensors", ".bin", ".ckpt", ".onnx", ".gguf", ".whl", ".npz"})
LORA_ONLY_STRIP_KEYS = frozenset(
    {
        "optimizer_state",
        "weighter_state",
        "wsd_state",
        "rng_torch_cpu",
        "rng_torch_cuda",
        "base_model_state",
        "model_state_dict",
    }
)
FORBIDDEN_BASE_WEIGHT_MARKERS = ("embed_tokens", "lm_head", "model.norm.weight", "visual.")
MAX_LORA_ONLY_BYTES = 256 * 1024 * 1024
MAX_WHEEL_BYTES = 64 * 1024 * 1024

CHILD_TRAMPOLINE_SOURCE = """import json
import os
from pathlib import Path
import runpy
import sys
import time
import traceback

os.environ.setdefault("TRITON_F32_DEFAULT", "ieee")
os.environ.setdefault("EMFF_QWEN35_GDN_BACKEND", "torch_ref")
if os.environ.get("EMFF_QWEN35_GDN_BACKEND", "torch_ref").strip().lower() != "fla":
    sys.modules["fla"] = None

import torch

repo_dir = str(Path(os.environ.get("EMFF_REPO_DIR") or os.getcwd()).resolve())
if repo_dir not in sys.path:
    sys.path.insert(0, repo_dir)

vram_path = Path(os.environ["EMFF_VRAM_JSON"])
mod_argv = json.loads(os.environ["EMFF_STAGE_ARGV"])
cuda_ok = bool(torch.cuda.is_available())
dev_name = None
if cuda_ok:
    torch.cuda.init()
    torch.cuda.set_device(0)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.benchmark = False
    _init_t = torch.empty(1, device="cuda:0")
    del _init_t
    torch.cuda.reset_peak_memory_stats(0)
    dev_name = str(torch.cuda.get_device_properties(0).name)

t0 = time.monotonic()
rc = 0
err = None
sys.argv = ["research.stage22_waveb_glue.waveb_q0_q5_pipeline", *mod_argv]
try:
    runpy.run_module("research.stage22_waveb_glue.waveb_q0_q5_pipeline", run_name="__main__")
except SystemExit as exc:
    code = exc.code
    rc = 0 if code is None else (int(code) if isinstance(code, int) else 1)
except Exception as exc:
    traceback.print_exc()
    rc = 1
    err = f"{type(exc).__name__}: {exc}"
finally:
    alloc_b = int(torch.cuda.max_memory_allocated(0)) if (cuda_ok and torch.cuda.is_initialized()) else 0
    resv_b = int(torch.cuda.max_memory_reserved(0)) if (cuda_ok and torch.cuda.is_initialized()) else 0
    payload = {
        "cuda_available": cuda_ok,
        "cuda_device_name": dev_name,
        "peak_cuda_allocated_bytes": alloc_b,
        "peak_cuda_reserved_bytes": resv_b,
        "peak_cuda_allocated_gib": round(alloc_b / float(1024 ** 3), 6),
        "peak_cuda_reserved_gib": round(resv_b / float(1024 ** 3), 6),
        "allow_tf32_matmul": bool(torch.backends.cuda.matmul.allow_tf32) if cuda_ok else False,
        "allow_tf32_cudnn": bool(torch.backends.cudnn.allow_tf32) if cuda_ok else False,
        "child_wall_seconds": round(time.monotonic() - t0, 3),
        "child_exit_code": int(rc),
        "error": err,
    }
    vram_path.parent.mkdir(parents=True, exist_ok=True)
    vram_path.write_bytes((json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + chr(10)).encode("utf-8"))
raise SystemExit(rc)
"""


def _assert_finite(obj: object, ctx: str = "root") -> None:
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {ctx}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
        return
    raise TypeError(f"Unsupported JSON type at {ctx}: {type(obj).__name__}")


def _write_json_lf(path: Path, payload: dict) -> str:
    _assert_finite(payload, path.name)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def _pid_is_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def _latest_ckpt_relpath() -> str | None:
    newest_p: Path | None = None
    newest_mt = -1.0
    if not STAGE_DIR.is_dir():
        return None
    for path in STAGE_DIR.rglob("*.pt"):
        if not path.is_file():
            continue
        try:
            mt = float(path.stat().st_mtime)
        except OSError:
            continue
        if mt > newest_mt:
            newest_mt = mt
            newest_p = path
    if newest_p is None:
        return None
    try:
        return newest_p.relative_to(OUT_ROOT).as_posix()
    except ValueError:
        return newest_p.name


def _write_status(
    run_nonce: str,
    state: str,
    *,
    pid: int | None,
    pid_alive: bool,
    rc_val: int | None = None,
    err: str | None = None,
    tar_ready: bool = False,
    tar_sha: str | None = None,
    vault_tar_ready: bool = False,
    vault_tar_sha: str | None = None,
    peak_vram_gib: float = 0.0,
    elapsed_s: float = 0.0,
) -> None:
    payload = {
        "schema_version": CFG["status_schema_version"],
        "spec_id": CFG["spec_id"],
        "stage": STAGE,
        "run_nonce": run_nonce,
        "state": state,
        "pid": pid,
        "pid_alive": bool(pid_alive),
        "rc": rc_val,
        "error": err,
        "tar_ready": bool(tar_ready),
        "tar_sha256": tar_sha,
        "vault_tar_ready": bool(vault_tar_ready),
        "vault_tar_sha256": vault_tar_sha,
        "peak_vram_gib": round(float(peak_vram_gib), 6),
        "elapsed_seconds": round(float(elapsed_s), 3),
        "log_bytes": int(LOG_PATH.stat().st_size) if LOG_PATH.is_file() else 0,
        "last_ckpt_relpath": _latest_ckpt_relpath(),
        "updated_unix": round(time.time(), 3),
    }
    _write_json_lf(STATUS_PATH, payload)


def _find_champion_pt_source() -> Path | None:
    q4_rec_p = OUT_ROOT / "q4" / "q4_receipt.json"
    if q4_rec_p.is_file():
        try:
            q4_rec = json.loads(q4_rec_p.read_text(encoding="utf-8"))
            win_rel = q4_rec.get("winning_ckpt_relpath")
            if not win_rel and isinstance(q4_rec.get("champion_selection_ticket"), dict):
                win_rel = q4_rec["champion_selection_ticket"].get("winning_ckpt_relpath")
            if isinstance(win_rel, str) and win_rel.strip():
                rel_clean = win_rel.strip().lstrip("/")
                for base in (OUT_ROOT / "q4", OUT_ROOT):
                    cand = base / rel_clean
                    if cand.is_file():
                        return cand
        except Exception:
            pass
    for fallback in (
        STAGE_DIR / "checkpoints" / "a_s2_final.pt",
        STAGE_DIR / "a_s2" / "checkpoints" / "a_s2_final.pt",
        OUT_ROOT / "q3" / "a_s2" / "checkpoints" / "a_s2_final.pt",
    ):
        if fallback.is_file():
            return fallback
    return None


def _package_champion_lora_vault() -> tuple[str | None, int, list[str], str | None]:
    src_pt = _find_champion_pt_source()
    if src_pt is None:
        return None, 0, [], "No champion .pt checkpoint found on remote disk"
    try:
        import torch

        loaded = torch.load(src_pt, map_location="cpu", weights_only=False)
        if isinstance(loaded, dict):
            lora_st = loaded.get("lora_state")
            if isinstance(lora_st, dict):
                for k in lora_st.keys():
                    if any(bad in str(k) for bad in FORBIDDEN_BASE_WEIGHT_MARKERS):
                        raise ValueError(f"Forbidden base-model key inside lora_state: {k!r}")
            for k in loaded.keys():
                if any(bad in str(k) for bad in FORBIDDEN_BASE_WEIGHT_MARKERS):
                    raise ValueError(f"Forbidden base-model key in checkpoint: {k!r}")
            clean = {k: v for k, v in loaded.items() if k not in LORA_ONLY_STRIP_KEYS}
            tmp_pt = LORA_ONLY_PATH.with_name(f".{LORA_ONLY_PATH.name}.tmp")
            torch.save(clean, tmp_pt)
            os.replace(tmp_pt, LORA_ONLY_PATH)
        else:
            if int(src_pt.stat().st_size) > MAX_LORA_ONLY_BYTES:
                raise ValueError("Refusing to package oversized non-dict checkpoint")
            shutil.copyfile(src_pt, LORA_ONLY_PATH)
    except Exception as exc:
        return None, 0, [], f"Failed to extract LoRA-only checkpoint: {type(exc).__name__}: {exc}"

    pt_size = int(LORA_ONLY_PATH.stat().st_size) if LORA_ONLY_PATH.is_file() else 0
    if pt_size <= 0 or pt_size > MAX_LORA_ONLY_BYTES:
        if LORA_ONLY_PATH.is_file():
            LORA_ONLY_PATH.unlink()
        return None, 0, [], f"Extracted LoRA-only checkpoint size {pt_size} outside (0, {MAX_LORA_ONLY_BYTES}]"

    members: list[str] = []
    tmp_tar = VAULT_TAR_PATH.with_name(f".{VAULT_TAR_PATH.name}.tmp")
    with tarfile.open(tmp_tar, "w:gz") as tf:
        tf.add(LORA_ONLY_PATH, arcname=LORA_ONLY_PATH.name, recursive=False)
        members.append(LORA_ONLY_PATH.name)
        seen_wheels: set[str] = set()
        for whl_dir in (OUT_ROOT / "wheels", STAGE_DIR / "wheels"):
            if not whl_dir.is_dir():
                continue
            for whl_p in sorted(whl_dir.glob("causal_conv1d*.whl")):
                if not whl_p.is_file() or whl_p.name in seen_wheels:
                    continue
                if int(whl_p.stat().st_size) <= MAX_WHEEL_BYTES:
                    tf.add(whl_p, arcname=f"wheels/{whl_p.name}", recursive=False)
                    members.append(f"wheels/{whl_p.name}")
                    seen_wheels.add(whl_p.name)
    os.replace(tmp_tar, VAULT_TAR_PATH)
    digest = hashlib.sha256(VAULT_TAR_PATH.read_bytes()).hexdigest()
    (STAGE_DIR / f"{VAULT_TAR_PATH.name}.sha256").write_bytes(
        f"{digest}  {VAULT_TAR_PATH.name}\n".encode("utf-8")
    )
    return digest, int(VAULT_TAR_PATH.stat().st_size), members, None


def _receipt_file_digests() -> dict[str, str]:
    digests: dict[str, str] = {}
    for path in sorted(STAGE_DIR.rglob("*")):
        if not path.is_file() or path in (TAR_PATH, TELEMETRY_PATH, VAULT_TAR_PATH, STATUS_PATH):
            continue
        if path.suffix.lower() in EXCLUDED_SUFFIXES:
            continue
        if path.suffix.lower() in (".json", ".jsonl", ".log", ".rc", ".txt"):
            arc = path.relative_to(OUT_ROOT).as_posix()
            digests[arc] = hashlib.sha256(path.read_bytes()).hexdigest()
    for top_name in ("waveb_q0_q5_summary.json", "gpu_stop_safety_receipt.json"):
        top_p = OUT_ROOT / top_name
        if top_p.is_file():
            digests[top_name] = hashlib.sha256(top_p.read_bytes()).hexdigest()
    return digests


def _tar_receipts() -> tuple[str, int, list[str]]:
    members: list[str] = []
    with tarfile.open(TAR_PATH, "w:gz") as tf:
        for path in sorted(STAGE_DIR.rglob("*")):
            if not path.is_file() or path in (TAR_PATH, VAULT_TAR_PATH):
                continue
            if path.suffix.lower() in EXCLUDED_SUFFIXES:
                continue
            if path.suffix.lower() in (".json", ".jsonl", ".log", ".rc", ".txt"):
                arc = path.relative_to(OUT_ROOT).as_posix()
                tf.add(path, arcname=arc, recursive=False)
                members.append(arc)
        for top_name in ("waveb_q0_q5_summary.json", "gpu_stop_safety_receipt.json"):
            top_p = OUT_ROOT / top_name
            if top_p.is_file():
                tf.add(top_p, arcname=top_name, recursive=False)
                members.append(top_name)
    digest = hashlib.sha256(TAR_PATH.read_bytes()).hexdigest()
    return digest, int(TAR_PATH.stat().st_size), members


def _run_stage_body(run_nonce: str) -> int:
    STAGE_DIR.mkdir(parents=True, exist_ok=True)
    if PID_PATH.is_file():
        try:
            existing_pid = int(PID_PATH.read_text(encoding="utf-8").strip())
        except ValueError:
            existing_pid = -1
        if _pid_is_alive(existing_pid):
            raise RuntimeError(f"Stage {STAGE} already running with live PID {existing_pid}; refusing duplicate GPU launch")
    for stale_p in (RC_PATH, VRAM_PATH, TELEMETRY_PATH, TAR_PATH, STATUS_PATH, VAULT_TAR_PATH, LORA_ONLY_PATH):
        if stale_p.is_file():
            stale_p.unlink()

    _write_status(run_nonce, "STARTING", pid=None, pid_alive=False, elapsed_s=0.0)

    repo_dir = Path(CFG["repo_dir"])
    if not repo_dir.is_dir():
        raise RuntimeError(f"Missing checked-out repo directory: {repo_dir}")

    if CFG["expected_commit_sha"] is not None:
        head_proc = subprocess.run(
            ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        actual_sha = head_proc.stdout.strip().lower()
        if actual_sha != CFG["expected_commit_sha"]:
            raise RuntimeError(f"Commit mismatch before stage {STAGE}: got {actual_sha}, expected {CFG['expected_commit_sha']}")

    stage_argv = [
        "--stage", STAGE,
        "--device", "cuda",
        "--dtype", "bfloat16",
        "--out-dir", str(OUT_ROOT),
        *CFG["extra_args"],
    ]
    env = dict(os.environ)
    env["HF_HOME"] = CFG["hf_cache_dir"]
    env["HUGGINGFACE_HUB_CACHE"] = str(Path(CFG["hf_cache_dir"]) / "hub")
    env["TOKENIZERS_PARALLELISM"] = "false"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONUNBUFFERED"] = "1"
    env.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
    env["EMFF_REPO_DIR"] = str(repo_dir)
    _prev_pypath = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{repo_dir}{os.pathsep}{_prev_pypath}" if _prev_pypath else str(repo_dir)
    env["EMFF_VRAM_JSON"] = str(VRAM_PATH)
    env["EMFF_STAGE_ARGV"] = json.dumps(stage_argv)

    TRAMPOLINE_PATH.write_bytes(CHILD_TRAMPOLINE_SOURCE.encode("utf-8"))

    t0 = time.monotonic()
    rc = 1
    timed_out = False
    error_detail: str | None = None
    line_q: "queue.Queue[str | None]" = queue.Queue()
    child_pid: int | None = None

    with LOG_PATH.open("w", encoding="utf-8", newline="\n") as log_fh:
        header = f"[stage:{STAGE}] CMD: {CFG['canonical_command']}\n"
        log_fh.write(header)
        log_fh.flush()
        sys.stdout.write(header)
        sys.stdout.flush()

        popen_kwargs: dict = {
            "cwd": str(repo_dir),
            "env": env,
            "stdin": subprocess.DEVNULL,
            "stdout": subprocess.PIPE,
            "stderr": subprocess.STDOUT,
            "text": True,
            "bufsize": 1,
        }
        if os.name != "nt":
            popen_kwargs["start_new_session"] = True
        proc = subprocess.Popen(
            [sys.executable, "-B", "-u", str(TRAMPOLINE_PATH)],
            **popen_kwargs,
        )
        child_pid = int(proc.pid)
        PID_PATH.write_bytes(f"{child_pid}\n".encode("utf-8"))
        _write_status(run_nonce, "RUNNING", pid=child_pid, pid_alive=True, elapsed_s=0.0)

        def _pump() -> None:
            assert proc.stdout is not None
            for line in proc.stdout:
                line_q.put(line)
            line_q.put(None)

        reader = threading.Thread(target=_pump, daemon=True)
        reader.start()
        hb_interval = float(CFG["heartbeat_interval_s"])
        timeout_s = CFG["stage_timeout_s"]
        last_emit = time.monotonic()
        eof = False

        try:
            while not eof or proc.poll() is None:
                now = time.monotonic()
                if timeout_s is not None and (now - t0) > float(timeout_s):
                    timed_out = True
                    error_detail = f"Stage {STAGE} exceeded stage_timeout_s={timeout_s}"
                    proc.terminate()
                    try:
                        proc.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait(timeout=15)
                    break
                try:
                    item = line_q.get(timeout=min(1.0, hb_interval))
                except queue.Empty:
                    if (time.monotonic() - last_emit) >= hb_interval:
                        elapsed_now = time.monotonic() - t0
                        hb_line = f"[HEARTBEAT stage={STAGE} elapsed_s={elapsed_now:.1f} pid={child_pid}]\n"
                        sys.stdout.write(hb_line)
                        sys.stdout.flush()
                        log_fh.write(hb_line)
                        log_fh.flush()
                        _write_status(
                            run_nonce,
                            "RUNNING",
                            pid=child_pid,
                            pid_alive=(proc.poll() is None),
                            elapsed_s=elapsed_now,
                        )
                        last_emit = time.monotonic()
                    continue
                if item is None:
                    eof = True
                    continue
                log_fh.write(item)
                log_fh.flush()
                sys.stdout.write(item)
                sys.stdout.flush()
                if (time.monotonic() - last_emit) >= hb_interval:
                    _write_status(
                        run_nonce,
                        "RUNNING",
                        pid=child_pid,
                        pid_alive=(proc.poll() is None),
                        elapsed_s=time.monotonic() - t0,
                    )
                    last_emit = time.monotonic()
            rc = int(proc.wait(timeout=30))
        except Exception as exc:
            error_detail = f"{type(exc).__name__}: {exc}"
            log_fh.write(f"[stage:{STAGE}] EXCEPTION: {error_detail}\n{traceback.format_exc()}\n")
            log_fh.flush()
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=15)
            rc = 1
        finally:
            if PID_PATH.exists():
                PID_PATH.unlink()
            reader.join(timeout=2.0)

    if timed_out and rc == 0:
        rc = 124

    vram_info: dict = {}
    if VRAM_PATH.is_file():
        vram_info = json.loads(VRAM_PATH.read_text(encoding="utf-8"))

    # Propagate child VRAM/exception error into telemetry["error"] when rc != 0 (prevents OOM masking).
    if rc != 0 and not error_detail:
        vram_err = vram_info.get("error")
        if isinstance(vram_err, str) and vram_err.strip():
            error_detail = vram_err.strip()
    if rc != 0 and not error_detail:
        stop_safety_p = OUT_ROOT / "gpu_stop_safety_receipt.json"
        if stop_safety_p.is_file():
            try:
                ss_obj = json.loads(stop_safety_p.read_text(encoding="utf-8"))
                for key in ("error", "reason", "trigger_reason", "message"):
                    val = ss_obj.get(key)
                    if isinstance(val, str) and val.strip():
                        error_detail = val.strip()
                        break
            except Exception:
                pass
    if rc != 0 and not error_detail and LOG_PATH.is_file():
        try:
            tail_lines = [
                ln.strip()
                for ln in LOG_PATH.read_text(encoding="utf-8", errors="replace").splitlines()[-20:]
                if ln.strip()
            ]
            if tail_lines:
                error_detail = " | ".join(tail_lines[-5:])[-800:]
        except Exception:
            pass

    wall_s = round(time.monotonic() - t0, 3)
    RC_PATH.write_bytes(f"{rc}\n".encode("utf-8"))

    vault_tar_sha: str | None = None
    vault_tar_bytes = 0
    vault_members: list[str] = []
    vault_err: str | None = None
    if bool(CFG.get("package_champion_vault")) and rc == 0:
        vault_tar_sha, vault_tar_bytes, vault_members, vault_err = _package_champion_lora_vault()

    telemetry = {
        "schema_version": CFG["schema_version"],
        "spec_id": CFG["spec_id"],
        "stage": STAGE,
        "run_nonce": run_nonce,
        "canonical_command": CFG["canonical_command"],
        "exit_code": int(rc),
        "timed_out": bool(timed_out),
        "error": error_detail,
        "vram_child_error": vram_info.get("error"),
        "wall_seconds": wall_s,
        "peak_cuda_allocated_bytes": int(vram_info.get("peak_cuda_allocated_bytes", 0)),
        "peak_cuda_reserved_bytes": int(vram_info.get("peak_cuda_reserved_bytes", 0)),
        "peak_cuda_allocated_gib": float(vram_info.get("peak_cuda_allocated_gib", 0.0)),
        "peak_cuda_reserved_gib": float(vram_info.get("peak_cuda_reserved_gib", 0.0)),
        "cuda_device_name": vram_info.get("cuda_device_name"),
        "allow_tf32_matmul": vram_info.get("allow_tf32_matmul"),
        "allow_tf32_cudnn": vram_info.get("allow_tf32_cudnn"),
        "excluded_suffixes": sorted(EXCLUDED_SUFFIXES),
        "checkpoints_kept_on_remote": True,
        "vault_tar_ready": vault_tar_sha is not None,
        "vault_tar_sha256": vault_tar_sha,
        "vault_tar_bytes": int(vault_tar_bytes),
        "vault_tar_members": vault_members,
        "vault_package_error": vault_err,
        "blind64_status": CFG["blind64_status"],
        "receipt_files_sha256": _receipt_file_digests(),
    }
    _write_status(
        run_nonce,
        "COMPLETED" if rc == 0 else "FAILED",
        pid=child_pid,
        pid_alive=False,
        rc_val=int(rc),
        err=error_detail,
        tar_ready=False,
        tar_sha=None,
        vault_tar_ready=(vault_tar_sha is not None),
        vault_tar_sha=vault_tar_sha,
        peak_vram_gib=float(vram_info.get("peak_cuda_allocated_gib", 0.0)),
        elapsed_s=wall_s,
    )
    _write_json_lf(TELEMETRY_PATH, telemetry)
    tar_sha, tar_bytes, tar_members = _tar_receipts()
    (STAGE_DIR / f"{STAGE}_receipts.tar.gz.sha256").write_bytes(
        f"{tar_sha}  {STAGE}_receipts.tar.gz\n".encode("utf-8")
    )
    _write_status(
        run_nonce,
        "COMPLETED" if rc == 0 else "FAILED",
        pid=child_pid,
        pid_alive=False,
        rc_val=int(rc),
        err=error_detail,
        tar_ready=TAR_PATH.is_file(),
        tar_sha=tar_sha,
        vault_tar_ready=(vault_tar_sha is not None),
        vault_tar_sha=vault_tar_sha,
        peak_vram_gib=float(vram_info.get("peak_cuda_allocated_gib", 0.0)),
        elapsed_s=wall_s,
    )
    sys.stdout.write(
        f"[stage:{STAGE}] Packaged {len(tar_members)} receipt files ({tar_bytes} bytes, sha256={tar_sha})\n"
    )
    sys.stdout.flush()

    if rc != 0:
        raise RuntimeError(f"Wave-B stage {STAGE} failed rc={rc} error={error_detail}")
    return rc


def main() -> int:
    run_nonce = str(os.environ.get("EMFF_RUN_NONCE") or CFG.get("run_nonce") or uuid.uuid4().hex[:12])
    if bool(CFG.get("detached")) and os.environ.get("EMFF_DETACHED_WORKER") != "1":
        STAGE_DIR.mkdir(parents=True, exist_ok=True)
        if PID_PATH.is_file():
            try:
                existing_pid = int(PID_PATH.read_text(encoding="utf-8").strip())
            except ValueError:
                existing_pid = -1
            if _pid_is_alive(existing_pid):
                raise RuntimeError(
                    f"Stage {STAGE} already running with live PID {existing_pid}; refusing duplicate GPU launch"
                )
        src_path = Path(__file__).resolve() if "__file__" in globals() else None
        if src_path is not None and src_path.is_file():
            SUPERVISOR_PATH.write_bytes(src_path.read_bytes())
        else:
            raise RuntimeError("Detached launch requires a file-backed stage script")
        worker_env = dict(os.environ)
        worker_env["EMFF_DETACHED_WORKER"] = "1"
        worker_env["EMFF_RUN_NONCE"] = run_nonce
        worker_log = STAGE_DIR / f"{STAGE}_supervisor.log"
        sup_fh = worker_log.open("w", encoding="utf-8", newline="\n")
        try:
            sup_kwargs: dict = {
                "env": worker_env,
                "stdin": subprocess.DEVNULL,
                "stdout": sup_fh,
                "stderr": subprocess.STDOUT,
            }
            if os.name != "nt":
                sup_kwargs["start_new_session"] = True
            sup_proc = subprocess.Popen([sys.executable, "-B", "-u", str(SUPERVISOR_PATH)], **sup_kwargs)
        finally:
            sup_fh.close()
        deadline = time.monotonic() + 2.0
        while time.monotonic() < deadline and not STATUS_PATH.is_file():
            time.sleep(0.05)
        launch_info = {
            "ok": True,
            "stage": STAGE,
            "detached": True,
            "run_nonce": run_nonce,
            "supervisor_pid": int(sup_proc.pid),
            "status_path": str(STATUS_PATH),
        }
        print(CFG["detached_begin"])
        print(json.dumps(launch_info, sort_keys=True, ensure_ascii=True, allow_nan=False))
        print(CFG["detached_end"])
        return 0
    return _run_stage_body(run_nonce)


if __name__ == "__main__":
    main()
'''


_PROBE_TEMPLATE = r'''"""Lightweight Colab kernel heartbeat probe for WebSocket reconnect recovery."""
from __future__ import annotations

import json
import os
from pathlib import Path
import time

CFG = json.loads(__CFG_JSON_EXPR__)


def _pid_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def main() -> None:
    info: dict = {
        "ok": True,
        "ts_unix": round(time.time(), 3),
        "stage": CFG["stage"],
        "cuda_available": False,
        "gpu_name": None,
        "mem_free_mib": None,
        "mem_total_mib": None,
        "mem_allocated_mib": None,
        "mem_reserved_mib": None,
        "rc_exists": False,
        "rc_value": None,
        "pid_exists": False,
        "pid_alive": False,
        "tar_exists": False,
        "tar_bytes": 0,
        "status_exists": False,
        "status": None,
        "log_bytes": 0,
        "log_tail": [],
    }
    try:
        import torch

        if torch.cuda.is_available():
            info["cuda_available"] = True
            info["gpu_name"] = str(torch.cuda.get_device_properties(0).name)
            free_b, total_b = torch.cuda.mem_get_info(0)
            info["mem_free_mib"] = round(float(free_b) / float(1024 ** 2), 2)
            info["mem_total_mib"] = round(float(total_b) / float(1024 ** 2), 2)
            info["mem_allocated_mib"] = round(float(torch.cuda.memory_allocated(0)) / float(1024 ** 2), 2)
            info["mem_reserved_mib"] = round(float(torch.cuda.memory_reserved(0)) / float(1024 ** 2), 2)
    except Exception as exc:
        info["cuda_probe_error"] = f"{type(exc).__name__}: {exc}"

    if CFG["stage"] and CFG["out_root"]:
        st = str(CFG["stage"])
        st_dir = Path(CFG["out_root"]) / st
        rc_p = st_dir / f"{st}.rc"
        pid_p = st_dir / f"{st}.pid"
        tar_p = st_dir / f"{st}_receipts.tar.gz"
        status_p = st_dir / f"{st}_status.json"
        log_p = st_dir / f"{st}.log"
        if rc_p.is_file():
            info["rc_exists"] = True
            raw_rc = rc_p.read_text(encoding="utf-8", errors="replace").strip()
            try:
                info["rc_value"] = int(raw_rc)
            except ValueError:
                info["rc_value"] = None
        if pid_p.is_file():
            info["pid_exists"] = True
            raw_pid = pid_p.read_text(encoding="utf-8", errors="replace").strip()
            try:
                info["pid_alive"] = _pid_alive(int(raw_pid))
            except ValueError:
                info["pid_alive"] = False
        if tar_p.is_file():
            info["tar_exists"] = True
            info["tar_bytes"] = int(tar_p.stat().st_size)
        if status_p.is_file():
            info["status_exists"] = True
            try:
                info["status"] = json.loads(status_p.read_text(encoding="utf-8"))
            except Exception:
                info["status"] = None
        if log_p.is_file():
            info["log_bytes"] = int(log_p.stat().st_size)
            lines = log_p.read_text(encoding="utf-8", errors="replace").splitlines()
            info["log_tail"] = lines[-10:]

    print(CFG["begin"])
    print(json.dumps(info, sort_keys=True, ensure_ascii=True, allow_nan=False))
    print(CFG["end"])


if __name__ == "__main__":
    main()
'''


def render_bootstrap_script(
    repo_url: str,
    branch: str,
    commit_sha: str,
    out_root: str,
    *,
    repo_dir: str = DEFAULT_REMOTE_REPO_DIR,
    hf_cache_dir: str = DEFAULT_HF_CACHE_DIR,
    hf_repo_id: str = PINNED_QWEN35_REPO_ID,
    hf_revision: str = PINNED_QWEN35_REVISION,
    min_vram_gib: float = MIN_L4_VRAM_GIB,
) -> str:
    """Render the single-L4 bootstrap script checking GPU, checkout, deps, and HF cache."""
    clean_url = _validate_repo_url(repo_url)
    clean_branch = _validate_branch(branch)
    clean_sha = _validate_commit_sha(commit_sha)
    clean_out = _validate_posix_path(out_root, "out_root")
    clean_repo_dir = _validate_posix_path(repo_dir, "repo_dir")
    clean_hf_cache = _validate_posix_path(hf_cache_dir, "hf_cache_dir")
    clean_hf_rev = _validate_commit_sha(hf_revision)
    if not isinstance(hf_repo_id, str) or not re.fullmatch(r"[A-Za-z0-9._\-]+/[A-Za-z0-9._\-]+", hf_repo_id):
        raise TemplateValidationError(f"Invalid hf_repo_id: {hf_repo_id!r}")
    if float(min_vram_gib) <= 0.0:
        raise TemplateValidationError(f"min_vram_gib must be positive, got {min_vram_gib!r}")

    cfg: dict[str, object] = {
        "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
        "spec_id": COLAB_DRIVER_SPEC_ID,
        "stage": "bootstrap",
        "repo_url": clean_url,
        "branch": clean_branch,
        "commit_sha": clean_sha,
        "out_root": clean_out,
        "repo_dir": clean_repo_dir,
        "hf_cache_dir": clean_hf_cache,
        "hf_repo_id": hf_repo_id,
        "hf_revision": clean_hf_rev,
        "min_vram_gib": float(min_vram_gib),
        "blind64_status": BLIND64_HOLD_STATUS,
        "status_schema_version": STAGE_STATUS_SCHEMA_VERSION,
    }
    rendered = _BOOTSTRAP_TEMPLATE.replace("__CFG_JSON_EXPR__", _embed_config_json(cfg))
    return _normalize_lf(rendered)


def render_stage_script(
    stage: str,
    out_root: str,
    extra_args: Sequence[str] | None = None,
    *,
    repo_dir: str = DEFAULT_REMOTE_REPO_DIR,
    hf_cache_dir: str = DEFAULT_HF_CACHE_DIR,
    expected_commit_sha: str | None = None,
    heartbeat_interval_s: float = 25.0,
    stage_timeout_s: float | None = None,
    detached: bool = False,
    package_champion_vault: bool = False,
    run_nonce: str | None = None,
    allow_preflight_step_override: bool = False,
) -> str:
    """Render a remote Colab execution script for one Choice-A stage (`q0`..`q5`)."""
    st = str(stage).strip().lower()
    if st not in WAVEB_COMPUTE_STAGES:
        raise TemplateValidationError(
            f"Unsupported stage={stage!r}; Choice A permits ONLY {WAVEB_COMPUTE_STAGES} (never q6/q7/all)"
        )
    clean_out = _validate_posix_path(out_root, "out_root")
    clean_repo_dir = _validate_posix_path(repo_dir, "repo_dir")
    clean_hf_cache = _validate_posix_path(hf_cache_dir, "hf_cache_dir")
    clean_extra = list(
        validate_extra_args(
            extra_args,
            stage=st,
            allow_preflight_step_override=allow_preflight_step_override,
        )
    )
    clean_sha = _validate_commit_sha(expected_commit_sha) if expected_commit_sha is not None else None
    clean_nonce: str | None = None
    if run_nonce is not None:
        if not isinstance(run_nonce, str) or not _SAFE_NONCE_RE.fullmatch(run_nonce.strip()):
            raise TemplateValidationError(f"Invalid run_nonce: {run_nonce!r}")
        clean_nonce = run_nonce.strip()
    hb_s = float(heartbeat_interval_s)
    if hb_s <= 0.0:
        raise TemplateValidationError(f"heartbeat_interval_s must be > 0, got {heartbeat_interval_s!r}")
    to_s = None if stage_timeout_s is None else float(stage_timeout_s)
    if to_s is not None and to_s <= 0.0:
        raise TemplateValidationError(f"stage_timeout_s must be > 0 when set, got {stage_timeout_s!r}")

    canonical_cli = (
        f"python -B -u -m research.stage22_waveb_glue.waveb_q0_q5_pipeline "
        f"--stage {st} --device cuda --dtype bfloat16 --out-dir {clean_out}"
        + ((" " + " ".join(clean_extra)) if clean_extra else "")
    )
    cfg: dict[str, object] = {
        "schema_version": COLAB_DRIVER_SCHEMA_VERSION,
        "spec_id": COLAB_DRIVER_SPEC_ID,
        "status_schema_version": STAGE_STATUS_SCHEMA_VERSION,
        "stage": st,
        "out_root": clean_out,
        "repo_dir": clean_repo_dir,
        "hf_cache_dir": clean_hf_cache,
        "expected_commit_sha": clean_sha,
        "extra_args": clean_extra,
        "canonical_command": canonical_cli,
        "heartbeat_interval_s": hb_s,
        "stage_timeout_s": to_s,
        "detached": bool(detached),
        "package_champion_vault": bool(package_champion_vault),
        "vault_tar_name": CHAMPION_LORA_VAULT_TAR_NAME,
        "lora_only_filename": CHAMPION_LORA_ONLY_FILENAME,
        "run_nonce": clean_nonce,
        "detached_begin": DETACHED_LAUNCH_BEGIN_MARKER,
        "detached_end": DETACHED_LAUNCH_END_MARKER,
        "blind64_status": BLIND64_HOLD_STATUS,
    }
    rendered = _STAGE_TEMPLATE.replace("__STAGE_NAME__", st).replace(
        "__CFG_JSON_EXPR__", _embed_config_json(cfg)
    )
    return _normalize_lf(rendered)


def render_kernel_probe_script(
    *,
    stage: str | None = None,
    out_root: str | None = None,
) -> str:
    """Render a lightweight heartbeat probe for WebSocket reconnect recovery."""
    clean_stage: str | None = None
    clean_out: str | None = None
    if stage is not None:
        st = str(stage).strip().lower()
        if st not in ("bootstrap", *WAVEB_COMPUTE_STAGES):
            raise TemplateValidationError(f"Invalid probe stage: {stage!r}")
        clean_stage = st
    if out_root is not None:
        clean_out = _validate_posix_path(out_root, "out_root")

    cfg: dict[str, object] = {
        "stage": clean_stage,
        "out_root": clean_out,
        "begin": PROBE_BEGIN_MARKER,
        "end": PROBE_END_MARKER,
    }
    rendered = _PROBE_TEMPLATE.replace("__CFG_JSON_EXPR__", _embed_config_json(cfg))
    return _normalize_lf(rendered)


__all__ = [
    "TemplateValidationError",
    "render_bootstrap_script",
    "render_kernel_probe_script",
    "render_stage_script",
    "validate_extra_args",
]
