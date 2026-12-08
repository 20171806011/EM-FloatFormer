"""Q7 Kernel Admission Benchmark, Runtime Dispatch Tracer & M3B.1d Artifact Runner.

CPU-import-safe: ``transformers`` is lazy-imported ONLY inside GPU execution paths so
unit tests in ``tests/test_q7_kernel_benchmark.py`` execute on CPU without ``transformers``
or CUDA installed.

Key Capabilities:
  1. Real runtime dispatch tracing (``DispatchTraceRecorder`` / ``trace_qwen35_deltanet_dispatch``)
     across ``train_fwd_bwd``, ``prefill``, and ``decode_1tok`` phases by inspecting
     ``__wrapped__`` closure nonlocals (``implementation``, ``is_new_implementation``) AND
     wrapping the 4 ``modeling_qwen3_5`` kernel globals + hooking all 24 ``linear_attn`` modules.
  2. Strict subprocess-isolated Q7 backend qualification (``pytorch_ref`` FIRST, then isolated
     ``fast_stack`` wheel probe/install without altering ``torch``, CUDA, or ``transformers``).
  3. Same-backend Gate C (``528/528`` bitwise equality, ``max_abs_diff == 0.0``), Gate D,
     Q1 ``verify_ebq_hybrid_cache_fork`` (``192`` distinct pointers, ``A->B`` & ``B->A`` parity),
     finite gradient determinism & repeatable Arm A / Arm B optimizer updates, pristine weight
     reload verification, Step 5 microbench (``10+30``), and ``benchmark_q7_workloads``.
  4. Bridge stream manifest builder (``build_bridge_stream_manifest``), ``B>1`` parity runner
     (``run_b_gt_1_parity_suite`` for ``frozen`` and ``prefix_latched``), and hardware-locked
     admission evaluator (``evaluate_q7_admission``).
"""
from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import functools
import gc
import hashlib
import importlib
import importlib.metadata
import inspect
import json
import logging
import math
import re
import subprocess
import sys
import tempfile
import time
import warnings
from pathlib import Path
from typing import Any, Iterator, Mapping, Sequence

import numpy as np
import torch

from .analytic_sim import generate_stress_suite_1000
from .atomic_suite import (
    M3B_TRAIN_FAMILY_MIX,
    flatten_m3b_twin_pairs,
    generate_m3b_anchor_candidates,
    generate_m3b_curve_panels,
    generate_m3b_train_twins,
)
from .colab_utils import sanitize_for_hygiene
from .gated_lora import (
    CacheIdentityKey,
    ConversationSignalSession,
    PrefixLatchedLoRALinear,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    QWEN35_NUM_TEXT_LAYERS,
    build_causal_gate_mask,
    inject_gated_lora_qwen35,
    lora_parameters,
    modality_gate_context,
    verify_ebq_hybrid_cache_fork,
)
from .iq_frontend import ReversibleIQFrontend, TOTAL_PAGE_TOKENS
from .public_datasets import PUBLIC_RF_ASSETS, fetch_public_asset
from .run_stage14a_qwen_verify import (
    _chunked_vocab_ce_loss,
    _run_clean_prompt_batch_trace,
    _tensor_sha256,
    build_diverse_256_prompts,
)
from .stage14b_align import sha256_file
from .stage15_train import (
    DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH,
    benchmark_q7_workloads,
    build_or_load_m3b_pretokenized_stream,
    build_train_real_iq_pool,
    compute_and_backward_stage15_example,
    compute_state_dict_sha256,
    configure_frontend_trainability,
    extract_lora_state_dict,
    load_shared_lora_init,
    load_stage14b_frontend_checkpoint,
    load_stage15_config,
    prepare_stage15_anchor_tensors,
    prepare_stage15_grounded_tensors,
    run_eval_b_gt_1_parity_cli,
    snapshot_frontend_q_and_hashes,
    verify_clean_bypass_parity,
)

KERNEL_GLOBAL_NAMES: tuple[str, ...] = (
    "causal_conv1d_fn",
    "causal_conv1d_update",
    "torch_chunk_gated_delta_rule",
    "torch_recurrent_gated_delta_rule",
)

KERNEL_EXPECTED_FAST_ORIGINS: dict[str, str] = {
    "causal_conv1d_fn": "causal_conv1d",
    "causal_conv1d_update": "causal_conv1d",
    "torch_chunk_gated_delta_rule": "fla",
    "torch_recurrent_gated_delta_rule": "fla",
}

REQUIRED_TRACE_PHASES: tuple[str, ...] = ("train_fwd_bwd", "prefill", "decode_1tok")

PHASE_ROUTING_EXPECTATIONS: dict[str, dict[str, tuple[str, ...]]] = {
    "train_fwd_bwd": {
        "active": ("causal_conv1d_fn", "torch_chunk_gated_delta_rule"),
        "inactive": ("causal_conv1d_update", "torch_recurrent_gated_delta_rule"),
    },
    "prefill": {
        "active": ("causal_conv1d_fn", "torch_chunk_gated_delta_rule"),
        "inactive": ("causal_conv1d_update", "torch_recurrent_gated_delta_rule"),
    },
    "decode_1tok": {
        "active": ("causal_conv1d_update", "torch_recurrent_gated_delta_rule"),
        "inactive": ("causal_conv1d_fn", "torch_chunk_gated_delta_rule"),
    },
}

DEFAULT_FLA_PIN_CANDIDATES: tuple[tuple[str, ...], ...] = (
    ("fla-core==0.6.1", "flash-linear-attention==0.6.1"),
    ("fla-core==0.5.2", "flash-linear-attention==0.5.2"),
)


_EMAIL_RE = re.compile(r"[\w.%+-]+@[\w.-]+\.[A-Za-z]{2,}")


def _sanitize_text_and_emails(text: str, *, preserve_json_escapes: bool | None = None) -> str:
    cleaned = sanitize_for_hygiene(str(text), preserve_json_escapes=preserve_json_escapes)
    return _EMAIL_RE.sub("<EMAIL>", cleaned)


def _sanitized_json_text(obj: Any) -> str:
    raw = json.dumps(obj, indent=2, allow_nan=False)
    return _sanitize_text_and_emails(raw)


def write_sanitized_json(path: Path | str, obj: Any) -> Path:
    """Write hygiene-sanitized finite JSON to ``path``."""
    p = Path(path).resolve()
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(_sanitized_json_text(obj) + "\n", encoding="utf-8")
    return p


def _strip_fallback_warning_text(msg: str) -> str:
    return _sanitize_text_and_emails(str(msg), preserve_json_escapes=False).strip()[:300]


def inspect_kernel_binding(fn: Any, op_name: str) -> dict[str, Any]:
    """Unwrap ``__wrapped__`` chain to inspect hub_kernels closure nonlocals & origin.

    In ``transformers==5.24.0``, ``@use_kernel_func_from_hub_with_fallback`` binds
    ``implementation`` and ``is_new_implementation`` in closure nonlocals at import time.
    """
    if op_name not in KERNEL_EXPECTED_FAST_ORIGINS:
        raise KeyError(f"Unknown kernel op_name={op_name!r}")
    if fn is None:
        return {
            "op_name": op_name,
            "callable_present": False,
            "closure_found": False,
            "is_new_implementation": False,
            "is_fast_kernel": False,
            "impl_module": "",
            "impl_qualname": "",
            "expected_origin_prefix": KERNEL_EXPECTED_FAST_ORIGINS[op_name],
        }

    cur: Any = fn
    visited: set[int] = set()
    closure_found = False
    impl: Any = fn
    is_new_impl = False

    for _ in range(16):
        if id(cur) in visited:
            break
        visited.add(id(cur))
        try:
            cvars = inspect.getclosurevars(cur)
            nonlocals = cvars.nonlocals or {}
        except Exception:
            nonlocals = {}
        if "implementation" in nonlocals:
            closure_found = True
            impl = nonlocals["implementation"]
            if "is_new_implementation" in nonlocals:
                is_new_impl = bool(nonlocals["is_new_implementation"])
            else:
                impl_mod_tmp = str(getattr(impl, "__module__", "") or "")
                is_new_impl = (impl is not None) and (not impl_mod_tmp.startswith("transformers."))
            break
        nxt = getattr(cur, "__wrapped__", None)
        if nxt is None:
            break
        cur = nxt

    impl_module = str(getattr(impl, "__module__", "") or "")
    impl_qualname = str(getattr(impl, "__qualname__", getattr(impl, "__name__", "")) or "")
    exp_prefix = KERNEL_EXPECTED_FAST_ORIGINS[op_name]
    origin_ok = (
        bool(impl_module)
        and (not impl_module.startswith("transformers."))
        and impl_module.startswith(exp_prefix)
    )
    is_fast_kernel = bool(is_new_impl and origin_ok)
    return {
        "op_name": op_name,
        "callable_present": True,
        "closure_found": bool(closure_found),
        "is_new_implementation": bool(is_new_impl),
        "is_fast_kernel": bool(is_fast_kernel),
        "impl_module": impl_module,
        "impl_qualname": impl_qualname,
        "expected_origin_prefix": exp_prefix,
    }


def _find_linear_attn_modules(model: torch.nn.Module) -> list[tuple[str, torch.nn.Module]]:
    found: list[tuple[str, torch.nn.Module]] = []
    for name, mod in model.named_modules():
        if name.endswith(".linear_attn") or name == "linear_attn" or type(mod).__name__ in {
            "Qwen3_5GatedDeltaNet",
            "_StatefulMockDeltaNet",
        }:
            found.append((name, mod))
    return found


def _infer_seq_len_from_call(args: Sequence[Any], kwargs: Mapping[str, Any]) -> int | None:
    for key in ("hidden_states", "query", "q", "x", "input"):
        val = kwargs.get(key)
        if torch.is_tensor(val) and val.ndim >= 2:
            return int(val.shape[1]) if val.ndim >= 3 else int(val.shape[-1])
    for arg in args:
        if torch.is_tensor(arg) and arg.ndim >= 3:
            return int(arg.shape[1])
    for val in kwargs.values():
        if torch.is_tensor(val) and val.ndim >= 3:
            return int(val.shape[1])
    return None


class _FallbackWarningLogHandler(logging.Handler):
    def __init__(self, sink: list[str]) -> None:
        super().__init__(level=logging.WARNING)
        self._sink = sink

    def emit(self, record: logging.LogRecord) -> None:
        msg = self.format(record)
        low = msg.lower()
        if any(tok in low for tok in ("falling back", "causal_conv1d", "flash-linear-attention", "flash_linear_attention", "fla")):
            self._sink.append(_strip_fallback_warning_text(msg))


class DispatchTraceRecorder:
    """Multi-phase runtime dispatch tracer for Qwen3.5 GatedDeltaNet + causal_conv1d."""

    def __init__(self, model: torch.nn.Module, *, modeling_module: Any = None) -> None:
        self._model = model
        self._modeling_module = (
            modeling_module
            if modeling_module is not None
            else importlib.import_module("transformers.models.qwen3_5.modeling_qwen3_5")
        )
        self._linear_attn_modules = _find_linear_attn_modules(model)
        self._bindings: dict[str, dict[str, Any]] = {
            op: inspect_kernel_binding(getattr(self._modeling_module, op, None), op)
            for op in KERNEL_GLOBAL_NAMES
        }
        self._phases: dict[str, dict[str, Any]] = {}

    @property
    def bindings(self) -> dict[str, dict[str, Any]]:
        return {k: dict(v) for k, v in self._bindings.items()}

    @contextlib.contextmanager
    def phase(self, phase_name: str) -> Iterator[dict[str, Any]]:
        p_name = str(phase_name)
        phase_rec: dict[str, Any] = {
            "phase": p_name,
            "linear_attn_calls": 0,
            "linear_attn_seq_lens": [],
            "model_use_kernels": bool(getattr(self._model, "_use_kernels", False)),
            "ops": {
                op: {
                    "calls": 0,
                    "seq_lens": [],
                    "is_fast_kernel": bool(self._bindings[op]["is_fast_kernel"]),
                    "is_new_implementation": bool(self._bindings[op]["is_new_implementation"]),
                    "impl_module": str(self._bindings[op]["impl_module"]),
                    "impl_qualname": str(self._bindings[op]["impl_qualname"]),
                    "closure_found": bool(self._bindings[op]["closure_found"]),
                }
                for op in KERNEL_GLOBAL_NAMES
            },
            "fallback_warnings": [],
        }
        self._phases[p_name] = phase_rec

        orig_globals: dict[str, Any] = {}
        hooks: list[Any] = []
        warn_sink: list[str] = phase_rec["fallback_warnings"]
        log_handler = _FallbackWarningLogHandler(warn_sink)
        tf_logger = logging.getLogger("transformers")
        tf_logger.addHandler(log_handler)

        def _make_global_wrapper(op_key: str, orig_fn: Any) -> Any:
            @functools.wraps(orig_fn)
            def _wrapped(*args: Any, **kwargs: Any) -> Any:
                op_entry = phase_rec["ops"][op_key]
                op_entry["calls"] += 1
                slen = _infer_seq_len_from_call(args, kwargs)
                if slen is not None and len(op_entry["seq_lens"]) < 32:
                    op_entry["seq_lens"].append(int(slen))
                return orig_fn(*args, **kwargs)

            return _wrapped

        def _linear_attn_hook(mod: torch.nn.Module, args: tuple[Any, ...], kwargs_or_out: Any = None, output: Any = None) -> None:
            phase_rec["linear_attn_calls"] += 1
            if hasattr(mod, "_use_kernels") and bool(getattr(mod, "_use_kernels")):
                phase_rec["model_use_kernels"] = True
            slen = None
            if args and torch.is_tensor(args[0]) and args[0].ndim >= 2:
                slen = int(args[0].shape[1]) if args[0].ndim >= 3 else int(args[0].shape[0])
            if slen is not None and len(phase_rec["linear_attn_seq_lens"]) < 32:
                phase_rec["linear_attn_seq_lens"].append(int(slen))

        try:
            for op in KERNEL_GLOBAL_NAMES:
                orig_fn = getattr(self._modeling_module, op, None)
                if callable(orig_fn):
                    orig_globals[op] = orig_fn
                    setattr(self._modeling_module, op, _make_global_wrapper(op, orig_fn))

            for _, mod in self._linear_attn_modules:
                hooks.append(mod.register_forward_hook(_linear_attn_hook))

            with warnings.catch_warnings(record=True) as caught_warnings:
                warnings.simplefilter("always")
                yield phase_rec
                for w in caught_warnings:
                    w_txt = str(w.message)
                    low = w_txt.lower()
                    if any(tok in low for tok in ("falling back", "causal_conv1d", "flash-linear-attention", "flash_linear_attention", "fla")):
                        cleaned_w = _strip_fallback_warning_text(w_txt)
                        if cleaned_w not in warn_sink:
                            warn_sink.append(cleaned_w)
        finally:
            for hk in hooks:
                try:
                    hk.remove()
                except Exception:
                    pass
            for op, orig_fn in orig_globals.items():
                setattr(self._modeling_module, op, orig_fn)
            tf_logger.removeHandler(log_handler)

    def summary(self) -> dict[str, Any]:
        conv_fast = bool(
            self._bindings["causal_conv1d_fn"]["is_fast_kernel"]
            and self._bindings["causal_conv1d_update"]["is_fast_kernel"]
        )
        fla_fast = bool(
            self._bindings["torch_chunk_gated_delta_rule"]["is_fast_kernel"]
            and self._bindings["torch_recurrent_gated_delta_rule"]["is_fast_kernel"]
        )
        if conv_fast and fla_fast:
            fast_status = "full"
        elif fla_fast:
            fast_status = "partial_fla_only"
        elif conv_fast:
            fast_status = "partial_conv_only"
        else:
            fast_status = "none"

        return {
            "num_linear_attn_modules": len(self._linear_attn_modules),
            "model_use_kernels": bool(getattr(self._model, "_use_kernels", False)),
            "bindings": self.bindings,
            "active_fast_kernels": {op: bool(self._bindings[op]["is_fast_kernel"]) for op in KERNEL_GLOBAL_NAMES},
            "fast_stack_status": fast_status,
            "phases": {k: dict(v) for k, v in self._phases.items()},
        }


@contextlib.contextmanager
def trace_qwen35_deltanet_dispatch(
    model: torch.nn.Module,
    *,
    modeling_module: Any = None,
    phase: str = "unknown",
    recorder: DispatchTraceRecorder | None = None,
) -> Iterator[DispatchTraceRecorder]:
    """Context manager wrapping Qwen3.5 DeltaNet globals and 24 ``linear_attn`` hooks."""
    rec = recorder if recorder is not None else DispatchTraceRecorder(model, modeling_module=modeling_module)
    with rec.phase(phase):
        yield rec


def evaluate_dispatch_trace(
    trace_summary: Mapping[str, Any],
    *,
    expected_backend: str = "pytorch_ref",
    expected_num_linear_attn: int = 24,
    installed_packages: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Verify runtime routing invariants and active fast-kernel origins across all 3 phases."""
    failures: list[str] = []
    n_la = int(trace_summary.get("num_linear_attn_modules", 0))
    if n_la != int(expected_num_linear_attn):
        failures.append(f"num_linear_attn_modules={n_la} != expected {expected_num_linear_attn}")

    phases = trace_summary.get("phases", {})
    routing_by_phase: dict[str, dict[str, Any]] = {}
    for p_name in REQUIRED_TRACE_PHASES:
        if p_name not in phases:
            failures.append(f"Missing required dispatch phase: {p_name}")
            continue
        p_rec = phases[p_name]
        la_calls = int(p_rec.get("linear_attn_calls", 0))
        ops = p_rec.get("ops", {})
        exp = PHASE_ROUTING_EXPECTATIONS[p_name]
        phase_ok = True

        if la_calls < int(expected_num_linear_attn):
            phase_ok = False
            failures.append(f"{p_name}: linear_attn_calls={la_calls} < {expected_num_linear_attn}")
        if p_name == "prefill" and la_calls != int(expected_num_linear_attn):
            phase_ok = False
            failures.append(f"{p_name}: expected exact {expected_num_linear_attn} linear_attn calls, got {la_calls}")
        if p_name == "decode_1tok" and (la_calls % max(1, int(expected_num_linear_attn))) != 0:
            phase_ok = False
            failures.append(f"{p_name}: linear_attn_calls={la_calls} not a multiple of {expected_num_linear_attn}")

        for op in exp["active"]:
            c = int(ops.get(op, {}).get("calls", 0))
            if c != la_calls:
                phase_ok = False
                failures.append(f"{p_name}: active op {op} calls={c} != linear_attn_calls={la_calls}")
        for op in exp["inactive"]:
            c = int(ops.get(op, {}).get("calls", 0))
            if c != 0:
                phase_ok = False
                failures.append(f"{p_name}: inactive op {op} had unexpected calls={c}")

        routing_by_phase[p_name] = {
            "linear_attn_calls": la_calls,
            "op_calls": {op: int(ops.get(op, {}).get("calls", 0)) for op in KERNEL_GLOBAL_NAMES},
            "fallback_warnings": list(p_rec.get("fallback_warnings", [])),
            "routing_passed": phase_ok,
        }

    fast_status = str(trace_summary.get("fast_stack_status", "none"))
    active_fast = dict(trace_summary.get("active_fast_kernels", {}))
    all_warnings = [
        w
        for p_name in REQUIRED_TRACE_PHASES
        for w in phases.get(p_name, {}).get("fallback_warnings", [])
    ]

    if expected_backend == "pytorch_ref":
        if fast_status != "none" or any(bool(v) for v in active_fast.values()):
            failures.append(f"pytorch_ref expected fast_stack_status='none', got {fast_status!r} ({active_fast})")
    elif expected_backend == "fast_stack":
        def _norm_pkg_key(name: str) -> str:
            return re.sub(r"[-_.]+", "_", str(name).strip().lower())

        def _pkg_installed(entry: Any) -> bool:
            if isinstance(entry, Mapping):
                return bool(entry.get("installed", False))
            return bool(entry)

        if installed_packages:
            norm_pkgs = {_norm_pkg_key(k): v for k, v in installed_packages.items()}
            conv_inst = _pkg_installed(norm_pkgs.get("causal_conv1d"))
            if "flash_linear_attention" in norm_pkgs:
                fla_inst = _pkg_installed(norm_pkgs["flash_linear_attention"])
            else:
                fla_inst = _pkg_installed(norm_pkgs.get("fla_core"))
            if not (conv_inst or fla_inst):
                failures.append(
                    "fast_stack requested with non-empty installed_packages, "
                    "but neither flash-linear-attention/fla-core nor causal-conv1d is installed"
                )
        else:
            conv_inst = (
                fast_status in {"full", "partial_conv_only"}
                or bool(active_fast.get("causal_conv1d_fn"))
                or bool(active_fast.get("causal_conv1d_update"))
            )
            fla_inst = (
                fast_status in {"full", "partial_fla_only"}
                or bool(active_fast.get("torch_chunk_gated_delta_rule"))
                or bool(active_fast.get("torch_recurrent_gated_delta_rule"))
            )
        if fast_status == "none":
            failures.append("fast_stack has zero active fast kernels")
        if conv_inst and not (active_fast.get("causal_conv1d_fn") and active_fast.get("causal_conv1d_update")):
            failures.append(f"causal-conv1d installed but conv fast kernels inactive: {active_fast}")
        if fla_inst and not (
            active_fast.get("torch_chunk_gated_delta_rule")
            and active_fast.get("torch_recurrent_gated_delta_rule")
        ):
            failures.append(f"flash-linear-attention installed but DeltaNet fast kernels inactive: {active_fast}")
        for w in all_warnings:
            low = w.lower()
            if fla_inst and (
                "flash-linear-attention" in low
                or "flash_linear_attention" in low
                or "chunk_gated_delta_rule" in low
                or "fused_recurrent_gated_delta_rule" in low
            ):
                failures.append(f"fast_stack emitted DeltaNet fallback warning: {w}")
            if conv_inst and ("causal_conv1d" in low or "causal-conv1d" in low):
                failures.append(f"fast_stack emitted causal_conv1d fallback warning: {w}")
    else:
        failures.append(f"Unknown expected_backend={expected_backend!r}")

    return {
        "passed": len(failures) == 0,
        "expected_backend": expected_backend,
        "fast_stack_status": fast_status,
        "active_fast_kernels": active_fast,
        "routing_by_phase": routing_by_phase,
        "failures": failures,
    }


def _core_stack_versions() -> dict[str, str]:
    import transformers  # lazy GPU-only import

    return {
        "python": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
        "torch": str(torch.__version__),
        "cuda": str(getattr(torch.version, "cuda", None) or ""),
        "transformers": str(transformers.__version__),
    }


def _dist_record_sha256(dist_name: str) -> tuple[str | None, str | None]:
    try:
        dist = importlib.metadata.distribution(dist_name)
        ver = str(dist.version)
        rec_text = dist.read_text("RECORD")
        if rec_text is not None:
            rec_sha = hashlib.sha256(rec_text.encode("utf-8", errors="replace")).hexdigest()
            return ver, rec_sha
        return ver, None
    except Exception:
        return None, None


def probe_and_install_fast_wheels(
    *,
    fla_candidates: Sequence[Sequence[str]] = DEFAULT_FLA_PIN_CANDIDATES,
    probe_causal_conv1d: bool = True,
) -> dict[str, Any]:
    """Install binary-only pinned fast-kernel wheels without altering torch, CUDA, or transformers."""
    pre_stack = _core_stack_versions()
    result: dict[str, Any] = {
        "schema": "q7_wheel_probe_v1",
        "pre_stack": pre_stack,
        "post_stack": dict(pre_stack),
        "core_stack_pinned": True,
        "causal_conv1d": {
            "installed": False,
            "version": None,
            "wheel_filenames": [],
            "wheel_sha256s": {},
            "dist_record_sha256": None,
            "note": "not_probed",
        },
        "flash_linear_attention": {
            "installed": False,
            "version": None,
            "fla_core_version": None,
            "wheel_filenames": [],
            "wheel_sha256s": {},
            "dist_record_sha256": None,
            "fla_core_record_sha256": None,
            "note": "not_probed",
        },
        "triton_version": None,
        "errors": [],
    }

    try:
        tr_ver, _ = _dist_record_sha256("triton")
        result["triton_version"] = tr_ver
    except Exception:
        pass

    def _download_and_install_wheel_group(specs: Sequence[str], *, check_import_cmd: str) -> tuple[bool, dict[str, Any]]:
        info: dict[str, Any] = {
            "wheel_filenames": [],
            "wheel_sha256s": {},
            "note": "",
        }
        with tempfile.TemporaryDirectory() as td:
            wh_dir = Path(td) / "wheels"
            wh_dir.mkdir(parents=True, exist_ok=True)
            dl_cmd = [
                sys.executable,
                "-m",
                "pip",
                "download",
                "--only-binary",
                ":all:",
                "--no-deps",
                "-d",
                str(wh_dir),
                *[str(s) for s in specs],
            ]
            cp_dl = subprocess.run(dl_cmd, capture_output=True, text=True, timeout=180, check=False)
            if cp_dl.returncode != 0:
                tail = (cp_dl.stderr or cp_dl.stdout or "").strip().splitlines()
                info["note"] = _strip_fallback_warning_text(tail[-1] if tail else f"pip_download_rc={cp_dl.returncode}")
                return False, info

            wheels = sorted(wh_dir.glob("*.whl"))
            if not wheels:
                info["note"] = "no_wheels_downloaded"
                return False, info
            for wp in wheels:
                info["wheel_filenames"].append(wp.name)
                info["wheel_sha256s"][wp.name] = sha256_file(wp)

            inst_cmd = [
                sys.executable,
                "-m",
                "pip",
                "install",
                "--no-index",
                "--no-deps",
                "--find-links",
                str(wh_dir),
                *[str(wp) for wp in wheels],
            ]
            cp_in = subprocess.run(inst_cmd, capture_output=True, text=True, timeout=180, check=False)
            if cp_in.returncode != 0:
                tail = (cp_in.stderr or cp_in.stdout or "").strip().splitlines()
                info["note"] = _strip_fallback_warning_text(tail[-1] if tail else f"pip_install_rc={cp_in.returncode}")
                return False, info

            # Verify core stack pins in a fresh subprocess AND test import
            chk_code = (
                "import json, sys, torch, transformers; "
                f"{check_import_cmd}; "
                "print(json.dumps({'torch': str(torch.__version__), 'cuda': str(getattr(torch.version, 'cuda', '') or ''), 'transformers': str(transformers.__version__)}))"
            )
            cp_chk = subprocess.run(
                [sys.executable, "-c", chk_code],
                capture_output=True,
                text=True,
                timeout=90,
                check=False,
            )
            if cp_chk.returncode != 0:
                tail = (cp_chk.stderr or cp_chk.stdout or "").strip().splitlines()
                info["note"] = _strip_fallback_warning_text(tail[-1] if tail else f"import_check_rc={cp_chk.returncode}")
                return False, info

            try:
                post_json = json.loads(cp_chk.stdout.strip().splitlines()[-1])
            except Exception as exc:
                info["note"] = _strip_fallback_warning_text(f"parse_post_stack_failed:{exc}")
                return False, info

            if (
                post_json.get("torch") != pre_stack["torch"]
                or post_json.get("cuda") != pre_stack["cuda"]
                or post_json.get("transformers") != pre_stack["transformers"]
            ):
                info["note"] = f"core_stack_drift:{post_json}"
                return False, info

            info["note"] = "installed_binary_wheel"
            return True, info

    if probe_causal_conv1d:
        ok_conv, conv_info = _download_and_install_wheel_group(
            ("causal-conv1d",),
            check_import_cmd="import causal_conv1d",
        )
        result["causal_conv1d"].update(conv_info)
        if ok_conv:
            ver, rec_sha = _dist_record_sha256("causal-conv1d")
            result["causal_conv1d"]["installed"] = True
            result["causal_conv1d"]["version"] = ver
            result["causal_conv1d"]["dist_record_sha256"] = rec_sha
        else:
            result["causal_conv1d"]["installed"] = False

    # Ensure einops exists for flash-linear-attention without touching torch/transformers
    try:
        importlib.import_module("einops")
    except Exception:
        _download_and_install_wheel_group(("einops",), check_import_cmd="import einops")

    for cand_specs in fla_candidates:
        ok_fla, fla_info = _download_and_install_wheel_group(
            cand_specs,
            check_import_cmd=(
                "import fla; import fla.ops.gated_delta_rule; "
                "import transformers.models.qwen3_5.modeling_qwen3_5 as m; "
                "assert hasattr(m, 'torch_chunk_gated_delta_rule')"
            ),
        )
        if ok_fla:
            ver, rec_sha = _dist_record_sha256("flash-linear-attention")
            core_ver, core_rec = _dist_record_sha256("fla-core")
            result["flash_linear_attention"].update(fla_info)
            result["flash_linear_attention"]["installed"] = True
            result["flash_linear_attention"]["version"] = ver
            result["flash_linear_attention"]["fla_core_version"] = core_ver
            result["flash_linear_attention"]["dist_record_sha256"] = rec_sha
            result["flash_linear_attention"]["fla_core_record_sha256"] = core_rec
            break
        result["flash_linear_attention"]["note"] = fla_info.get("note", "wheel_install_failed")
        subprocess.run(
            [sys.executable, "-m", "pip", "uninstall", "-y", "-q", "flash-linear-attention", "fla-core"],
            capture_output=True,
            text=True,
            check=False,
        )

    post_stack = _core_stack_versions()
    result["post_stack"] = post_stack
    result["core_stack_pinned"] = bool(
        post_stack["torch"] == pre_stack["torch"]
        and post_stack["cuda"] == pre_stack["cuda"]
        and post_stack["transformers"] == pre_stack["transformers"]
    )
    if not result["core_stack_pinned"]:
        result["errors"].append(f"Core stack drifted: pre={pre_stack}, post={post_stack}")
    return result


def prefetch_train_real_iq_assets(
    config_path: Path | str | None = None,
    *,
    public_cache_dir: Path | str | None = None,
    timeout_s: int = 300,
    max_retries: int = 2,
) -> dict[str, Any]:
    """Pre-fetch configured train-split real I/Q assets with generous timeout & MD5 checks."""
    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    asset_ids = list(cfg["training"]["real_iq_train_assets"])
    cdir = Path(public_cache_dir).resolve() if public_cache_dir is not None else None
    loaded: list[dict[str, Any]] = []
    warnings_out: list[str] = []

    for aid in asset_ids:
        asset = PUBLIC_RF_ASSETS[aid]
        max_b = 4_194_304 if asset.binary_format == "ci16_le" else None
        last_exc: Exception | None = None
        for attempt in range(1, max(1, int(max_retries)) + 1):
            try:
                out_p, man = fetch_public_asset(
                    aid,
                    cache_dir=cdir,
                    max_bytes=max_b,
                    timeout_s=int(timeout_s),
                )
                loaded.append(
                    {
                        "asset_id": aid,
                        "filename": out_p.name,
                        "downloaded_bytes": int(man["downloaded_bytes"]),
                        "md5": str(man["md5"]),
                        "sha256": str(man["sha256"]),
                        "md5_matched": man["md5_matched"],
                        "full_checksum_verified": bool(man["full_checksum_verified"]),
                    }
                )
                last_exc = None
                break
            except Exception as exc:
                last_exc = exc
                if attempt < max(1, int(max_retries)):
                    time.sleep(2.0)
        if last_exc is not None:
            warnings_out.append(f"{aid}: {type(last_exc).__name__}")

    return {
        "requested_count": len(asset_ids),
        "fetched_count": len(loaded),
        "assets": loaded,
        "warnings": warnings_out,
    }


def build_bridge_stream_manifest(
    *,
    config_path: Path | str | None = None,
    manifest_path: Path | str,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    use_max_tokens: bool = True,
) -> dict[str, Any]:
    """Build & persist the deterministic Arm B transfer bridge stream manifest (stage15_train.py:4454-4485)."""
    from transformers import AutoTokenizer  # lazy GPU/online import

    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    tr_cfg = cfg["training"]
    seed = int(cfg["pilot"]["seed"])
    train_seed = int(tr_cfg.get("train_seed", seed))
    anchor_seed = int(tr_cfg.get("anchor_seed", seed))
    bridge_group_tag = str(tr_cfg.get("bridge_group_tag", "m3b_bridge"))
    flatten_seed = seed + 901
    anchor_attach_seed = seed + 902

    tokenizer = AutoTokenizer.from_pretrained(
        str(cfg["model_id"]), revision=str(cfg["model_revision"]), trust_remote_code=False
    )
    tokenizer.padding_side = "left"
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0

    bridge_pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=train_seed,
        split="train",
        group_tag=bridge_group_tag,
    )
    bridge_exs = flatten_m3b_twin_pairs(bridge_pairs, shuffle_pairs=True, seed=flatten_seed)
    bridge_anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=anchor_seed,
        split="train_bridge",
        group_tag="m3b_bridge_anchor",
    )
    real_iq_pool, real_pool_audit = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )
    t_g = int(
        tr_cfg.get("max_grounded_student_tokens", 1_125_000)
        if use_max_tokens
        else tr_cfg["grounded_student_tokens"]
    )
    t_a = int(
        tr_cfg.get("max_anchor_student_tokens", 375_000)
        if use_max_tokens
        else tr_cfg["anchor_student_tokens"]
    )
    manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=bridge_exs,
        anchors=bridge_anchors,
        real_iq_pool=real_iq_pool,
        tokenizer=tokenizer,
        arm="prefix_latched",
        target_grounded_tokens=t_g,
        target_anchor_tokens=t_a,
        grad_accum_target_tokens=int(tr_cfg["grad_accum_target_tokens"]),
        max_seq_len=int(tr_cfg["max_seq_len"]),
        enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
        anchor_attach_seed=anchor_attach_seed,
        manifest_path=manifest_path,
        load_if_exists=False,
    )
    out_p = Path(manifest_path).resolve()
    return {
        "filename": out_p.name,
        "file_sha256": sha256_file(out_p),
        "manifest_sha256": manifest["manifest_sha256"],
        "accounting": manifest["accounting"],
        "num_windows": len(manifest["windows"]),
        "real_pool_audit": real_pool_audit,
        "deterministic_seeds": {
            "train_seed": train_seed,
            "bridge_group_tag": bridge_group_tag,
            "flatten_seed": flatten_seed,
            "anchor_seed": anchor_seed,
            "anchor_attach_seed": anchor_attach_seed,
        },
    }


def _restore_pristine_lora_and_frontend(
    model: torch.nn.Module,
    *,
    stage14b_checkpoint: Path | str,
    expected_s14b_sha256: str,
    shared_lora_init_path: Path | str,
    expected_seed: int,
    expected_lora_state_sha256: str | None,
    device: torch.device,
    tokenizer: Any,
    embed_dtype: torch.dtype,
    freeze_frontend_all: bool = False,
) -> tuple[ReversibleIQFrontend, dict[str, Any]]:
    fe, fe_meta = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=expected_s14b_sha256,
        device=device,
        freeze_all=freeze_frontend_all,
    )
    lora_meta = load_shared_lora_init(
        model,
        shared_lora_init_path,
        device=device,
        expected_seed=expected_seed,
        expected_state_sha256=expected_lora_state_sha256,
    )
    lora_sd_now = extract_lora_state_dict(model)
    zero_b_ok = all(
        int(torch.count_nonzero(v).item()) == 0
        for k, v in lora_sd_now.items()
        if k.endswith(".lora_B")
    )
    bypass = verify_clean_bypass_parity(
        model,
        tokenizer,
        model.get_input_embeddings(),
        device=device,
        embed_dtype=embed_dtype,
        gate_mode="prefix_latched",
        text_backbone=model.model.language_model,
    )
    iso = fe.max_isometry_error()
    passed = bool(
        zero_b_ok
        and fe_meta["sha256"].lower() == expected_s14b_sha256.lower()
        and (expected_lora_state_sha256 is None or lora_meta["lora_state_sha256"] == expected_lora_state_sha256)
        and bypass["clean_bypass_max_abs_diff"] == 0.0
        and iso["max"] < 1e-4
    )
    return fe, {
        "passed": passed,
        "frontend_sha256": fe_meta["sha256"],
        "frontend_state_sha256": compute_state_dict_sha256(fe.state_dict()),
        "lora_state_sha256": lora_meta["lora_state_sha256"],
        "lora_b_strictly_zero": zero_b_ok,
        "clean_bypass_max_abs_diff": float(bypass["clean_bypass_max_abs_diff"]),
        "isometry_max_error": float(iso["max"]),
    }


def _check_finite_grad_and_repeatable_updates(
    *,
    model: torch.nn.Module,
    tokenizer: Any,
    stream_manifest: Mapping[str, Any],
    grounded_examples_by_id: Mapping[str, Any],
    anchors_by_id: Mapping[str, Mapping[str, Any]],
    real_iq_pool: Sequence[Any],
    cfg: Mapping[str, Any],
    stage14b_checkpoint: Path | str,
    shared_lora_init_path: Path | str,
    expected_lora_state_sha256: str,
    device: torch.device,
    embed_dtype: torch.dtype,
) -> dict[str, Any]:
    """Verify finite nonzero grads, frozen in_proj_a/b + log_beta, and Run-1 vs Run-2 repeatability."""
    tr_cfg = cfg["training"]
    seed = int(cfg["pilot"]["seed"])
    exp_s14b_sha = str(cfg["stage14b_checkpoint"]["expected_sha256"])
    win = stream_manifest["windows"][0]
    win_sup = int(win["win_sup_tokens"])
    grounded_items = stream_manifest["grounded_items"]
    anchor_items = stream_manifest["anchor_items"]
    tb = model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()

    def _run_once(train_frontend: bool) -> dict[str, Any]:
        fe, _ = _restore_pristine_lora_and_frontend(
            model,
            stage14b_checkpoint=stage14b_checkpoint,
            expected_s14b_sha256=exp_s14b_sha,
            shared_lora_init_path=shared_lora_init_path,
            expected_seed=seed,
            expected_lora_state_sha256=expected_lora_state_sha256,
            device=device,
            tokenizer=tokenizer,
            embed_dtype=embed_dtype,
            freeze_frontend_all=(not train_frontend),
        )
        fe_proj_params = configure_frontend_trainability(fe, train_frontend=train_frontend)
        pre_snap = snapshot_frontend_q_and_hashes(fe)
        model.train()
        if hasattr(model, "gradient_checkpointing_enable"):
            model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
            if hasattr(model, "disable_input_require_grads"):
                model.disable_input_require_grads()

        for pname, p in model.named_parameters():
            if ("in_proj_a" in pname or "in_proj_b" in pname) and (p.requires_grad or p.grad is not None):
                raise RuntimeError(f"DeltaNet parameter {pname} must stay frozen")

        lora_params = lora_parameters(model)
        param_groups: list[dict[str, Any]] = [
            {
                "params": lora_params,
                "lr": float(tr_cfg.get("lora_lr", tr_cfg["lr"])),
                "weight_decay": float(tr_cfg["weight_decay"]),
            }
        ]
        if train_frontend:
            param_groups.append(
                {
                    "params": fe_proj_params,
                    "lr": float(tr_cfg.get("arm_b_frontend_lr", 3e-5)),
                    "weight_decay": float(tr_cfg["weight_decay"]),
                }
            )
        opt = torch.optim.AdamW(param_groups, betas=(float(tr_cfg["betas"][0]), float(tr_cfg["betas"][1])))
        torch.manual_seed(seed)
        if torch.cuda.is_available():
            torch.cuda.manual_seed_all(seed)

        opt.zero_grad(set_to_none=True)
        fe.zero_grad(set_to_none=True)
        loss_acc = 0.0
        for ref in win["items"]:
            if ref["kind"] == "grounded":
                g_meta = grounded_items[int(ref["idx"])]
                prep = prepare_stage15_grounded_tensors(
                    grounded_examples_by_id[str(g_meta["example_id"])],
                    fe,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=embed_dtype,
                    max_seq_len=int(tr_cfg["max_seq_len"]),
                    enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                    train_frontend=train_frontend,
                    pretokenized=g_meta,
                )
            else:
                a_meta = anchor_items[int(ref["idx"])]
                prep = prepare_stage15_anchor_tensors(
                    anchors_by_id[str(a_meta["anchor_id"])],
                    "prefix_latched",
                    real_iq_pool[int(ref["real_page_idx"])],
                    fe,
                    tokenizer,
                    embed_layer,
                    device=device,
                    embed_dtype=embed_dtype,
                    max_seq_len=int(tr_cfg["max_seq_len"]),
                    enable_thinking=bool(tr_cfg.get("enable_thinking", False)),
                    train_frontend=train_frontend,
                    pretokenized=a_meta,
                )
            st = compute_and_backward_stage15_example(
                model=model,
                text_backbone=tb,
                lm_head=lm_head,
                arm="prefix_latched",
                prep=prep,
                n_sup_window=win_sup,
                chunk_size=int(tr_cfg["chunk_size"]),
                do_backward=True,
            )
            loss_acc += float(st["loss_scaled"])

        in_proj_frozen_ok = all(
            (not p.requires_grad) and (p.grad is None)
            for pname, p in model.named_parameters()
            if ("in_proj_a" in pname or "in_proj_b" in pname)
        )
        log_beta_frozen_ok = all(
            (not getattr(fe, b).log_beta.requires_grad) and (getattr(fe, b).log_beta.grad is None)
            for b in ("raw_proj", "spec_proj", "meta_proj")
        )
        lora_grads: list[torch.Tensor] = []
        lora_all_finite = True
        nonzero_b_grads = 0
        for p_idx, p in enumerate(lora_params):
            if p.grad is None or not bool(torch.isfinite(p.grad).all().item()):
                lora_all_finite = False
            else:
                lora_grads.append(p.grad.detach().float().cpu().clone())
                if (p_idx % 2 == 1) and float(p.grad.abs().max().item()) > 0.0:
                    nonzero_b_grads += 1

        fe_grads: list[torch.Tensor] = []
        fe_grad_ok = True
        if train_frontend:
            for b in ("raw_proj", "spec_proj", "meta_proj"):
                rw = getattr(fe, b).raw_weight
                if rw.grad is None or not bool(torch.isfinite(rw.grad).all().item()) or float(rw.grad.abs().max().item()) <= 0.0:
                    fe_grad_ok = False
                else:
                    fe_grads.append(rw.grad.detach().float().cpu().clone())
        else:
            fe_grad_ok = all((not p.requires_grad) and (p.grad is None) for p in fe.parameters())

        clip_params = list(lora_params) + (list(fe_proj_params) if train_frontend else [])
        raw_gnorm = float(torch.nn.utils.clip_grad_norm_(clip_params, max_norm=float(tr_cfg["grad_clip_norm"])).item())
        opt.step()
        post_snap = snapshot_frontend_q_and_hashes(fe)
        iso_post = float(fe.max_isometry_error()["max"])
        q_delta = max(
            float((post_snap["q_matrices"][b] - pre_snap["q_matrices"][b]).abs().max().item())
            for b in ("raw_proj", "spec_proj", "meta_proj")
        )
        lora_after = extract_lora_state_dict(model)
        fe_sha_unchanged = post_snap["frontend_state_sha256"] == pre_snap["frontend_state_sha256"]
        log_beta_unchanged = post_snap["log_beta_hashes"] == pre_snap["log_beta_hashes"]

        opt.zero_grad(set_to_none=True)
        model.zero_grad(set_to_none=True)
        fe.zero_grad(set_to_none=True)
        del opt, fe
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

        return {
            "loss": loss_acc,
            "grad_norm": raw_gnorm,
            "in_proj_ab_frozen_ok": in_proj_frozen_ok,
            "log_beta_frozen_ok": log_beta_frozen_ok,
            "log_beta_unchanged": log_beta_unchanged,
            "lora_all_finite": lora_all_finite,
            "nonzero_lora_b_grads": nonzero_b_grads,
            "frontend_grad_ok": fe_grad_ok,
            "frontend_sha_unchanged": fe_sha_unchanged,
            "max_q_delta": q_delta,
            "post_isometry_max_error": iso_post,
            "lora_grads": lora_grads,
            "fe_grads": fe_grads,
            "lora_after": lora_after,
            "q_matrices_after": post_snap["q_matrices"],
        }

    arms_out: dict[str, Any] = {}
    all_ok = True
    for arm_key, train_fe in (("arm_a_frozen_frontend", False), ("arm_b_joint_qr", True)):
        r1 = _run_once(train_fe)
        r2 = _run_once(train_fe)

        loss_diff = abs(float(r1["loss"]) - float(r2["loss"]))
        grad_diff = max(
            [
                float((g1 - g2).abs().max().item())
                for g1, g2 in zip(r1["lora_grads"] + r1["fe_grads"], r2["lora_grads"] + r2["fe_grads"])
            ],
            default=0.0,
        )
        lora_param_diff = max(
            [float((r1["lora_after"][k] - r2["lora_after"][k]).abs().max().item()) for k in r1["lora_after"]],
            default=0.0,
        )
        q_diff = max(
            [
                float((r1["q_matrices_after"][b] - r2["q_matrices_after"][b]).abs().max().item())
                for b in ("raw_proj", "spec_proj", "meta_proj")
            ],
            default=0.0,
        )
        lora_lr_val = float(tr_cfg.get("lora_lr", tr_cfg["lr"]))
        fe_lr_val = float(tr_cfg.get("arm_b_frontend_lr", 3e-5))
        bitwise_eq = bool(loss_diff == 0.0 and grad_diff == 0.0 and lora_param_diff == 0.0 and q_diff == 0.0)
        # AdamW normalizes gradients by sqrt(v)+eps, so BF16 reduction jitter around 0.0 can yield up to 2*LR step diffs.
        repeatable_ok = bool(
            loss_diff <= 1e-3
            and grad_diff <= 1e-2
            and lora_param_diff <= max(1e-4, 2.5 * lora_lr_val)
            and q_diff <= max(1e-5, 3.0 * fe_lr_val)
        )

        arm_passed = bool(
            r1["in_proj_ab_frozen_ok"]
            and r1["log_beta_frozen_ok"]
            and r1["log_beta_unchanged"]
            and r1["lora_all_finite"]
            and r1["nonzero_lora_b_grads"] > 0
            and r1["frontend_grad_ok"]
            and ((not train_fe and r1["frontend_sha_unchanged"]) or (train_fe and r1["max_q_delta"] > 0.0))
            and r1["post_isometry_max_error"] < 1e-4
            and r2["post_isometry_max_error"] < 1e-4
            and math.isfinite(r1["loss"])
            and math.isfinite(r2["loss"])
            and repeatable_ok
        )
        if not arm_passed:
            all_ok = False
        arms_out[arm_key] = {
            "passed": arm_passed,
            "train_frontend": train_fe,
            "window_tokens": int(win["win_tokens"]),
            "run1_loss": round(float(r1["loss"]), 6),
            "run2_loss": round(float(r2["loss"]), 6),
            "loss_max_abs_diff": loss_diff,
            "grad_max_abs_diff": grad_diff,
            "lora_param_max_abs_diff": lora_param_diff,
            "frontend_q_max_abs_diff": q_diff,
            "bitwise_equal": bitwise_eq,
            "repeatable_within_tol": repeatable_ok,
            "in_proj_ab_frozen_ok": r1["in_proj_ab_frozen_ok"],
            "log_beta_frozen_ok": r1["log_beta_frozen_ok"],
            "log_beta_unchanged": r1["log_beta_unchanged"],
            "lora_all_finite": r1["lora_all_finite"],
            "nonzero_lora_b_grads": r1["nonzero_lora_b_grads"],
            "frontend_grad_ok": r1["frontend_grad_ok"],
            "frontend_sha_unchanged": r1["frontend_sha_unchanged"],
            "max_q_delta": r1["max_q_delta"],
            "post_isometry_max_error": max(r1["post_isometry_max_error"], r2["post_isometry_max_error"]),
        }

    return {"passed": all_ok, "arms": arms_out}


def run_backend_q7_suite(
    *,
    backend: str,
    gpu_tier: str,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    shared_lora_init_path: Path | str,
    stream_manifest_path: Path | str,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    wheel_info_json: Path | str | None = None,
    output_json: Path | str | None = None,
    bench_warmup: int = 10,
    bench_steps: int = 30,
    bench_seq_len: int = 2048,
) -> dict[str, Any]:
    """Execute complete same-backend Q7 qualification & workload pricing in current subprocess."""
    t_total_start = time.perf_counter()
    if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
        raise RuntimeError("Qualifying CUDA BF16 GPU is required for Q7 kernel benchmark")

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    device = torch.device("cuda")
    dtype = torch.bfloat16
    gpu_name = torch.cuda.get_device_name(0)
    vram_gb = round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2)

    wheel_info: dict[str, Any] = {}
    if wheel_info_json and Path(wheel_info_json).is_file():
        wheel_info = json.loads(Path(wheel_info_json).read_text(encoding="utf-8"))

    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration  # lazy GPU-only import
    import transformers
    import transformers.models.qwen3_5.modeling_qwen3_5 as modeling_qwen3_5

    cfg = load_stage15_config(config_path or DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH)
    model_id = str(cfg["model_id"])
    revision = str(cfg["model_revision"])
    exp_s14b_sha = str(cfg["stage14b_checkpoint"]["expected_sha256"])
    seed = int(cfg["pilot"]["seed"])
    lora_cfg = cfg["lora"]

    t_setup = time.perf_counter()
    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=revision, trust_remote_code=False)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0
    try:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=revision,
            dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    except TypeError:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=revision,
            torch_dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    model = model.to(device=device, dtype=dtype).eval()
    for p in model.parameters():
        p.requires_grad_(False)

    fe, fe_init_meta = load_stage14b_frontend_checkpoint(
        stage14b_checkpoint,
        expected_sha256=exp_s14b_sha,
        device=device,
        freeze_all=False,
    )
    setup_wall_s = round(time.perf_counter() - t_setup, 3)

    # Gate A: Native reference traces on 256 prompts BEFORE LoRA injection
    prompts = build_diverse_256_prompts()
    bsz = 16
    n_steps = 32
    batches: list[tuple[torch.Tensor, torch.Tensor]] = []
    for st in range(0, len(prompts), bsz):
        enc = tokenizer(prompts[st : st + bsz], return_tensors="pt", padding=True, truncation=True, max_length=192)
        batches.append((enc["input_ids"].to(device), enc["attention_mask"].to(device)))

    t_nat = time.perf_counter()
    native_traces: list[dict[str, Any]] = []
    for b_idx, (ids, mask) in enumerate(batches):
        native_traces.append(_run_clean_prompt_batch_trace(model, ids, mask, decode_steps=n_steps, keep_raw_logits=(b_idx == 0)))
    nat_s = round(time.perf_counter() - t_nat, 2)

    pages_4, metas_4, _ = generate_stress_suite_1000(num_pages=4, seed=14123)
    with torch.no_grad():
        sig_a = fe(pages_4[2:3], metas_4[2:3], out_dtype=dtype)
        sig_b = fe(pages_4[3:4], metas_4[3:4], out_dtype=dtype)
        p_ids = tokenizer("<|im_start|>user\nAnalyze the attached RF capture carefully:\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)
        q1_ids = tokenizer("\nQuestion 1: Describe the dominant frequency and burst timing.<|im_end|>\n<|im_start|>assistant\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)
        dist_ids = tokenizer("Acknowledged. Now consider an unrelated note about classical mechanics.<|im_end|>\n<|im_start|>user\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)
        q2_ids = tokenizer("Follow-up: What was the relative phase of the signal?<|im_end|>\n<|im_start|>assistant\n", return_tensors="pt", add_special_tokens=False)["input_ids"].to(device)

        emb_layer = model.get_input_embeddings()
        p_emb = emb_layer(p_ids)
        q1_emb = emb_layer(q1_ids)
        dist_emb = emb_layer(dist_ids)
        q2_emb = emb_layer(q2_ids)
        full_sig_emb = torch.cat([p_emb, sig_a, q1_emb, dist_emb, q2_emb], dim=1)

        native_prefix_logits = model(inputs_embeds=p_emb, use_cache=False).logits.detach().cpu()
        native_full_sig_logits = model(inputs_embeds=full_sig_emb, use_cache=False).logits.detach().cpu()

    # Gate B: Inject PrefixLatchedLoRALinear & drop visual tower
    lora_audit = inject_gated_lora_qwen35(
        model,
        rank=int(lora_cfg["rank"]),
        alpha=float(lora_cfg["alpha"]),
        dropout=float(lora_cfg["dropout"]),
        freeze_base=True,
    )
    if hasattr(model, "model") and hasattr(model.model, "visual"):
        model.model.visual = None
    if hasattr(model, "visual"):
        model.visual = None
    gc.collect()
    torch.cuda.empty_cache()

    # Load shared init first to capture its canonical lora_state_sha256, then populate non-zero B for Gate C/D/Q1
    shared_init_meta = load_shared_lora_init(
        model,
        shared_lora_init_path,
        device=device,
        expected_seed=seed,
    )
    shared_lora_state_sha = str(shared_init_meta["lora_state_sha256"])

    gen_b = torch.Generator(device="cpu").manual_seed(14999)
    with torch.no_grad():
        for mod in model.modules():
            if isinstance(mod, PrefixLatchedLoRALinear):
                mod.lora_B.copy_(torch.randn(mod.lora_B.shape, generator=gen_b, dtype=torch.float32).to(device) * 0.02)

    with torch.inference_mode():
        st_ungated, _ = build_causal_gate_mask("ungated", batch_size=1, seq_len=p_ids.shape[1], device=device)
        with modality_gate_context(st_ungated):
            ungated_p_logits = model(inputs_embeds=p_emb, use_cache=False).logits.detach().cpu()
        nonzero_lora_sanity_delta = float((ungated_p_logits.float() - native_prefix_logits.float()).abs().max().item())

    # Gate C: 256 clean-text prompts (528 full-logit SHA-256 checks) on SAME backend
    t_byp = time.perf_counter()
    total_step_checks = 0
    matched_step_hashes = 0
    matched_token_batches = 0
    batch0_max_abs_diff = 0.0
    batch0_max_kl = 0.0
    for b_idx, (ids, mask) in enumerate(batches):
        st_clean, _ = build_causal_gate_mask("prefix_latched", batch_size=ids.shape[0], seq_len=ids.shape[1], device=device)
        with modality_gate_context(st_clean):
            tr = _run_clean_prompt_batch_trace(model, ids, mask, decode_steps=n_steps, keep_raw_logits=(b_idx == 0))
        ref_tr = native_traces[b_idx]
        for h_ref, h_ada in zip(ref_tr["step_hashes"], tr["step_hashes"]):
            total_step_checks += 1
            if h_ref == h_ada:
                matched_step_hashes += 1
        if torch.equal(ref_tr["gen_tokens"], tr["gen_tokens"]):
            matched_token_batches += 1
        if b_idx == 0:
            for l_ref, l_ada in zip(ref_tr["raw_last_logits"], tr["raw_last_logits"]):
                diff = float((l_ref - l_ada).abs().max().item())
                batch0_max_abs_diff = max(batch0_max_abs_diff, diff)
                p_ref = torch.softmax(l_ref, dim=-1).clamp(min=1e-12)
                log_p_ref = torch.log_softmax(l_ref, dim=-1)
                log_p_ada = torch.log_softmax(l_ada, dim=-1)
                kl = float((p_ref * (log_p_ref - log_p_ada)).sum(dim=-1).max().item())
                batch0_max_kl = max(batch0_max_kl, kl)

    gate_c = {
        "num_prompts": len(prompts),
        "decode_steps": n_steps,
        "batch_size": bsz,
        "total_full_logit_tensor_checks": total_step_checks,
        "bitwise_exact_matches": matched_step_hashes,
        "token_sequence_batch_matches": matched_token_batches,
        "total_batches": len(batches),
        "batch0_max_abs_diff": batch0_max_abs_diff,
        "batch0_max_kl": batch0_max_kl,
        "nonzero_lora_active_sanity_delta": nonzero_lora_sanity_delta,
        "native_capture_wall_s": nat_s,
        "elapsed_s": round(time.perf_counter() - t_byp, 2),
        "passed": bool(
            matched_step_hashes == total_step_checks
            and matched_token_batches == len(batches)
            and batch0_max_abs_diff == 0.0
            and batch0_max_kl == 0.0
            and nonzero_lora_sanity_delta > 0.5
        ),
    }

    print(
        f"[Q7-{gpu_tier}-{backend}] GateC passed={gate_c['passed']} "
        f"({gate_c['bitwise_exact_matches']}/{gate_c['total_full_logit_tensor_checks']}, "
        f"max_abs={gate_c['batch0_max_abs_diff']}, max_kl={gate_c['batch0_max_kl']})",
        flush=True,
    )

    # Gate D: Real cache isolation & multi-turn parity
    with torch.inference_mode():
        p_len = p_emb.shape[1]
        sig_len = TOTAL_PAGE_TOKENS
        full_len = full_sig_emb.shape[1]
        sig_mask_full = torch.zeros((1, full_len), dtype=torch.bool, device=device)
        sig_mask_full[:, p_len : p_len + sig_len] = True
        st_full, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=full_len, signal_token_mask=sig_mask_full, device=device)
        with modality_gate_context(st_full):
            ada_full_logits = model(inputs_embeds=full_sig_emb, use_cache=False).logits.detach().cpu()

        pre_sig_max_diff = float((ada_full_logits[:, :p_len, :].float() - native_full_sig_logits[:, :p_len, :].float()).abs().max().item())
        pre_sig_bitwise_equal = bool(torch.equal(ada_full_logits[:, :p_len, :], native_full_sig_logits[:, :p_len, :]))
        post_sig_active_delta = float((ada_full_logits[:, p_len:, :].float() - native_full_sig_logits[:, p_len:, :].float()).abs().max().item())

        def _run_chunked_followup(mode_name: str, use_native_frozen: bool) -> torch.Tensor:
            pkv = None
            lat = torch.zeros((1,), dtype=torch.bool, device=device)
            chunks = [(p_emb, False), (sig_a, True), (q1_emb, False), (dist_emb, False)]
            out_chunks: list[torch.Tensor] = []
            for ch, is_sig in chunks:
                cm = torch.ones((1, ch.shape[1]), dtype=torch.bool, device=device) if is_sig else torch.zeros((1, ch.shape[1]), dtype=torch.bool, device=device)
                st_c, lat = build_causal_gate_mask(
                    "frozen" if use_native_frozen else mode_name,
                    batch_size=1,
                    seq_len=ch.shape[1],
                    signal_token_mask=cm,
                    prev_latched=lat,
                    device=device,
                )
                with modality_gate_context(st_c):
                    res = model(inputs_embeds=ch, past_key_values=pkv, use_cache=True)
                out_chunks.append(res.logits.detach().cpu())
                pkv = res.past_key_values
            for t_i in range(q2_emb.shape[1]):
                st_t, lat = build_causal_gate_mask(
                    "frozen" if use_native_frozen else mode_name,
                    batch_size=1,
                    seq_len=1,
                    prev_latched=lat,
                    device=device,
                )
                with modality_gate_context(st_t):
                    res = model(inputs_embeds=q2_emb[:, t_i : t_i + 1, :], past_key_values=pkv, use_cache=True)
                out_chunks.append(res.logits.detach().cpu())
                pkv = res.past_key_values
            return torch.cat(out_chunks, dim=1)

        nat_inc_logits = _run_chunked_followup("frozen", use_native_frozen=True)
        ada_inc_logits = _run_chunked_followup("prefix_latched", use_native_frozen=False)
        ada_inc_top1_match = float(
            (ada_full_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1) == ada_inc_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1)).float().mean().item()
        )
        nat_inc_top1_match = float(
            (native_full_sig_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1) == nat_inc_logits[:, -q2_emb.shape[1] :, :].argmax(dim=-1)).float().mean().item()
        )

        two_emb = torch.cat([p_emb, sig_a, q1_emb, sig_b, q2_emb], dim=1)
        two_mask = torch.zeros((1, two_emb.shape[1]), dtype=torch.bool, device=device)
        two_mask[:, p_len : p_len + sig_len] = True
        s2_start = p_len + sig_len + q1_emb.shape[1]
        two_mask[:, s2_start : s2_start + sig_len] = True
        st_two, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=two_emb.shape[1], signal_token_mask=two_mask, device=device)
        with modality_gate_context(st_two):
            two_full = model(inputs_embeds=two_emb, use_cache=False).logits.detach().cpu()

        pkv2 = None
        lat2 = torch.zeros((1,), dtype=torch.bool, device=device)
        two_parts: list[torch.Tensor] = []
        for ch, is_sig in [(p_emb, False), (sig_a, True), (q1_emb, False), (sig_b, True), (q2_emb, False)]:
            cm = torch.ones((1, ch.shape[1]), dtype=torch.bool, device=device) if is_sig else torch.zeros((1, ch.shape[1]), dtype=torch.bool, device=device)
            st_c, lat2 = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=ch.shape[1], signal_token_mask=cm, prev_latched=lat2, device=device)
            with modality_gate_context(st_c):
                res = model(inputs_embeds=ch, past_key_values=pkv2, use_cache=True)
            two_parts.append(res.logits.detach().cpu())
            pkv2 = res.past_key_values
        two_inc = torch.cat(two_parts, dim=1)
        two_attach_top1_match = float((two_full[:, -q2_emb.shape[1] :, :].argmax(dim=-1) == two_inc[:, -q2_emb.shape[1] :, :].argmax(dim=-1)).float().mean().item())

        session = ConversationSignalSession(model_revision=revision[:10], adapter_revision="lora_r32", gate_mode="prefix_latched")
        h_a = CacheIdentityKey.hash_attachment_tensor(sig_a)
        h_b = CacheIdentityKey.hash_attachment_tensor(sig_b)
        session.append_attachment(h_a)
        k_before = session.cache_key
        k_after = session.replace_attachment(0, h_b)
        rep_emb = torch.cat([p_emb, sig_b, q1_emb], dim=1)
        orig_short_emb = torch.cat([p_emb, sig_a, q1_emb], dim=1)
        sm_short = torch.zeros((1, rep_emb.shape[1]), dtype=torch.bool, device=device)
        sm_short[:, p_len : p_len + sig_len] = True
        st_sh, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=rep_emb.shape[1], signal_token_mask=sm_short, device=device)
        with modality_gate_context(st_sh):
            lg_orig_a = model(inputs_embeds=orig_short_emb, use_cache=False).logits.detach().cpu()
            lg_rep_b = model(inputs_embeds=rep_emb, use_cache=False).logits.detach().cpu()
        replacement_delta = float((lg_rep_b[:, -q1_emb.shape[1] :, :].float() - lg_orig_a[:, -q1_emb.shape[1] :, :].float()).abs().max().item())

        seq_m = orig_short_emb.shape[1]
        clean_row_ids = torch.randint(100, 10000, (1, seq_m), device=device)
        clean_row_emb = emb_layer(clean_row_ids)
        mixed_emb = torch.cat([clean_row_emb, orig_short_emb], dim=0)
        mixed_mask = torch.zeros((2, seq_m), dtype=torch.bool, device=device)
        mixed_mask[1, p_len : p_len + sig_len] = True
        st_frz, _ = build_causal_gate_mask("frozen", batch_size=2, seq_len=seq_m, device=device)
        with modality_gate_context(st_frz):
            mixed_ref_frozen = model(inputs_embeds=mixed_emb, use_cache=False).logits.detach().cpu()
        st_mix, lat_mix = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=seq_m, signal_token_mask=mixed_mask, device=device)
        with modality_gate_context(st_mix):
            mixed_ada = model(inputs_embeds=mixed_emb, use_cache=False).logits.detach().cpu()
        mixed_row0_bitwise_equal = bool(torch.equal(mixed_ada[0], mixed_ref_frozen[0]))
        mixed_row0_max_diff = float((mixed_ada[0].float() - mixed_ref_frozen[0].float()).abs().max().item())
        mixed_row1_post_delta = float((mixed_ada[1, p_len:].float() - mixed_ref_frozen[1, p_len:].float()).abs().max().item())

    gate_d = {
        "pre_signal_prefix_bitwise_equal": pre_sig_bitwise_equal,
        "pre_signal_prefix_max_diff": pre_sig_max_diff,
        "post_signal_active_delta": post_sig_active_delta,
        "native_followup_top1_match": nat_inc_top1_match,
        "adapted_followup_top1_match": ada_inc_top1_match,
        "two_sequential_attachments_top1_match": two_attach_top1_match,
        "replacement_cache_key_changed": (k_before != k_after) and (session.cache_invalidations >= 1),
        "replacement_output_delta": replacement_delta,
        "mixed_batch_clean_row_bitwise_equal": mixed_row0_bitwise_equal,
        "mixed_batch_clean_row_max_diff": mixed_row0_max_diff,
        "mixed_batch_signal_row_delta": mixed_row1_post_delta,
        "mixed_batch_latched_flags": [bool(x) for x in lat_mix.tolist()],
        "passed": bool(
            pre_sig_bitwise_equal
            and post_sig_active_delta > 0.5
            and mixed_row0_bitwise_equal
            and mixed_row1_post_delta > 0.5
            and (k_before != k_after)
            and replacement_delta > 0.05
            and ada_inc_top1_match >= 0.85
            and two_attach_top1_match >= 0.85
        ),
    }

    print(
        f"[Q7-{gpu_tier}-{backend}] GateD passed={gate_d['passed']} "
        f"(inc_top1={gate_d['adapted_followup_top1_match']:.3f}, two_att={gate_d['two_sequential_attachments_top1_match']:.3f})",
        flush=True,
    )

    # Gate Q1: Hybrid cache fork test (192 pointers, A->B & B->A)
    root_ebq_emb = torch.cat([p_emb, sig_a], dim=1)
    root_ebq_mask = torch.zeros((1, root_ebq_emb.shape[1]), dtype=torch.bool, device=device)
    root_ebq_mask[:, p_len : p_len + sig_len] = True
    step_a_list = [q1_emb[:, 0:1, :], q1_emb[:, 1:2, :]]
    step_b_list = [q2_emb[:, 0:1, :], q2_emb[:, 1:2, :]]
    gate_q1 = verify_ebq_hybrid_cache_fork(
        model.model.language_model,
        model.lm_head,
        root_embeds=root_ebq_emb,
        root_signal_mask=root_ebq_mask,
        cont_a_embeds=q1_emb[:, 2:, :],
        step_a_embeds=step_a_list,
        cont_b_embeds=q2_emb[:, 2:, :],
        step_b_embeds=step_b_list,
        text_config=model.config.text_config,
        gate_mode="prefix_latched",
        full_attn_layers=QWEN35_FULL_ATTN_LAYER_INDICES,
        expected_num_layers=QWEN35_NUM_TEXT_LAYERS,
    )

    # Restore pristine shared LoRA init + Stage 14B frontend BEFORE dispatch trace & determinism checks
    fe, pristine_reload_1 = _restore_pristine_lora_and_frontend(
        model,
        stage14b_checkpoint=stage14b_checkpoint,
        expected_s14b_sha256=exp_s14b_sha,
        shared_lora_init_path=shared_lora_init_path,
        expected_seed=seed,
        expected_lora_state_sha256=shared_lora_state_sha,
        device=device,
        tokenizer=tokenizer,
        embed_dtype=dtype,
        freeze_frontend_all=False,
    )

    # Runtime Dispatch Tracer across prefill, decode_1tok, and train_fwd_bwd
    recorder = DispatchTraceRecorder(model, modeling_module=modeling_qwen3_5)
    model.eval()
    with torch.inference_mode():
        ebq_sess = ConversationSignalSession(
            model_revision=revision[:10],
            adapter_revision="shared_init",
            gate_mode="prefix_latched",
            text_config=model.config.text_config,
        )
        with recorder.phase("prefill"):
            _ = ebq_sess.prefill_root(
                model.model.language_model,
                root_ebq_emb,
                signal_token_mask=root_ebq_mask,
                text_config=model.config.text_config,
            )
        with recorder.phase("decode_1tok"):
            _ = ebq_sess.advance_continuation(model.model.language_model, q1_emb[:, 0:1, :])
            _ = ebq_sess.advance_continuation(model.model.language_model, q1_emb[:, 1:2, :])

    # train_fwd_bwd phase (S > 1, use_cache=False, gradient checkpointing use_reentrant=False, backward)
    model.train()
    if hasattr(model, "gradient_checkpointing_enable"):
        model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
        if hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
    tr_seq = 160
    tr_ids = torch.randint(100, 10000, (1, tr_seq - TOTAL_PAGE_TOKENS), device=device)
    tr_lbl = torch.full((1, tr_seq), -100, dtype=torch.long, device=device)
    tr_lbl[:, -16:] = torch.randint(100, 10000, (1, 16), device=device)
    tr_smask = torch.zeros((1, tr_seq), dtype=torch.bool, device=device)
    tr_smask[:, 16 : 16 + TOTAL_PAGE_TOKENS] = True
    st_tr_trace, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=tr_seq, signal_token_mask=tr_smask, device=device)
    model.zero_grad(set_to_none=True)
    with torch.no_grad():
        tr_txt_e = emb_layer(tr_ids).to(dtype=dtype)
    tr_inp_e = torch.cat([tr_txt_e[:, :16, :], sig_a, tr_txt_e[:, 16:, :]], dim=1)
    with recorder.phase("train_fwd_bwd"):
        with modality_gate_context(st_tr_trace):
            h_tr = model.model.language_model(inputs_embeds=tr_inp_e, use_cache=False).last_hidden_state
            l_tr = _chunked_vocab_ce_loss(h_tr, model.lm_head, tr_lbl, chunk_size=64)
            l_tr.backward()
    model.zero_grad(set_to_none=True)
    del ebq_sess

    dispatch_summary = recorder.summary()
    dispatch_eval = evaluate_dispatch_trace(
        dispatch_summary,
        expected_backend=backend,
        expected_num_linear_attn=24,
        installed_packages=wheel_info,
    )
    print(
        f"[Q7-{gpu_tier}-{backend}] GateQ1 passed={gate_q1['passed']} (ptrs={gate_q1['total_distinct_pointers']}); "
        f"Dispatch passed={dispatch_eval['passed']} status={dispatch_eval['fast_stack_status']} "
        f"failures={dispatch_eval['failures']}",
        flush=True,
    )

    # Load stream manifest + train examples + real pool for determinism & workload pricing
    tr_cfg = cfg["training"]
    pairs = generate_m3b_train_twins(
        num_pairs=int(tr_cfg.get("train_twin_pairs", 4500)),
        family_weights=tr_cfg.get("family_mix", M3B_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg.get("train_seed", seed)),
        split="train",
        group_tag=str(tr_cfg.get("train_group_tag", "m3b_pilot")),
    )
    grounded_exs = flatten_m3b_twin_pairs(pairs, shuffle_pairs=True, seed=seed)
    anchors = generate_m3b_anchor_candidates(
        num_candidates=int(tr_cfg.get("anchor_candidates_num", 4500)),
        seed=int(tr_cfg.get("anchor_seed", seed)),
        split="train",
        group_tag="m3b_anchor",
    )
    real_pool, real_pool_audit = build_train_real_iq_pool(
        tr_cfg["real_iq_train_assets"],
        local_real_dir=real_iq_dir,
        cache_dir=public_cache_dir,
        max_pages_per_asset=int(tr_cfg.get("max_real_pages_per_asset", 128)),
        min_pages=128,
        allow_remote_fetch=True,
    )
    stream_manifest = build_or_load_m3b_pretokenized_stream(
        grounded_examples=grounded_exs,
        anchors=anchors,
        real_iq_pool=real_pool,
        tokenizer=tokenizer,
        arm="prefix_latched",
        manifest_path=stream_manifest_path,
        load_if_exists=True,
    )
    grounded_by_id = {ex.example_id: ex for ex in grounded_exs}
    anchors_by_id = {str(a["anchor_id"]): a for a in anchors}

    # Finite gradient determinism & repeatable optimizer updates
    grad_determinism = _check_finite_grad_and_repeatable_updates(
        model=model,
        tokenizer=tokenizer,
        stream_manifest=stream_manifest,
        grounded_examples_by_id=grounded_by_id,
        anchors_by_id=anchors_by_id,
        real_iq_pool=real_pool,
        cfg=cfg,
        stage14b_checkpoint=stage14b_checkpoint,
        shared_lora_init_path=shared_lora_init_path,
        expected_lora_state_sha256=shared_lora_state_sha,
        device=device,
        embed_dtype=dtype,
    )
    print(f"[Q7-{gpu_tier}-{backend}] GradDet passed={grad_determinism['passed']} arms={ {k: {kk: vv for kk, vv in v.items() if kk != 'passed'} for k, v in grad_determinism['arms'].items()} }", flush=True)

    # Pristine reload before Step 5 microbench
    fe, pristine_reload_2 = _restore_pristine_lora_and_frontend(
        model,
        stage14b_checkpoint=stage14b_checkpoint,
        expected_s14b_sha256=exp_s14b_sha,
        shared_lora_init_path=shared_lora_init_path,
        expected_seed=seed,
        expected_lora_state_sha256=shared_lora_state_sha,
        device=device,
        tokenizer=tokenizer,
        embed_dtype=dtype,
        freeze_frontend_all=False,
    )

    # Step 5 microbenchmark: 10 warmup + 30 synchronized timed steps (seq_len=2048)
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(device)
    model.train()
    if hasattr(model, "gradient_checkpointing_enable"):
        model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
        if hasattr(model, "disable_input_require_grads"):
            model.disable_input_require_grads()
    fe.train()
    opt_s5 = torch.optim.AdamW(list(fe.parameters()) + lora_parameters(model), lr=1e-4)
    txt_len_s5 = int(bench_seq_len) - TOTAL_PAGE_TOKENS
    ids_s5 = torch.randint(100, 10000, (1, txt_len_s5), device=device)
    lbl_s5 = torch.full((1, int(bench_seq_len)), -100, dtype=torch.long, device=device)
    lbl_s5[:, -128:] = torch.randint(100, 10000, (1, 128), device=device)
    sm_s5 = torch.zeros((1, int(bench_seq_len)), dtype=torch.bool, device=device)
    sm_s5[:, 32 : 32 + TOTAL_PAGE_TOKENS] = True
    st_s5, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=int(bench_seq_len), signal_token_mask=sm_s5, device=device)

    total_s5 = int(bench_warmup) + int(bench_steps)
    t_s5_start = 0.0
    loss_s5_val = 0.0
    for step_i in range(total_s5):
        if step_i == int(bench_warmup):
            torch.cuda.synchronize()
            t_s5_start = time.perf_counter()
        opt_s5.zero_grad(set_to_none=True)
        with torch.no_grad():
            txt_e_s5 = emb_layer(ids_s5)
        sig_e_s5 = fe(pages_4[2:3], metas_4[2:3], out_dtype=dtype)
        inp_e_s5 = torch.cat([txt_e_s5[:, :32, :], sig_e_s5, txt_e_s5[:, 32:, :]], dim=1)
        with modality_gate_context(st_s5):
            h_s5 = model.model.language_model(inputs_embeds=inp_e_s5, use_cache=False).last_hidden_state
            loss_s5 = _chunked_vocab_ce_loss(h_s5, model.lm_head, lbl_s5, chunk_size=64)
            loss_s5.backward()
        opt_s5.step()
        loss_s5_val = float(loss_s5.detach().item())
    torch.cuda.synchronize()
    s5_wall = max(time.perf_counter() - t_s5_start, 1e-6)
    s5_peak_vram = round(torch.cuda.max_memory_allocated(device) / (1024**3), 2)
    s5_tok_s = round((int(bench_steps) * int(bench_seq_len)) / s5_wall, 1)
    s5_iso = float(fe.max_isometry_error()["max"])
    step5_report = {
        "seq_len": int(bench_seq_len),
        "supervised_answer_tokens": 128,
        "warmup_steps": int(bench_warmup),
        "timed_steps": int(bench_steps),
        "timed_wall_s": round(s5_wall, 2),
        "tokens_per_sec": s5_tok_s,
        "peak_vram_gb": s5_peak_vram,
        "vram_headroom_gb": round(vram_gb - s5_peak_vram, 2),
        "post_30step_isometry_err": s5_iso,
        "final_loss": round(loss_s5_val, 5),
        "passed": bool((s5_peak_vram < vram_gb) and (s5_iso < 1e-4) and math.isfinite(loss_s5_val)),
    }
    del opt_s5
    print(
        f"[Q7-{gpu_tier}-{backend}] Step5 passed={step5_report['passed']} "
        f"tok/s={step5_report['tokens_per_sec']} vram={step5_report['peak_vram_gb']}/{vram_gb}GB",
        flush=True,
    )

    # Reload pristine weights AGAIN before workload pricing
    fe, pristine_reload_3 = _restore_pristine_lora_and_frontend(
        model,
        stage14b_checkpoint=stage14b_checkpoint,
        expected_s14b_sha256=exp_s14b_sha,
        shared_lora_init_path=shared_lora_init_path,
        expected_seed=seed,
        expected_lora_state_sha256=shared_lora_state_sha,
        device=device,
        tokenizer=tokenizer,
        embed_dtype=dtype,
        freeze_frontend_all=False,
    )

    ev_cfg = cfg.get("eval", {})
    curve_suites = generate_m3b_curve_panels(pairs_per_family=20, seed=int(ev_cfg.get("curve_seed", 152100)))
    wl_arm_a = benchmark_q7_workloads(
        model=model,
        frontend=fe,
        tokenizer=tokenizer,
        stream_manifest=stream_manifest,
        grounded_examples_by_id=grounded_by_id,
        anchors_by_id=anchors_by_id,
        real_iq_pool=real_pool,
        cfg=cfg,
        device=device,
        embed_dtype=dtype,
        num_train_windows=3,
        train_frontend=False,
        primary_suites=curve_suites,
        num_primary_gen_pairs=2,
        num_ebq_pairs_per_family=1,
        ebq_gap_tokens=tuple(ev_cfg.get("ebq_gap_tokens", [0, 32, 96])),
        num_retention_examples=4,
        include_eval_workloads=True,
    )
    fe, _ = _restore_pristine_lora_and_frontend(
        model,
        stage14b_checkpoint=stage14b_checkpoint,
        expected_s14b_sha256=exp_s14b_sha,
        shared_lora_init_path=shared_lora_init_path,
        expected_seed=seed,
        expected_lora_state_sha256=shared_lora_state_sha,
        device=device,
        tokenizer=tokenizer,
        embed_dtype=dtype,
        freeze_frontend_all=False,
    )
    wl_arm_b = benchmark_q7_workloads(
        model=model,
        frontend=fe,
        tokenizer=tokenizer,
        stream_manifest=stream_manifest,
        grounded_examples_by_id=grounded_by_id,
        anchors_by_id=anchors_by_id,
        real_iq_pool=real_pool,
        cfg=cfg,
        device=device,
        embed_dtype=dtype,
        num_train_windows=3,
        train_frontend=True,
        primary_suites=curve_suites,
        include_eval_workloads=False,
    )

    composite_wall = (
        float(wl_arm_a["train_wall_s"])
        + float(wl_arm_b["train_wall_s"])
        + float(wl_arm_a["primary_gen_wall_s"])
        + float(wl_arm_a["ebq_b1_wall_s"])
        + float(wl_arm_a["retention_clean_wall_s"])
        + float(wl_arm_a["retention_attached_wall_s"])
    )
    # Approximate projection for planning: 2 arms x 750k tokens + curve evals
    proj_m3b_750k_s = (
        750_000.0 / max(1.0, float(wl_arm_a["train_tokens_per_sec"]))
        + 750_000.0 / max(1.0, float(wl_arm_b["train_tokens_per_sec"]))
        + (float(wl_arm_a["primary_gen_wall_s"]) / max(1, int(wl_arm_a["primary_gen_examples"]))) * (6 * 1200)
        + (float(wl_arm_a["ebq_b1_wall_s"]) / max(1, int(wl_arm_a["ebq_b1_num_pairs"]))) * (6 * 120)
    )

    e2e_summary = {
        "setup_wall_s": setup_wall_s,
        "train_arm_a_tok_per_s": float(wl_arm_a["train_tokens_per_sec"]),
        "train_arm_b_tok_per_s": float(wl_arm_b["train_tokens_per_sec"]),
        "primary_gen_examples_per_sec": float(wl_arm_a["primary_gen_examples_per_sec"]),
        "ebq_b1_wall_s": float(wl_arm_a["ebq_b1_wall_s"]),
        "retention_clean_wall_s": float(wl_arm_a["retention_clean_wall_s"]),
        "retention_attached_wall_s": float(wl_arm_a["retention_attached_wall_s"]),
        "composite_measured_wall_s": round(composite_wall, 4),
        "projected_m3b_750k_hours": round(proj_m3b_750k_s / 3600.0, 2),
    }

    pristine_reload_all = {
        "passed": bool(pristine_reload_1["passed"] and pristine_reload_2["passed"] and pristine_reload_3["passed"]),
        "after_gate_c_d_q1": pristine_reload_1,
        "after_grad_determinism": pristine_reload_2,
        "after_step5_microbench": pristine_reload_3,
    }
    stack_now = _core_stack_versions()
    core_pinned = bool(wheel_info.get("core_stack_pinned", True))
    if wheel_info.get("pre_stack"):
        pre_s = wheel_info["pre_stack"]
        core_pinned = core_pinned and (
            stack_now["torch"] == pre_s["torch"]
            and stack_now["cuda"] == pre_s["cuda"]
            and stack_now["transformers"] == pre_s["transformers"]
        )

    all_gates_passed = bool(
        core_pinned
        and lora_audit["audit_passed"]
        and gate_c["passed"]
        and gate_d["passed"]
        and gate_q1["passed"]
        and dispatch_eval["passed"]
        and grad_determinism["passed"]
        and pristine_reload_all["passed"]
        and step5_report["passed"]
    )
    print(
        f"[Q7-{gpu_tier}-{backend}] SUMMARY all_gates_passed={all_gates_passed} "
        f"step5={step5_report['tokens_per_sec']}tok/s e2e={e2e_summary['composite_measured_wall_s']}s "
        f"reload={pristine_reload_all['passed']} step5_ok={step5_report['passed']}",
        flush=True,
    )

    report: dict[str, Any] = {
        "schema": "q7_backend_benchmark_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "backend": backend,
        "gpu_tier": gpu_tier,
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "stack_versions": stack_now,
        "core_stack_pinned": core_pinned,
        "wheel_info": wheel_info,
        "model_id": model_id,
        "model_revision": revision,
        "stage14b_frontend_sha256": fe_init_meta["sha256"],
        "shared_lora_init_sha256": shared_init_meta["file_sha256"],
        "shared_lora_state_sha256": shared_lora_state_sha,
        "real_pool_audit": real_pool_audit,
        "lora_module_audit": lora_audit,
        "gate_c": gate_c,
        "gate_d": gate_d,
        "gate_q1": gate_q1,
        "dispatch_trace": dispatch_summary,
        "dispatch_eval": dispatch_eval,
        "grad_determinism": grad_determinism,
        "pristine_reload": pristine_reload_all,
        "step5": step5_report,
        "workloads": {
            "arm_a_frozen_frontend": wl_arm_a,
            "arm_b_joint_qr": wl_arm_b,
        },
        "e2e_summary": e2e_summary,
        "total_elapsed_s": round(time.perf_counter() - t_total_start, 2),
        "all_gates_passed": all_gates_passed,
    }
    if output_json is not None:
        write_sanitized_json(output_json, report)
    return report


def evaluate_q7_admission(
    ref_report: Mapping[str, Any],
    fast_report: Mapping[str, Any] | None,
    *,
    wheel_info: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate Q7 admission rule: admit fast_stack iff ALL gates pass AND strictly faster e2e."""
    gpu_tier = str(ref_report.get("gpu_tier", ""))
    gpu_name = str(ref_report.get("gpu_name", ""))
    reasons: list[str] = []

    if not bool(ref_report.get("all_gates_passed", False)):
        reasons.append("pytorch_ref failed one or more baseline gates")

    if fast_report is None:
        reasons.append("fast_stack trial not executed (no compatible binary fast-kernel wheels installed)")
        return {
            "schema": "q7_gpu_admission_v1",
            "gpu_tier": gpu_tier,
            "gpu_name": gpu_name,
            "selected_backend": "pytorch_ref",
            "fast_stack_admitted": False,
            "fast_stack_status": "not_installed",
            "admission_reasons": reasons,
            "speedup_metrics": {},
            "pytorch_ref": ref_report,
            "fast_stack": None,
            "wheel_info": dict(wheel_info or {}),
        }

    fast_status = str(fast_report.get("dispatch_trace", {}).get("fast_stack_status", "none"))
    if fast_report.get("error"):
        reasons.append(f"fast_stack crashed: {fast_report['error']}")
    if not bool(fast_report.get("core_stack_pinned", False)):
        reasons.append("core_stack_pinned=False (torch/cuda/transformers version drift)")
    if not bool(fast_report.get("dispatch_eval", {}).get("passed", False)):
        reasons.append(f"dispatch_eval failed: {fast_report.get('dispatch_eval', {}).get('failures', [])}")
    if fast_status not in {"full", "partial_fla_only", "partial_conv_only"}:
        reasons.append(f"no active fast kernels in dispatch_trace (fast_stack_status={fast_status!r})")
    if not bool(fast_report.get("gate_c", {}).get("passed", False)):
        reasons.append("gate_c failed (requires 528/528 bitwise equality, max_abs_diff==0.0)")
    if not bool(fast_report.get("gate_d", {}).get("passed", False)):
        reasons.append("gate_d failed")
    if not bool(fast_report.get("gate_q1", {}).get("passed", False)):
        reasons.append("gate_q1 hybrid cache fork failed")
    if not bool(fast_report.get("grad_determinism", {}).get("passed", False)):
        reasons.append("grad_determinism / repeatable optimizer updates failed")
    if not bool(fast_report.get("pristine_reload", {}).get("passed", False)):
        reasons.append("pristine_reload failed")
    if not bool(fast_report.get("step5", {}).get("passed", False)):
        reasons.append("step5 microbenchmark failed")

    ref_e2e = ref_report.get("e2e_summary", {})
    fast_e2e = fast_report.get("e2e_summary", {})
    ref_wall = float(ref_e2e.get("composite_measured_wall_s", 0.0) or 0.0)
    fast_wall = float(fast_e2e.get("composite_measured_wall_s", 0.0) or 0.0)
    e2e_speedup = (ref_wall / fast_wall) if (ref_wall > 0.0 and fast_wall > 0.0) else 0.0

    ref_s5 = float(ref_report.get("step5", {}).get("tokens_per_sec", 0.0) or 0.0)
    fast_s5 = float(fast_report.get("step5", {}).get("tokens_per_sec", 0.0) or 0.0)
    ref_arm_a = float(ref_e2e.get("train_arm_a_tok_per_s", 0.0) or 0.0)
    fast_arm_a = float(fast_e2e.get("train_arm_a_tok_per_s", 0.0) or 0.0)
    ref_arm_b = float(ref_e2e.get("train_arm_b_tok_per_s", 0.0) or 0.0)
    fast_arm_b = float(fast_e2e.get("train_arm_b_tok_per_s", 0.0) or 0.0)
    ref_pg = float(ref_e2e.get("primary_gen_examples_per_sec", 0.0) or 0.0)
    fast_pg = float(fast_e2e.get("primary_gen_examples_per_sec", 0.0) or 0.0)
    ref_ebq = float(ref_e2e.get("ebq_b1_wall_s", 0.0) or 0.0)
    fast_ebq = float(fast_e2e.get("ebq_b1_wall_s", 0.0) or 0.0)

    speedup_metrics = {
        "step5_speedup": round((fast_s5 / ref_s5) if ref_s5 > 0 else 0.0, 4),
        "arm_a_train_speedup": round((fast_arm_a / ref_arm_a) if ref_arm_a > 0 else 0.0, 4),
        "arm_b_train_speedup": round((fast_arm_b / ref_arm_b) if ref_arm_b > 0 else 0.0, 4),
        "primary_gen_speedup": round((fast_pg / ref_pg) if ref_pg > 0 else 0.0, 4),
        "ebq_b1_speedup": round((ref_ebq / fast_ebq) if fast_ebq > 0 else 0.0, 4),
        "e2e_workload_speedup": round(e2e_speedup, 4),
    }

    if e2e_speedup <= 1.0:
        reasons.append(
            f"fast_stack is not faster end-to-end (e2e_workload_speedup={e2e_speedup:.4f} <= 1.0, ref={ref_wall:.2f}s vs fast={fast_wall:.2f}s)"
        )

    admitted = len(reasons) == 0
    if admitted:
        reasons.append(
            f"Admitted fast_stack ({fast_status}): all gates passed and e2e_workload_speedup={e2e_speedup:.4f}x"
        )

    return {
        "schema": "q7_gpu_admission_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "gpu_tier": gpu_tier,
        "gpu_name": gpu_name,
        "selected_backend": "fast_stack" if admitted else "pytorch_ref",
        "fast_stack_admitted": admitted,
        "fast_stack_status": fast_status,
        "admission_reasons": reasons,
        "speedup_metrics": speedup_metrics,
        "pytorch_ref": ref_report,
        "fast_stack": fast_report,
        "wheel_info": dict(wheel_info or fast_report.get("wheel_info", {})),
    }


def run_b_gt_1_parity_suite(
    *,
    config_path: Path | str | None = None,
    stage14b_checkpoint: Path | str,
    real_iq_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    candidate_batch_size: int = 8,
    selected_backend: str = "pytorch_ref",
    gpu_tier: str = "",
    output_json: Path | str | None = None,
) -> dict[str, Any]:
    """Run B>1 vs B=1 parity check on the qualified backend for both frozen and prefix_latched."""
    frozen_res = run_eval_b_gt_1_parity_cli(
        config_path=config_path,
        stage14b_checkpoint=stage14b_checkpoint,
        real_iq_dir=real_iq_dir,
        public_cache_dir=public_cache_dir,
        candidate_batch_size=int(candidate_batch_size),
        gate_mode="frozen",
    )
    prefix_res = run_eval_b_gt_1_parity_cli(
        config_path=config_path,
        stage14b_checkpoint=stage14b_checkpoint,
        real_iq_dir=real_iq_dir,
        public_cache_dir=public_cache_dir,
        candidate_batch_size=int(candidate_batch_size),
        gate_mode="prefix_latched",
    )

    combined_workloads: dict[str, Any] = {}
    for w_name in frozen_res.get("workloads", {}):
        wf = frozen_res["workloads"][w_name]
        wp = prefix_res["workloads"].get(w_name, {})
        eq_admitted = bool(wf["equal_len"]["admitted"] and wp.get("equal_len", {}).get("admitted", False))
        lp_admitted = bool(wf["left_pad"]["admitted"] and wp.get("left_pad", {}).get("admitted", False))
        if eq_admitted:
            sel_bsz, sel_eq, sel_strat = int(candidate_batch_size), True, "equal_len_scored_exact"
        elif lp_admitted:
            sel_bsz, sel_eq, sel_strat = int(candidate_batch_size), False, "left_pad_scored_exact"
        else:
            sel_bsz, sel_eq, sel_strat = 1, True, "b1_fallback"
        combined_workloads[w_name] = {
            "selected_batch_size": sel_bsz,
            "selected_equal_length_buckets": sel_eq,
            "selected_strategy": sel_strat,
            "admitted_b_gt_1": sel_bsz > 1,
            "frozen": wf,
            "prefix_latched": wp,
        }

    report = {
        "schema": "stage15_b_gt_1_parity_report_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "gpu_tier": gpu_tier,
        "selected_backend": selected_backend,
        "candidate_batch_size": int(candidate_batch_size),
        "authoritative_ebq_batch_size": 1,
        "authoritative_qualification_batch_size": 1,
        "workloads": combined_workloads,
        "modes": {
            "frozen": frozen_res,
            "prefix_latched": prefix_res,
        },
    }
    if output_json is not None:
        write_sanitized_json(output_json, report)
    return report


def render_q7_admission_summary_md(
    l4_report: Mapping[str, Any] | None,
    a100_report: Mapping[str, Any] | None,
    b_parity_report: Mapping[str, Any] | None = None,
    manifests_report: Mapping[str, Any] | None = None,
) -> str:
    """Render hygiene-safe Markdown summary without broken relative links."""
    lines: list[str] = [
        "# M3B.1d Q7 Kernel Admission & Pre-Training Artifact Summary",
        "",
        f"Generated UTC: `{dt.datetime.now(dt.timezone.utc).isoformat()}`",
        "",
        "## 1. Per-GPU Backend Admission Decisions",
        "",
        "| GPU Tier | Hardware | Selected Backend | Fast-Stack Status | Step 5 (ref -> fast tok/s) | Arm A Train (ref -> fast tok/s) | Arm B QR Train (ref -> fast tok/s) | E2E Speedup |",
        "|---|---|---|---|---:|---:|---:|---:|",
    ]
    for label, rep in (("L4", l4_report), ("A100", a100_report)):
        if rep is None:
            lines.append(f"| {label} | N/A | pending | N/A | N/A | N/A | N/A | N/A |")
            continue
        ref = rep.get("pytorch_ref", {})
        fast = rep.get("fast_stack") or {}
        spd = rep.get("speedup_metrics", {})
        s5_r = ref.get("step5", {}).get("tokens_per_sec", 0.0)
        s5_f = fast.get("step5", {}).get("tokens_per_sec", "N/A")
        aa_r = ref.get("e2e_summary", {}).get("train_arm_a_tok_per_s", 0.0)
        aa_f = fast.get("e2e_summary", {}).get("train_arm_a_tok_per_s", "N/A")
        ab_r = ref.get("e2e_summary", {}).get("train_arm_b_tok_per_s", 0.0)
        ab_f = fast.get("e2e_summary", {}).get("train_arm_b_tok_per_s", "N/A")
        lines.append(
            f"| {label} | {rep.get('gpu_name', label)} | `{rep.get('selected_backend')}` | `{rep.get('fast_stack_status')}` | "
            f"{s5_r} -> {s5_f} | {aa_r} -> {aa_f} | {ab_r} -> {ab_f} | {spd.get('e2e_workload_speedup', 'N/A')} |"
        )

    lines.extend(["", "## 2. Gate & Runtime Dispatch Details", ""])
    for label, rep in (("L4", l4_report), ("A100", a100_report)):
        if rep is None:
            continue
        lines.append(f"### {label} (`{rep.get('gpu_name', label)}`)")
        lines.append(f"- Selected backend: `{rep.get('selected_backend')}` (admitted fast stack: `{rep.get('fast_stack_admitted')}`)")
        for reason in rep.get("admission_reasons", []):
            lines.append(f"- Reason: {sanitize_for_hygiene(str(reason), preserve_json_escapes=False)}")
        for b_key in ("pytorch_ref", "fast_stack"):
            sub = rep.get(b_key)
            if not sub:
                continue
            gc_rep = sub.get("gate_c", {})
            gd_rep = sub.get("gate_d", {})
            gq_rep = sub.get("gate_q1", {})
            dt_rep = sub.get("dispatch_eval", {})
            lines.append(
                f"- `{b_key}`: GateC=`{gc_rep.get('bitwise_exact_matches')}/{gc_rep.get('total_full_logit_tensor_checks')}` "
                f"(max_abs=`{gc_rep.get('batch0_max_abs_diff')}`), GateD=`{gd_rep.get('passed')}`, "
                f"Q1=`{gq_rep.get('passed')}` (ptrs=`{gq_rep.get('total_distinct_pointers')}`), "
                f"Dispatch=`{dt_rep.get('passed')}` (`{dt_rep.get('fast_stack_status')}`), "
                f"GradDet=`{sub.get('grad_determinism', {}).get('passed')}`, "
                f"Reload=`{sub.get('pristine_reload', {}).get('passed')}`"
            )
        lines.append("")

    if b_parity_report is not None:
        lines.extend(["## 3. B>1 vs B=1 Engineering-Panel Parity", ""])
        lines.append("- Authoritative EBQ batch size: `1`")
        lines.append("- Authoritative qualification batch size: `1`")
        for w_name, w_rec in b_parity_report.get("workloads", {}).items():
            lines.append(
                f"- `{w_name}`: selected_batch_size=`{w_rec.get('selected_batch_size')}`, "
                f"strategy=`{w_rec.get('selected_strategy')}`"
            )
        lines.append("")

    if manifests_report is not None:
        lines.extend(["## 4. Shared LoRA Init & 1.5M Pretokenized Stream Manifests", ""])
        s_init = manifests_report.get("shared_lora_init", {})
        p_str = manifests_report.get("pilot_stream_manifest", {})
        b_str = manifests_report.get("bridge_stream_manifest", {})
        lines.append(
            f"- Shared LoRA init (`{s_init.get('filename')}`): `file_sha256={s_init.get('file_sha256')}`, "
            f"`lora_state_sha256={s_init.get('lora_state_sha256')}`, params=`{s_init.get('total_lora_params')}`"
        )
        lines.append(
            f"- Pilot stream (`{p_str.get('filename')}`): `manifest_sha256={p_str.get('manifest_sha256')}`, "
            f"`file_sha256={p_str.get('file_sha256')}`"
        )
        lines.append(
            f"- Bridge stream (`{b_str.get('filename')}`): `manifest_sha256={b_str.get('manifest_sha256')}`, "
            f"`file_sha256={b_str.get('file_sha256')}`"
        )
        lines.append("")

    return _sanitize_text_and_emails("\n".join(lines), preserve_json_escapes=False)


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Q7 Kernel Admission Benchmark & M3B.1d Runner")
    ap.add_argument(
        "--mode",
        type=str,
        required=True,
        choices=[
            "prefetch_iq",
            "build_bridge_stream",
            "install_fast_wheels",
            "run_backend",
            "finalize_gpu_report",
            "eval_b_gt_1_parity",
        ],
    )
    ap.add_argument("--config", type=str, default=str(DEFAULT_STAGE15_PILOT_V2_CONFIG_PATH))
    ap.add_argument("--backend", type=str, default="pytorch_ref", choices=["pytorch_ref", "fast_stack"])
    ap.add_argument("--gpu-tier", type=str, default="L4")
    ap.add_argument("--stage14b-checkpoint", type=str, default="")
    ap.add_argument("--shared-lora-init-path", type=str, default="")
    ap.add_argument("--stream-manifest-path", type=str, default="")
    ap.add_argument("--real-iq-dir", type=str, default="")
    ap.add_argument("--public-cache-dir", type=str, default="")
    ap.add_argument("--wheel-info-json", type=str, default="")
    ap.add_argument("--ref-json", type=str, default="")
    ap.add_argument("--fast-json", type=str, default="")
    ap.add_argument("--output-json", type=str, default="")
    ap.add_argument("--candidate-batch-size", type=int, default=8)
    ap.add_argument("--bench-warmup", type=int, default=10)
    ap.add_argument("--bench-steps", type=int, default=30)
    ap.add_argument("--bench-seq-len", type=int, default=2048)
    args = ap.parse_args(argv)

    if args.mode == "prefetch_iq":
        res = prefetch_train_real_iq_assets(
            config_path=args.config,
            public_cache_dir=args.public_cache_dir or None,
        )
        if args.output_json:
            write_sanitized_json(args.output_json, res)
        print(_sanitized_json_text(res), flush=True)
        return 0

    if args.mode == "build_bridge_stream":
        if not args.stream_manifest_path:
            raise ValueError("--stream-manifest-path is required")
        res = build_bridge_stream_manifest(
            config_path=args.config,
            manifest_path=args.stream_manifest_path,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
        )
        if args.output_json:
            write_sanitized_json(args.output_json, res)
        print(_sanitized_json_text(res), flush=True)
        return 0

    if args.mode == "install_fast_wheels":
        res = probe_and_install_fast_wheels()
        if args.output_json:
            write_sanitized_json(args.output_json, res)
        print(_sanitized_json_text(res), flush=True)
        return 0

    if args.mode == "run_backend":
        if not args.stage14b_checkpoint or not args.shared_lora_init_path or not args.stream_manifest_path:
            raise ValueError("--stage14b-checkpoint, --shared-lora-init-path, and --stream-manifest-path are required")
        try:
            res = run_backend_q7_suite(
                backend=args.backend,
                gpu_tier=args.gpu_tier,
                config_path=args.config,
                stage14b_checkpoint=args.stage14b_checkpoint,
                shared_lora_init_path=args.shared_lora_init_path,
                stream_manifest_path=args.stream_manifest_path,
                real_iq_dir=args.real_iq_dir or None,
                public_cache_dir=args.public_cache_dir or None,
                wheel_info_json=args.wheel_info_json or None,
                output_json=args.output_json or None,
                bench_warmup=int(args.bench_warmup),
                bench_steps=int(args.bench_steps),
                bench_seq_len=int(args.bench_seq_len),
            )
            return 0 if res.get("all_gates_passed") else (1 if args.backend == "pytorch_ref" else 0)
        except Exception as exc:
            if args.backend == "pytorch_ref":
                raise
            err_rep = {
                "schema": "q7_backend_benchmark_v1",
                "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "backend": args.backend,
                "gpu_tier": args.gpu_tier,
                "all_gates_passed": False,
                "error": _strip_fallback_warning_text(repr(exc)),
            }
            if args.output_json:
                write_sanitized_json(args.output_json, err_rep)
            print(_sanitized_json_text(err_rep), flush=True)
            return 0

    if args.mode == "finalize_gpu_report":
        if not args.ref_json or not args.output_json:
            raise ValueError("--ref-json and --output-json are required")
        ref_rep = json.loads(Path(args.ref_json).read_text(encoding="utf-8"))
        fast_rep = json.loads(Path(args.fast_json).read_text(encoding="utf-8")) if (args.fast_json and Path(args.fast_json).is_file()) else None
        wh_info = json.loads(Path(args.wheel_info_json).read_text(encoding="utf-8")) if (args.wheel_info_json and Path(args.wheel_info_json).is_file()) else None
        adm = evaluate_q7_admission(ref_rep, fast_rep, wheel_info=wh_info)
        write_sanitized_json(args.output_json, adm)
        print(_sanitized_json_text({"gpu_tier": adm["gpu_tier"], "selected_backend": adm["selected_backend"], "fast_stack_admitted": adm["fast_stack_admitted"], "fast_stack_status": adm["fast_stack_status"]}), flush=True)
        return 0

    if args.mode == "eval_b_gt_1_parity":
        if not args.stage14b_checkpoint:
            raise ValueError("--stage14b-checkpoint is required")
        res = run_b_gt_1_parity_suite(
            config_path=args.config,
            stage14b_checkpoint=args.stage14b_checkpoint,
            real_iq_dir=args.real_iq_dir or None,
            public_cache_dir=args.public_cache_dir or None,
            candidate_batch_size=int(args.candidate_batch_size),
            selected_backend=args.backend,
            gpu_tier=args.gpu_tier,
            output_json=args.output_json or None,
        )
        print(_sanitized_json_text({"selected_backend": res["selected_backend"], "workloads": {k: v["selected_strategy"] for k, v in res["workloads"].items()}}), flush=True)
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
