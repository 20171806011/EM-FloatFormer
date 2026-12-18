"""Stage 22A CLI Runner & Colab L4 BF16 Driver (`preflight`, `smoke`, `run_a_s1`, `run_a_d0r`, `run_a_s2`, `eval_public`).

Supports BOTH:
- `--mock`: fast CPU-only E2E verification (`S20MockCausalLM`, strict mock/real isolation).
- Real CUDA BF16 (`Qwen/Qwen3.5-4B @ 851bf6e8`, `TF32=False`, explicit SDPA, flushed logs every
  step/eval, atomic checkpoint save/load, strictly resuming `A-S2` from `A-S1` checkpoint and
  NEVER from overfitted `A-D0R` weights).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import gc
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import platform
import time
from typing import Any, Sequence

import numpy as np
import torch

from research.stage20_rcg_rnd.data_s20 import (
    audit_spacing_supports,
    extract_s20_operator_state,
    render_s20_struct_table,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20HostBundle,
    collect_s20_lora_params,
    hash_lora_snapshot,
    inject_s20_lora,
    load_s20_host_bundle,
    load_s20_lora_weights,
    render_s20_chat_segments,
    reset_s20_lora_weights,
    resolve_primary_eos_id,
    snapshot_s20_lora_weights,
    verify_deceptive_text_native_bypass_s20,
    verify_fork_vs_uncached_parity_s20,
    verify_tokenizer_s20_contract,
)

from . import (
    S22A_D0R_DIAG_STEP,
    S22A_D0R_PASS_THRESH,
    S22A_D0R_ROOTS_PER_PANEL,
    S22A_D0R_TOTAL_STEPS,
    S22A_DOMAIN_PREFIX,
    S22A_GLOBAL_TORCH_SEED,
    S22A_HOST_REPO,
    S22A_HOST_REV,
    S22A_INIT_SEEDS,
    S22A_S1_EPOCHS,
    S22A_S1_PAIRS_PER_STEP,
    S22A_S1_ROOTS_PER_TASK,
    S22A_S1_TOTAL_STEPS,
    S22A_S2_EPOCHS,
    S22A_S2_ROOTS_PER_FLOW,
    S22A_S2_TOTAL_STEPS,
    S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
    S22A_SPEC_ID,
)
from .data_s22a import (
    audit_b2_nondeg64_invariants,
    audit_s22a_isolation,
    audit_s22a_s1_coverage,
    audit_s22a_s2_balance,
    build_s22a_b2_nondeg64_panel,
    build_s22a_d0r_manifest,
    build_s22a_dev_gate64,
    build_s22a_eng8_regression,
    build_s22a_four_flow_step_batches,
    build_s22a_s1_pools,
    build_s22a_s1_step_batches,
    build_s22a_s2_pools,
)
from .train_eval_s22a import (
    S22ATrainConfig,
    classify_a_d0r_stop_status,
    create_s22a_optimizer,
    evaluate_s22a_b2_nondeg64,
    evaluate_s22a_eng8_regression,
    evaluate_s22a_main_panels,
    run_s22a_anti_shortcut_and_equivariance_audit,
    run_s22a_tf_train_step,
)


def _log(msg: str) -> None:
    print(msg, flush=True)


@dataclass(frozen=True)
class _S22ASchedule:
    is_mock: bool
    s1_roots_per_task: int
    s1_val_per_task: int
    s1_epochs: int
    s1_total_steps: int
    d0r_roots_per_panel: int
    d0r_diag_step: int
    d0r_total_steps: int
    d0r_pass_thresh: int
    s2_roots_per_flow: int
    s2_epochs: int
    s2_total_steps: int
    s2_ckpt_steps: tuple[int, ...]
    dev_gate_n: int
    nondeg_n: int
    eng_n: int
    warmup_steps: int


REAL_S22A_SCHEDULE = _S22ASchedule(
    is_mock=False,
    s1_roots_per_task=S22A_S1_ROOTS_PER_TASK,  # 128
    s1_val_per_task=8,                          # 5 x 8 = 40 held-out pairs
    s1_epochs=S22A_S1_EPOCHS,                   # 2
    s1_total_steps=S22A_S1_TOTAL_STEPS,         # 160
    d0r_roots_per_panel=S22A_D0R_ROOTS_PER_PANEL,  # 16
    d0r_diag_step=S22A_D0R_DIAG_STEP,           # 128 (diagnostic only)
    d0r_total_steps=S22A_D0R_TOTAL_STEPS,       # 256
    d0r_pass_thresh=S22A_D0R_PASS_THRESH,       # 15
    s2_roots_per_flow=S22A_S2_ROOTS_PER_FLOW,   # 256
    s2_epochs=S22A_S2_EPOCHS,                   # 2
    s2_total_steps=S22A_S2_TOTAL_STEPS,         # 256
    s2_ckpt_steps=(128, 256),
    dev_gate_n=64,
    nondeg_n=64,
    eng_n=8,
    warmup_steps=16,
)

# Strictly CPU --mock unit/E2E scale (NEVER accepted on CUDA!)
MOCK_S22A_SCHEDULE = _S22ASchedule(
    is_mock=True,
    s1_roots_per_task=4,     # 5 x 4 x 2 / 8 = 5 steps
    s1_val_per_task=2,       # 5 x 2 = 10 pairs (>=2 per bucket for matched_signal_shuffle!)
    s1_epochs=2,
    s1_total_steps=5,
    d0r_roots_per_panel=2,
    d0r_diag_step=2,
    d0r_total_steps=4,
    d0r_pass_thresh=0,       # allow E2E mock flow through run_a_s2
    s2_roots_per_flow=4,     # 4 x 4 x 2 / 8 = 4 steps
    s2_epochs=2,
    s2_total_steps=4,
    s2_ckpt_steps=(2, 4),
    dev_gate_n=2,
    nondeg_n=4,
    eng_n=1,
    warmup_steps=2,
)


def _schedule_for(mock: bool) -> _S22ASchedule:
    return MOCK_S22A_SCHEDULE if mock else REAL_S22A_SCHEDULE


def _seed_everything() -> None:
    torch.manual_seed(S22A_GLOBAL_TORCH_SEED)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(S22A_GLOBAL_TORCH_SEED)


def _cleanup_mem() -> None:
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()


def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    """Atomically write strictly finite, UTF-8 without BOM, pure-LF JSON."""
    _assert_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def read_json_checked(path: Path, *, expect_mock: bool | None = None) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required upstream Stage 22A receipt: {path.name}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("spec_id") != S22A_SPEC_ID:
        raise RuntimeError(f"Invalid or mismatched spec_id in {path.name}: {data.get('spec_id')}")
    if expect_mock is not None and bool(data.get("is_mock")) != bool(expect_mock):
        raise RuntimeError(
            f"Mock/Real isolation violation in {path.name}: receipt is_mock={data.get('is_mock')} vs {expect_mock}"
        )
    return data


def _atomic_torch_save(payload: dict[str, Any], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    torch.save(payload, tmp)
    os.replace(tmp, path)


def save_verified_lora_checkpoint(
    path: Path,
    *,
    model: torch.nn.Module,
    stage: str,
    step: int,
    total_steps: int,
    is_mock: bool,
    init_seed: int,
    optimizer: torch.optim.Optimizer | None = None,
    history: Sequence[dict[str, Any]] = (),
    source_checkpoint_sha256: str | None = None,
) -> str:
    snap = snapshot_s20_lora_weights(model)
    sha = hash_lora_snapshot(snap)
    payload: dict[str, Any] = {
        "spec_id": S22A_SPEC_ID,
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "stage": str(stage),
        "step": int(step),
        "total_steps": int(total_steps),
        "is_mock": bool(is_mock),
        "init_seed": int(init_seed),
        "lora_state": snap,
        "lora_sha256": sha,
        "source_checkpoint_sha256": source_checkpoint_sha256,
        "optimizer_state": optimizer.state_dict() if optimizer is not None else None,
        "history": list(history),
    }
    _atomic_torch_save(payload, path)
    return sha


def load_verified_lora_checkpoint(
    path: Path,
    *,
    expected_stage: str,
    expect_mock: bool,
) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required Stage 22A checkpoint: {path.name}")
    ckpt = torch.load(path, map_location="cpu", weights_only=False)
    if not isinstance(ckpt, dict):
        raise RuntimeError(f"Corrupt checkpoint {path.name}")
    if ckpt.get("spec_id") != S22A_SPEC_ID:
        raise RuntimeError(f"Checkpoint spec_id mismatch in {path.name}")
    if ckpt.get("stage") != expected_stage:
        raise RuntimeError(
            f"Checkpoint stage guard triggered on {path.name}: expected {expected_stage!r}, got {ckpt.get('stage')!r}"
        )
    if bool(ckpt.get("is_mock")) != bool(expect_mock):
        raise RuntimeError(f"Checkpoint mock/real mismatch in {path.name}")
    lora_state = ckpt.get("lora_state")
    if not isinstance(lora_state, dict) or hash_lora_snapshot(lora_state) != ckpt.get("lora_sha256"):
        raise RuntimeError(f"Checkpoint SHA-256 verification failed for {path.name}")
    return ckpt


def _base_frozen_weights_sha256(model: torch.nn.Module) -> str:
    h = hashlib.sha256()
    items = sorted(
        (name.replace(".base_layer.", "."), p)
        for name, p in model.named_parameters()
        if not (name.endswith(".lora_A") or name.endswith(".lora_B"))
    )
    for name, p in items:
        t = p.detach().cpu().contiguous()
        h.update(f"{name}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(t.reshape(-1).view(torch.uint8).numpy().tobytes())
    return h.hexdigest()


def _collect_env(bundle: S20HostBundle | None, *, mock: bool) -> dict[str, Any]:
    def _pkg(name: str) -> str | None:
        try:
            return importlib.metadata.version(name)
        except Exception:
            return None

    gpu_name = None
    vram_gb = 0.0
    if bundle is not None and bundle.device.type == "cuda" and torch.cuda.is_available():
        gpu_name = torch.cuda.get_device_name(0)
        vram_gb = round(float(torch.cuda.get_device_properties(0).total_memory) / (1024**3), 3)

    return {
        "spec_id": S22A_SPEC_ID,
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "python_version": platform.python_version(),
        "torch_version": torch.__version__,
        "numpy_version": np.__version__,
        "transformers_version": _pkg("transformers"),
        "host_repo": bundle.repo_id if bundle is not None else S22A_HOST_REPO,
        "host_revision": bundle.revision if bundle is not None else S22A_HOST_REV,
        "device": str(bundle.device) if bundle is not None else "cpu",
        "dtype": str(bundle.dtype) if bundle is not None else "float32",
        "allow_tf32_matmul": bool(torch.backends.cuda.matmul.allow_tf32) if torch.cuda.is_available() else False,
        "allow_tf32_cudnn": bool(torch.backends.cudnn.allow_tf32) if torch.cuda.is_available() else False,
        "is_mock": bool(mock),
        "gpu_name": gpu_name,
        "vram_total_gb": vram_gb,
    }


def _receipt_base(stage: str, status: str, *, mock: bool, wall_s: float) -> dict[str, Any]:
    return {
        "spec_id": S22A_SPEC_ID,
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "stage": stage,
        "status": status,
        "is_mock": bool(mock),
        "wall_seconds": round(float(wall_s), 3),
    }


def _locked_tf_cfg_dict(cfg: S22ATrainConfig) -> dict[str, Any]:
    return {
        "teacher_forcing": cfg.teacher_forcing,
        "self_roll_in": cfg.self_roll_in,
        "scheduled_sampling": cfg.scheduled_sampling,
        "margin_loss": cfg.margin_loss,
        "enable_thinking": cfg.enable_thinking,
        "max_grad_norm": cfg.max_grad_norm,
        "lr_peak": cfg.lr_peak,
        "lr_end": cfg.lr_end,
        "warmup_steps": cfg.warmup_steps,
        "weight_decay": cfg.weight_decay,
    }


# ---------------------------------------------------------------------------
# Subcommand 1: `preflight`
# ---------------------------------------------------------------------------

def cmd_preflight(*, out_dir: Path, mock: bool = False) -> dict[str, Any]:
    """Run CPU-only Stage 22A preflight: spacing, A-S1/A-D0R/A-S2/B2_NONDEG64 invariants, isolation & 352-tok BPE."""
    t0 = time.monotonic()
    _log(f"[S22A preflight] START mock={mock}")
    _seed_everything()
    out_dir.mkdir(parents=True, exist_ok=True)

    spacing_audit = audit_spacing_supports()

    # Full production-size dataset invariant audits (fast CPU, ~15s real or ~1s mock)
    s1_n = 128 if not mock else 4
    s2_n = 256 if not mock else 4
    d0r_n = 16 if not mock else 2
    nd_n = 64 if not mock else 4

    s1_pools = build_s22a_s1_pools("a_s1_fit", n_per_task=s1_n, verify_oracles=True)
    s1_cov = audit_s22a_s1_coverage(s1_pools)
    s1_batches = build_s22a_s1_step_batches(s1_pools, split="a_s1_fit", epochs=2, pairs_per_step=8)

    d0r_man = build_s22a_d0r_manifest("a_d0r_fit", n_roots=d0r_n, verify_oracles=True)
    d0r_steps = S22A_D0R_TOTAL_STEPS if not mock else 4
    d0r_batches = build_s22a_four_flow_step_batches(
        d0r_man["train_pools"], split="a_d0r_fit", stage_tag="D0R", total_steps=d0r_steps
    )

    s2_pools = build_s22a_s2_pools("a_s2_fit", n_per_flow=s2_n, verify_oracles=True)
    s2_bal = audit_s22a_s2_balance(s2_pools)
    s2_steps = S22A_S2_TOTAL_STEPS if not mock else 4
    s2_batches = build_s22a_four_flow_step_batches(
        s2_pools, split="a_s2_fit", stage_tag="S2", total_steps=s2_steps
    )

    nd_roots = build_s22a_b2_nondeg64_panel("b2_nondeg64", n_roots=nd_n, verify_oracles=True)
    nd_aud = audit_b2_nondeg64_invariants(nd_roots)

    dev_n = 8 if not mock else 2
    dev_sample = build_s22a_dev_gate64("dev_gate64", n_roots=dev_n, verify_oracles=True)
    eng_sample = build_s22a_eng8_regression("eng_8_reg", n_roots=(8 if not mock else 1), verify_oracles=True)

    iso_groups: dict[str, Sequence[Any]] = {
        **{f"s1_{k}": v for k, v in s1_pools.items()},
        **{f"s2_{k}": v for k, v in s2_pools.items()},
        "d0r_B1": d0r_man["eval_panels"]["B1"],
        "d0r_AB": d0r_man["eval_panels"]["B_ABST"],
        "d0r_B2": d0r_man["eval_panels"]["B2"],
        "b2_nondeg64": nd_roots,
        "dev_B1": dev_sample["B1"],
        "dev_AB": dev_sample["B_ABST"],
        "dev_B2": dev_sample["B2"],
        "eng_8_reg": eng_sample,
    }
    iso_audit = audit_s22a_isolation(iso_groups)

    # Tokenizer audits (mock + real Qwen3.5-4B 352-token Round-1 check)
    tok_audits: dict[str, Any] = {}
    mock_bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    tok_audits["mock_tokenizer"] = verify_tokenizer_s20_contract(mock_bundle.tokenizer, expect_qwen_352=False)
    try:
        from huggingface_hub import snapshot_download
        from transformers import AutoTokenizer

        tok_dir = snapshot_download(
            repo_id=S22A_HOST_REPO,
            revision=S22A_HOST_REV,
            allow_patterns=["config.json", "tokenizer.json", "tokenizer_config.json", "chat_template.jinja"],
            local_files_only=True,
        )
        qtok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
        q_aud = verify_tokenizer_s20_contract(qtok, expect_qwen_352=True)
        tok_audits["qwen35_4b_tokenizer"] = q_aud
    except Exception as exc:
        if not mock:
            raise RuntimeError(f"Real Qwen3.5-4B tokenizer verification failed: {exc}") from exc
        tok_audits["qwen35_4b_tokenizer"] = {"skipped_in_mock": True, "reason": str(exc)}

    all_ok = bool(
        spacing_audit["passed"]
        and s1_cov["passed"]
        and (mock or s2_bal["passed"])
        and nd_aud["passed"]
        and iso_audit["passed"]
    )
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("preflight", "PASS" if all_ok else "FAIL", mock=mock, wall_s=elapsed),
        "env": _collect_env(None, mock=mock),
        "locked_train_config": _locked_tf_cfg_dict(S22ATrainConfig()),
        "round1_signal_table_token_len": S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
        "spacing_audit_passed": spacing_audit["passed"],
        "a_s1_schedule": {
            "total_steps": len(s1_batches),
            "pairs_per_step": len(s1_batches[0]),
            "roots_per_task": s1_n,
            "coverage": s1_cov,
        },
        "a_d0r_schedule": {
            "total_steps": len(d0r_batches),
            "pairs_per_step": len(d0r_batches[0]),
            "roots_per_panel": d0r_n,
            "pool_sizes": {k: len(v) for k, v in d0r_man["train_pools"].items()},
        },
        "a_s2_schedule": {
            "total_steps": len(s2_batches),
            "pairs_per_step": len(s2_batches[0]),
            "roots_per_flow": s2_n,
            "balance": s2_bal,
        },
        "b2_nondeg64_audit": nd_aud,
        "eng_8_metadata": {
            "panel_role": "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND",
            "is_unseen_blind": False,
            "n_roots_checked": len(eng_sample),
        },
        "isolation_audit": iso_audit,
        "tokenizer_audits": tok_audits,
    }
    write_json_lf(out_dir / "stage22a_cpu_preflight.json", receipt)
    if not all_ok:
        raise RuntimeError("Stage 22A preflight failed!")
    _log(f"[S22A preflight] PASS elapsed={elapsed:.1f}s")
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 2: `smoke`
# ---------------------------------------------------------------------------

def cmd_smoke(
    *,
    out_dir: Path,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run L4 BF16 (or CPU `--mock`) 100% TF structural, telemetry, parity & native bypass smoke test."""
    t0 = time.monotonic()
    _log(f"[S22A smoke] START device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    pre = read_json_checked(out_dir / "stage22a_cpu_preflight.json", expect_mock=mock)
    if pre.get("status") != "PASS":
        raise RuntimeError("smoke blocked: upstream preflight is not PASS")

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    tok_audit = verify_tokenizer_s20_contract(bundle.tokenizer, expect_qwen_352=(not mock))
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    frozen_before = _base_frozen_weights_sha256(bundle.model)
    lora_audit = inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["smoke"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    s1_sm = build_s22a_s1_pools("smoke", n_per_task=1, verify_oracles=True)
    s2_sm = build_s22a_s2_pools("smoke", n_per_flow=1, verify_oracles=True)
    smoke_batch = [
        s1_sm["SIGN"][0],
        s1_sm["AXIS"][0],
        s1_sm["JUMP"][0],
        s1_sm["PHASE"][0],
        s2_sm["B2-comp"][0],
    ]

    # 1. Run 2 discarded 100% TF steps verifying all rich telemetry fields
    tf_cfg = S22ATrainConfig(warmup_steps=2)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)
    step_logs: list[dict[str, Any]] = []
    for st_i in (1, 2):
        rec = run_s22a_tf_train_step(
            bundle, smoke_batch, optimizer=opt, cfg=tf_cfg, step_1based=st_i, total_steps=2, eos_id=eos_id
        )
        step_logs.append(rec)
        _log(
            f"[S22A smoke] step={st_i}/2 lr={rec['lr']:.2e} loss={rec['loss']:.4f} "
            f"g_pre={rec['grad_norm_preclip']:.3f} g_post={rec['grad_norm_postclip']:.3f} "
            f"upd={rec['optimizer_update_norm']:.5f}"
        )

    # 2. Fork-vs-uncached parity across all 5 frames (SIGN, AXIS, JUMP, PHASE, SUM) after 2 TF steps
    tol = 0.25 if bundle.dtype == torch.bfloat16 else 1e-4
    parity_records: list[dict[str, Any]] = []
    for pr in smoke_batch:
        st = extract_s20_operator_state(pr.page_a, mode="full")
        tbl = render_s20_struct_table(st)
        p_ids, sig_ids, s_ids = render_s20_chat_segments(bundle.tokenizer, user_suffix=pr.query_a.user_suffix, signal_text=tbl)
        pres = verify_fork_vs_uncached_parity_s20(
            bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=None, signal_text_ids=sig_ids,
            query=pr.query_a, suffix_ids=s_ids, device=bundle.device, dtype=bundle.dtype,
            gate_mode="prefix_latched", max_logit_tol=tol,
        )
        if not pres["passed"]:
            raise RuntimeError(f"smoke fork parity failed on {pr.query_a.task_type}: {pres}")
        parity_records.append({"task_type": pr.query_a.task_type, "result": pres})

    # 3. Deceptive pure-text native bypass == 0.0 + frozen base weights unchanged
    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    if not bypass_after["passed"]:
        raise RuntimeError(f"smoke deceptive bypass failed: {bypass_after}")
    frozen_after = _base_frozen_weights_sha256(bundle.model)
    if frozen_before != frozen_after:
        raise RuntimeError("smoke frozen base weights mutated!")

    reset_s20_lora_weights(bundle.model, init_seed=S22A_INIT_SEEDS["smoke"])
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("smoke", "PASS", mock=mock, wall_s=elapsed),
        "env": _collect_env(bundle, mock=mock),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "tokenizer_audit": tok_audit,
        "lora_audit": lora_audit,
        "smoke_2step_telemetry": step_logs,
        "parity_5frames_after_2steps": parity_records,
        "deceptive_text_bypass": bypass_after,
        "frozen_weights_unchanged": True,
    }
    write_json_lf(out_dir / "smoke_receipt.json", receipt)
    _log(f"[S22A smoke] PASS elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 3: `run_a_s1` (Mandatory 5-Task Atomic + Addressing Warmup)
# ---------------------------------------------------------------------------

def cmd_run_a_s1(
    *,
    out_dir: Path,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run `A-S1` warmup (`5 x 128 = 640` pairs x 2 epochs / 8 = `160` steps), save `checkpoints/a_s1_final.pt`."""
    t0 = time.monotonic()
    _log(f"[S22A run_a_s1] START device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)
    sm_rec = read_json_checked(out_dir / "smoke_receipt.json", expect_mock=mock)
    if sm_rec.get("status") != "PASS":
        raise RuntimeError("run_a_s1 blocked: upstream smoke_receipt is not PASS")

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s1"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    s1_fit = build_s22a_s1_pools("a_s1_fit", n_per_task=sched.s1_roots_per_task, verify_oracles=True)
    s1_cov = audit_s22a_s1_coverage(s1_fit)
    s1_batches = build_s22a_s1_step_batches(
        s1_fit, split="a_s1_fit", epochs=sched.s1_epochs, pairs_per_step=S22A_S1_PAIRS_PER_STEP
    )
    assert len(s1_batches) == sched.s1_total_steps

    tf_cfg = S22ATrainConfig(warmup_steps=sched.warmup_steps)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)
    view_cache: dict[str, Any] = {}
    history: list[dict[str, Any]] = []

    for step_idx, batch in enumerate(s1_batches, start=1):
        rec = run_s22a_tf_train_step(
            bundle, batch, optimizer=opt, cfg=tf_cfg, step_1based=step_idx,
            total_steps=sched.s1_total_steps, eos_id=eos_id, view_cache=view_cache,
        )
        history.append(rec)
        _log(
            f"[S22A A-S1] step={step_idx}/{sched.s1_total_steps} lr={rec['lr']:.2e} "
            f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} "
            f"g_post={rec['grad_norm_postclip']:.3f} upd={rec['optimizer_update_norm']:.5f} "
            f"elapsed={time.monotonic() - t0:.1f}s"
        )

    ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
    s1_sha = save_verified_lora_checkpoint(
        ckpt_path,
        model=bundle.model,
        stage="a_s1",
        step=sched.s1_total_steps,
        total_steps=sched.s1_total_steps,
        is_mock=mock,
        init_seed=S22A_INIT_SEEDS["a_s1"],
        optimizer=opt,
        history=history,
    )

    # Evaluate held-out A-S1 validation pairs with full anti-shortcut & equivariance suite
    s1_val_pools = build_s22a_s1_pools("a_s1_val", n_per_task=sched.s1_val_per_task, verify_oracles=True)
    s1_val_flat = [r for task in sorted(s1_val_pools.keys()) for r in s1_val_pools[task]]
    val_audit = run_s22a_anti_shortcut_and_equivariance_audit(
        bundle, s1_val_flat, ref_bypass_snapshots=ref_bypass["snapshots"], gate_mode="prefix_latched"
    )

    elapsed = time.monotonic() - t0
    passed = bool(
        val_audit["deceptive_text_bypass"]["passed"]
        and val_audit["prefix_hash_invariance"]["passed"]
        and val_audit["cache_intact_all"]
        and val_audit["POWER_68"]["ctrl_twin_identical_all"]
        and val_audit["NULL_68"]["ctrl_twin_identical_all"]
    )
    receipt = {
        **_receipt_base("run_a_s1", "PASS" if passed else "FAIL", mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "total_steps": sched.s1_total_steps,
        "checkpoint_relpath": "checkpoints/a_s1_final.pt",
        "checkpoint_lora_sha256": s1_sha,
        "s1_coverage": s1_cov,
        "val_anti_shortcut_audit": val_audit,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_s1_receipt.json", receipt)
    _log(f"[S22A run_a_s1] END status={receipt['status']} ckpt_sha={s1_sha[:12]} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 4: `run_a_d0r` (16-Root Recovery Diagnostic Starting from A-S1)
# ---------------------------------------------------------------------------

def cmd_run_a_d0r(
    *,
    out_dir: Path,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run `A-D0R` 16-root recovery diagnostic starting from saved `A-S1` checkpoint (`256` steps).

    - `step=128`: logged diagnostically ONLY (separate `B2-jump`, `B2-comp` & field diagnostics).
    - `step=256`: formal gate `>= 15/16` per panel; emits structured stop code on failure
      (`STOP_ADDRESS | STOP_ARITHMETIC | STOP_OPTION_MAP | STOP_FORMAT | STOP_IMPLEMENTATION`).
    - Weights are NEVER migrated to `A-S2` (`d0r_weights_migrated = False`)!
    """
    t0 = time.monotonic()
    _log(f"[S22A run_a_d0r] START device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)
    s1_rec = read_json_checked(out_dir / "a_s1_receipt.json", expect_mock=mock)
    if s1_rec.get("status") != "PASS":
        raise RuntimeError("run_a_d0r blocked: upstream a_s1_receipt is not PASS")

    s1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt = load_verified_lora_checkpoint(s1_ckpt_path, expected_stage="a_s1", expect_mock=mock)

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_d0r"])
    load_s20_lora_weights(bundle.model, s1_ckpt["lora_state"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    d0r_man = build_s22a_d0r_manifest("a_d0r_fit", n_roots=sched.d0r_roots_per_panel, verify_oracles=True)
    d0r_batches = build_s22a_four_flow_step_batches(
        d0r_man["train_pools"], split="a_d0r_fit", stage_tag="D0R", total_steps=sched.d0r_total_steps
    )
    eval_p = d0r_man["eval_panels"]

    tf_cfg = S22ATrainConfig(warmup_steps=sched.warmup_steps)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)
    view_cache: dict[str, Any] = {}
    history: list[dict[str, Any]] = []
    checks: dict[str, Any] = {}
    total_nonfinite = 0
    any_nonfinite_loss = False
    max_grad_seen = 0.0

    for step_idx, batch in enumerate(d0r_batches, start=1):
        rec = run_s22a_tf_train_step(
            bundle, batch, optimizer=opt, cfg=tf_cfg, step_1based=step_idx,
            total_steps=sched.d0r_total_steps, eos_id=eos_id, view_cache=view_cache,
        )
        history.append(rec)
        total_nonfinite += int(rec["nonfinite_grad_count"])
        if not math.isfinite(rec["loss"]):
            any_nonfinite_loss = True
        max_grad_seen = max(max_grad_seen, float(rec["grad_norm_preclip"]))

        _log(
            f"[S22A A-D0R] step={step_idx}/{sched.d0r_total_steps} lr={rec['lr']:.2e} "
            f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} "
            f"g_post={rec['grad_norm_postclip']:.3f} upd={rec['optimizer_update_norm']:.5f} "
            f"elapsed={time.monotonic() - t0:.1f}s"
        )

        if step_idx in (sched.d0r_diag_step, sched.d0r_total_steps):
            ev = evaluate_s22a_main_panels(
                bundle,
                b1_roots=eval_p["B1"],
                ab_roots=eval_p["B_ABST"],
                b2_roots=eval_p["B2"],
                gate_mode="prefix_latched",
                mode="full",
                include_cf64=False,
                include_field_diag=True,
                progress_label=f"a_d0r_step{step_idx}",
            )
            checks[str(step_idx)] = {
                "is_diagnostic_only": (step_idx == sched.d0r_diag_step and step_idx != sched.d0r_total_steps),
                "B1": ev["B1"],
                "B_ABST": ev["B_ABST"],
                "B2": ev["B2"],
                "joint_root": ev["joint_root64"],
                "b2_comp_field_diagnostics_only": ev["b2_comp_field_diagnostics_only"],
                "cache_intact_all": ev["cache_intact_all"],
            }

    final_ev = checks[str(sched.d0r_total_steps)]
    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    verdict = classify_a_d0r_stop_status(
        b1_strict=final_ev["B1"]["strict_roots"],
        b1_n=final_ev["B1"]["n_roots"],
        b1_legal_rate=final_ev["B1"]["legal_rate"],
        ab_strict=final_ev["B_ABST"]["strict_roots"],
        ab_n=final_ev["B_ABST"]["n_roots"],
        ab_legal_rate=final_ev["B_ABST"]["legal_rate"],
        b2_strict=final_ev["B2"]["strict_roots"],
        b2_jump_strict=final_ev["B2"]["jump_strict_roots"],
        b2_comp_strict=final_ev["B2"]["comp_strict_roots"],
        b2_n=final_ev["B2"]["n_roots"],
        b2_jump_legal_rate=final_ev["B2"]["jump_legal_rate"],
        field_diag=final_ev["b2_comp_field_diagnostics_only"],
        impl_checks={
            "nonfinite_grad_count": total_nonfinite,
            "cache_intact_all": final_ev["cache_intact_all"],
            "bypass_passed": bypass_after["passed"],
            "any_nonfinite_loss": any_nonfinite_loss,
            "max_grad_norm_seen": max_grad_seen,
        },
        pass_thresh=sched.d0r_pass_thresh,
    )

    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("run_a_d0r", verdict["status"], mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "resumed_from_checkpoint": "checkpoints/a_s1_final.pt",
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "d0r_weights_migrated": False,
        "diag_step": sched.d0r_diag_step,
        "gate_step": sched.d0r_total_steps,
        "pass_threshold": sched.d0r_pass_thresh,
        "checks": checks,
        "verdict": verdict,
        "deceptive_text_bypass": bypass_after,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_d0r_receipt.json", receipt)
    _log(f"[S22A run_a_d0r] END status={verdict['status']} reason={verdict['reason']} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 5: `run_a_s2` (Balanced 4-Flow Compositional Training From A-S1!)
# ---------------------------------------------------------------------------

def cmd_run_a_s2(
    *,
    out_dir: Path,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run `A-S2` balanced compositional training (`4 x 256 x 2 / 8 = 256` steps).

    STRICTLY resumes from verified `checkpoints/a_s1_final.pt` — NEVER from overfitted `A-D0R`!
    """
    t0 = time.monotonic()
    _log(f"[S22A run_a_s2] START device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)

    s1_rec = read_json_checked(out_dir / "a_s1_receipt.json", expect_mock=mock)
    d0r_rec = read_json_checked(out_dir / "a_d0r_receipt.json", expect_mock=mock)
    if s1_rec.get("status") != "PASS":
        raise RuntimeError("run_a_s2 blocked: upstream a_s1_receipt is not PASS")
    if d0r_rec.get("status") != "PASS":
        raise RuntimeError(
            f"run_a_s2 blocked: upstream a_d0r_receipt stopped with {d0r_rec.get('status')!r} "
            f"(reason={d0r_rec.get('verdict', {}).get('reason')})"
        )

    # STRICT ISOLATION: load verified A-S1 checkpoint (NEVER A-D0R!)
    s1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt = load_verified_lora_checkpoint(s1_ckpt_path, expected_stage="a_s1", expect_mock=mock)

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s2"])
    load_s20_lora_weights(bundle.model, s1_ckpt["lora_state"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    s2_pools = build_s22a_s2_pools("a_s2_fit", n_per_flow=sched.s2_roots_per_flow, verify_oracles=True)
    s2_bal = audit_s22a_s2_balance(s2_pools)
    s2_batches = build_s22a_four_flow_step_batches(
        s2_pools, split="a_s2_fit", stage_tag="S2", total_steps=sched.s2_total_steps, pairs_per_flow_per_step=2
    )
    assert len(s2_batches) == sched.s2_total_steps

    tf_cfg = S22ATrainConfig(warmup_steps=sched.warmup_steps)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)
    view_cache: dict[str, Any] = {}
    history: list[dict[str, Any]] = []
    ckpt_shas: dict[str, str] = {}

    # Support clean resumability from intermediate A-S2 checkpoint if present
    start_step = 1
    ckpt_dir = out_dir / "checkpoints"
    for cand_step in sorted(sched.s2_ckpt_steps, reverse=True):
        cpath = ckpt_dir / f"a_s2_step{cand_step}.pt"
        if cpath.is_file():
            loaded = load_verified_lora_checkpoint(cpath, expected_stage="a_s2", expect_mock=mock)
            if loaded.get("source_checkpoint_sha256") == s1_ckpt["lora_sha256"] and int(loaded["step"]) == cand_step:
                load_s20_lora_weights(bundle.model, loaded["lora_state"])
                if loaded.get("optimizer_state") is not None:
                    opt.load_state_dict(loaded["optimizer_state"])
                history = list(loaded.get("history", []))
                ckpt_shas[str(cand_step)] = str(loaded["lora_sha256"])
                start_step = cand_step + 1
                _log(f"[S22A run_a_s2] RESUMED verified A-S2 checkpoint step={cand_step}/{sched.s2_total_steps}")
                break

    for step_idx in range(start_step, sched.s2_total_steps + 1):
        batch = s2_batches[step_idx - 1]
        rec = run_s22a_tf_train_step(
            bundle, batch, optimizer=opt, cfg=tf_cfg, step_1based=step_idx,
            total_steps=sched.s2_total_steps, eos_id=eos_id, view_cache=view_cache,
        )
        history.append(rec)
        _log(
            f"[S22A A-S2] step={step_idx}/{sched.s2_total_steps} lr={rec['lr']:.2e} "
            f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} "
            f"g_post={rec['grad_norm_postclip']:.3f} upd={rec['optimizer_update_norm']:.5f} "
            f"elapsed={time.monotonic() - t0:.1f}s"
        )
        if step_idx in sched.s2_ckpt_steps:
            sha_s = save_verified_lora_checkpoint(
                ckpt_dir / f"a_s2_step{step_idx}.pt",
                model=bundle.model,
                stage="a_s2",
                step=step_idx,
                total_steps=sched.s2_total_steps,
                is_mock=mock,
                init_seed=S22A_INIT_SEEDS["a_s2"],
                optimizer=opt,
                history=history,
                source_checkpoint_sha256=s1_ckpt["lora_sha256"],
            )
            ckpt_shas[str(step_idx)] = sha_s

    final_path = ckpt_dir / "a_s2_final.pt"
    final_sha = save_verified_lora_checkpoint(
        final_path,
        model=bundle.model,
        stage="a_s2",
        step=sched.s2_total_steps,
        total_steps=sched.s2_total_steps,
        is_mock=mock,
        init_seed=S22A_INIT_SEEDS["a_s2"],
        optimizer=opt,
        history=history,
        source_checkpoint_sha256=s1_ckpt["lora_sha256"],
    )

    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("run_a_s2", "PASS" if bypass_after["passed"] else "FAIL", mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "resumed_from_checkpoint": "checkpoints/a_s1_final.pt",
        "resumed_from_a_d0r": False,
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "total_steps": sched.s2_total_steps,
        "checkpoint_relpath": "checkpoints/a_s2_final.pt",
        "checkpoint_lora_sha256": final_sha,
        "milestone_checkpoint_shas": ckpt_shas,
        "s2_balance_audit": s2_bal,
        "deceptive_text_bypass": bypass_after,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_s2_receipt.json", receipt)
    _log(f"[S22A run_a_s2] END status={receipt['status']} ckpt_sha={final_sha[:12]} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 6: `eval_public` (dev_gate64, B2_NONDEG64, ENG-8 & Anti-Shortcut)
# ---------------------------------------------------------------------------

def cmd_eval_public(
    *,
    out_dir: Path,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    checkpoint_path: Path | None = None,
) -> dict[str, Any]:
    """Evaluate trained Stage 22A `A-S2` checkpoint on all public panels + anti-shortcut/equivariance audits."""
    t0 = time.monotonic()
    _log(f"[S22A eval_public] START device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)

    ckpt_file = checkpoint_path if checkpoint_path is not None else (out_dir / "checkpoints" / "a_s2_final.pt")
    ckpt = load_verified_lora_checkpoint(ckpt_file, expected_stage="a_s2", expect_mock=mock)

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s2"])
    load_s20_lora_weights(bundle.model, ckpt["lora_state"])

    # 1. Matched dev_gate64 (B1, B_ABST, B2-jump, B2-comp, CF64, joint_root64) + POWER_68 & NULL_68
    dev_g = build_s22a_dev_gate64("dev_gate64", n_roots=sched.dev_gate_n, verify_oracles=True)
    ev_dev_full = evaluate_s22a_main_panels(
        bundle, b1_roots=dev_g["B1"], ab_roots=dev_g["B_ABST"], b2_roots=dev_g["B2"],
        gate_mode="prefix_latched", mode="full", include_cf64=True, include_field_diag=True,
        progress_label="dev_gate64_full",
    )
    ev_dev_pow = evaluate_s22a_main_panels(
        bundle, b1_roots=dev_g["B1"], ab_roots=dev_g["B_ABST"], b2_roots=dev_g["B2"],
        gate_mode="prefix_latched", mode="power_68", include_cf64=False, include_field_diag=False,
        progress_label="dev_gate64_power68",
    )
    ev_dev_null = evaluate_s22a_main_panels(
        bundle, b1_roots=dev_g["B1"], ab_roots=dev_g["B_ABST"], b2_roots=dev_g["B2"],
        gate_mode="prefix_latched", mode="null_68", include_cf64=False, include_field_diag=False,
        progress_label="dev_gate64_null68",
    )

    # 2. New public diagnostic panel B2_NONDEG64
    nd_roots = build_s22a_b2_nondeg64_panel("b2_nondeg64", n_roots=sched.nondeg_n, verify_oracles=True)
    ev_nondeg = evaluate_s22a_b2_nondeg64(bundle, nd_roots, gate_mode="prefix_latched", mode="full")

    # 3. ENG-8 regression stress set (explicitly NOT unseen blind!)
    eng_roots = build_s22a_eng8_regression("eng_8_reg", n_roots=sched.eng_n, verify_oracles=True)
    ev_eng8 = evaluate_s22a_eng8_regression(bundle, eng_roots, gate_mode="prefix_latched", mode="full")

    # 4. Full anti-shortcut & equivariance audit on held-out pairs
    val_pools = build_s22a_s1_pools("a_s1_val", n_per_task=sched.s1_val_per_task, verify_oracles=True)
    val_pairs = [r for k in sorted(val_pools.keys()) for r in val_pools[k]]
    anti_shortcut = run_s22a_anti_shortcut_and_equivariance_audit(
        bundle, val_pairs, ref_bypass_snapshots=ref_bypass["snapshots"], gate_mode="prefix_latched"
    )

    hard_controls_ok = bool(
        ev_dev_pow["B1"]["strict_roots"] == 0
        and ev_dev_pow["B_ABST"]["strict_roots"] == 0
        and ev_dev_pow["B2"]["strict_roots"] == 0
        and ev_dev_null["B1"]["strict_roots"] == 0
        and ev_dev_null["B_ABST"]["strict_roots"] == 0
        and ev_dev_null["B2"]["strict_roots"] == 0
        and ev_dev_pow["ctrl_twin_identical_all"]
        and ev_dev_null["ctrl_twin_identical_all"]
        and anti_shortcut["POWER_68"]["ctrl_twin_identical_all"]
        and anti_shortcut["NULL_68"]["ctrl_twin_identical_all"]
        and anti_shortcut["deceptive_text_bypass"]["passed"]
        and anti_shortcut["prefix_hash_invariance"]["passed"]
        and ev_dev_full["cache_intact_all"]
        and ev_nondeg["cache_intact_all"]
        and ev_eng8["cache_intact_all"]
        and anti_shortcut["cache_intact_all"]
    )

    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("eval_public", "PASS" if hard_controls_ok else "FAIL_CONTROLS", mock=mock, wall_s=elapsed),
        "evaluated_checkpoint_lora_sha256": ckpt["lora_sha256"],
        "hard_controls_and_invariance_ok": hard_controls_ok,
        "dev_gate64_full": ev_dev_full,
        "dev_gate64_power_68": ev_dev_pow,
        "dev_gate64_null_68": ev_dev_null,
        "b2_nondeg64_full": ev_nondeg,
        "eng_8_regression_stress": ev_eng8,
        "anti_shortcut_and_equivariance": anti_shortcut,
    }
    write_json_lf(out_dir / "eval_public_receipt.json", receipt)
    _log(
        f"[S22A eval_public] END status={receipt['status']} "
        f"dev_B2_comp={ev_dev_full['B2']['comp_strict_roots']}/{ev_dev_full['B2']['n_roots']} "
        f"nondeg64={ev_nondeg['strict_roots_both_queries']}/{ev_nondeg['n_roots']} "
        f"elapsed={elapsed:.1f}s"
    )
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# CLI Argument Parser & Entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="stage22a_runner",
        description="Stage 22A B-Struct 100% Teacher-Forcing Curriculum & Diagnostics Runner",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)
    default_out = Path(__file__).resolve().parent / "results"

    p_pre = sub.add_parser("preflight", help="CPU-only preflight audit -> stage22a_cpu_preflight.json")
    p_pre.add_argument("--out-dir", type=Path, default=default_out)
    p_pre.add_argument("--mock", action="store_true")

    for name, hlp in (
        ("smoke", "L4 BF16 (or CPU --mock) structural, TF telemetry, parity & native bypass smoke test"),
        ("run_a_s1", "Mandatory A-S1 5-task warmup (160 steps) -> checkpoints/a_s1_final.pt"),
        ("run_a_d0r", "Mandatory A-D0R 16-root recovery diagnostic from A-S1 (256 steps, structured stop codes)"),
        ("run_a_s2", "Mandatory A-S2 4-flow balanced training resuming from A-S1 (NEVER A-D0R, 256 steps)"),
    ):
        sp = sub.add_parser(name, help=hlp)
        sp.add_argument("--out-dir", type=Path, default=default_out)
        sp.add_argument("--device", type=str, default="cuda")
        sp.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
        sp.add_argument("--mock", action="store_true")

    p_ev = sub.add_parser("eval_public", help="Evaluate public dev_gate64, B2_NONDEG64, ENG-8 & anti-shortcut suite")
    p_ev.add_argument("--out-dir", type=Path, default=default_out)
    p_ev.add_argument("--device", type=str, default="cuda")
    p_ev.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
    p_ev.add_argument("--mock", action="store_true")
    p_ev.add_argument("--checkpoint", type=Path, default=None)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    cmd = args.cmd
    if cmd == "preflight":
        cmd_preflight(out_dir=args.out_dir, mock=bool(args.mock))
        return 0
    if cmd == "smoke":
        cmd_smoke(out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
        return 0
    if cmd == "run_a_s1":
        cmd_run_a_s1(out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
        return 0
    if cmd == "run_a_d0r":
        cmd_run_a_d0r(out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
        return 0
    if cmd == "run_a_s2":
        cmd_run_a_s2(out_dir=args.out_dir, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
        return 0
    if cmd == "eval_public":
        cmd_eval_public(
            out_dir=args.out_dir,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            checkpoint_path=args.checkpoint,
        )
        return 0
    raise ValueError(f"Unknown command: {cmd!r}")


if __name__ == "__main__":
    raise SystemExit(main())
