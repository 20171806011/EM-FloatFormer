"""Stage 22 Round-2 Unified Same-Card Host Runner (`r2_host_runner.py`).

Supports `--codec {table_352, space_alpha_bijective_63, dense_offset_digit_131}` via
`compact_signal_serializer_context` (no-op for `table_352`), reusing `stage22_host_1a`
pools, step orders, LoRA seeds, and locked 100% Teacher-Forcing config bit-identically.

Subcommands:
- `smoke`: 2 discarded 100% TF steps, 5-frame fork-vs-uncached parity, bypass == 0.0.
- `run_a_s1`: 5-task atomic + addressing warmup (`160` steps real / `5` mock) -> `checkpoints/a_s1_final.pt`.
- `run_a_d0r`: 16-root recovery diagnostic (`--total-steps 256` or `512` real; `4` or `8` mock),
  saving `a_d0r_step256.pt` (or mock milestone) & `a_d0r_final.pt`, and supporting clean
  `--resume-from-ckpt` (`256 -> 512`) with optimizer, LR schedule, step cursor, and RNG restored
  plus explicit continuation provenance.
- `run_a_s2`: 4-flow balanced compositional training (`256` engineering ckpt / `512` fixed ceiling),
  strictly resuming from matching-codec `a_s1_final.pt` (NEVER `a_d0r` — fail-closed guard!).
- `eval_public`: full `dev_gate64`, `CF64`, `B2_NONDEG64`, `ENG-8`, `POWER_68`, `NULL_68`,
  `matched_signal_shuffle`, `alias_equivariance`, `option_remap_equivariance`, and `bypass == 0.0`.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import gc
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import platform
import sys
import time
from typing import Any, Sequence

import numpy as np
import torch

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_r2"

from research.stage20_rcg_rnd.data_s20 import (
    audit_spacing_supports,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20HostBundle,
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
from research.stage22_host_1a import (
    S22A_D0R_DIAG_STEP,
    S22A_D0R_PASS_THRESH,
    S22A_D0R_TOTAL_STEPS,
    S22A_DOMAIN_PREFIX,
    S22A_GLOBAL_TORCH_SEED,
    S22A_HOST_REPO,
    S22A_HOST_REV,
    S22A_INIT_SEEDS,
    S22A_S1_PAIRS_PER_STEP,
    S22A_S2_TOTAL_STEPS,
)
from research.stage22_host_1a.data_s22a import (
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
from research.stage22_host_1a.stage22a_runner import (
    MOCK_S22A_SCHEDULE,
    REAL_S22A_SCHEDULE,
)
from research.stage22_host_1a.train_eval_s22a import (
    S22ATrainConfig,
    classify_a_d0r_stop_status,
    create_s22a_optimizer,
    evaluate_s22a_b2_nondeg64,
    evaluate_s22a_eng8_regression,
    evaluate_s22a_main_panels,
    run_s22a_anti_shortcut_and_equivariance_audit,
    run_s22a_tf_train_step,
    s22a_lr_schedule,
)
from research.stage22_host_1a_compact.compact_codec_s22c import (
    CompactCodecBundle,
    verify_compact_tokenizer_contract,
)

from . import (
    S22R2_A_S2_ENGINEERING_CKPT_STEP,
    S22R2_A_S2_FIXED_CEILING_STEP,
    S22R2_CODEC_EXPECTED_TOKENS,
    S22R2_SPEC_ID,
    S22R2_SUPPORTED_CODECS,
)
from .codec_utils import (
    enforce_compact_token_len_flag,
    load_optional_compact_codec,
    r2_signal_serializer_context,
    render_signal_text_for_codec,
    resolve_device_and_dtype,
    validate_codec_name,
    write_json_lf,
)


def _log(msg: str) -> None:
    print(msg, flush=True)


def _schedule_for(mock: bool) -> Any:
    return MOCK_S22A_SCHEDULE if mock else REAL_S22A_SCHEDULE


def _seed_everything() -> None:
    torch.manual_seed(S22A_GLOBAL_TORCH_SEED)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(S22A_GLOBAL_TORCH_SEED)


def _cleanup_mem() -> None:
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()


def _atomic_torch_save(payload: dict[str, Any], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    torch.save(payload, tmp)
    os.replace(tmp, path)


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


def _collect_env(bundle: S20HostBundle, *, codec_name: str, mock: bool) -> dict[str, Any]:
    def _pkg(name: str) -> str | None:
        try:
            return importlib.metadata.version(name)
        except Exception:
            return None

    gpu_name = None
    vram_gb = 0.0
    if bundle.device.type == "cuda" and torch.cuda.is_available():
        gpu_name = torch.cuda.get_device_name(0)
        vram_gb = round(float(torch.cuda.get_device_properties(0).total_memory) / (1024**3), 3)

    return {
        "spec_id": S22R2_SPEC_ID,
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "codec_name": codec_name,
        "expected_signal_tokens": int(S22R2_CODEC_EXPECTED_TOKENS[codec_name]),
        "python_version": platform.python_version(),
        "torch_version": torch.__version__,
        "numpy_version": np.__version__,
        "transformers_version": _pkg("transformers"),
        "host_repo": bundle.repo_id,
        "host_revision": bundle.revision,
        "device": str(bundle.device),
        "dtype": str(bundle.dtype),
        "allow_tf32_matmul": bool(torch.backends.cuda.matmul.allow_tf32) if torch.cuda.is_available() else False,
        "allow_tf32_cudnn": bool(torch.backends.cudnn.allow_tf32) if torch.cuda.is_available() else False,
        "is_mock": bool(mock),
        "gpu_name": gpu_name,
        "vram_total_gb": vram_gb,
    }


def _receipt_base(stage: str, status: str, *, codec_name: str, mock: bool, wall_s: float) -> dict[str, Any]:
    return {
        "spec_id": S22R2_SPEC_ID,
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "codec_name": codec_name,
        "expected_signal_tokens": int(S22R2_CODEC_EXPECTED_TOKENS[codec_name]),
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


def _summarize_exposures(
    exposure_counts: Counter[str],
    root_to_flow: dict[str, str],
) -> dict[str, Any]:
    by_flow: dict[str, list[int]] = defaultdict(list)
    for rid, cnt in exposure_counts.items():
        by_flow[root_to_flow.get(rid, "unknown")].append(int(cnt))
    flow_stats: dict[str, Any] = {}
    for fl, vals in sorted(by_flow.items()):
        flow_stats[fl] = {
            "unique_roots": len(vals),
            "min_exposures": min(vals) if vals else 0,
            "max_exposures": max(vals) if vals else 0,
            "total_pair_exposures": sum(vals),
        }
    total_pairs = int(sum(exposure_counts.values()))
    return {
        "unique_roots_seen": len(exposure_counts),
        "total_pair_exposures": total_pairs,
        "total_view_exposures": 2 * total_pairs,
        "by_flow": flow_stats,
    }


def read_r2_receipt_checked(
    path: Path,
    *,
    expect_codec: str,
    expect_mock: bool,
) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required upstream Stage 22 R2 receipt: {path.name}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("spec_id") != S22R2_SPEC_ID:
        raise RuntimeError(f"Invalid or mismatched spec_id in {path.name}: {data.get('spec_id')!r}")
    if data.get("codec_name") != expect_codec:
        raise RuntimeError(
            f"Codec isolation violation in {path.name}: receipt={data.get('codec_name')!r} vs {expect_codec!r}"
        )
    if bool(data.get("is_mock")) != bool(expect_mock):
        raise RuntimeError(
            f"Mock/Real isolation violation in {path.name}: receipt={data.get('is_mock')} vs {expect_mock}"
        )
    return data


def save_verified_r2_checkpoint(
    path: Path,
    *,
    model: torch.nn.Module,
    stage: str,
    codec_name: str,
    step: int,
    total_steps: int,
    is_mock: bool,
    init_seed: int,
    optimizer: torch.optim.Optimizer | None = None,
    history: Sequence[dict[str, Any]] = (),
    checks: dict[str, Any] | None = None,
    source_checkpoint_sha256: str | None = None,
    parent_checkpoint_sha256: str | None = None,
    exposure_counts: Counter[str] | None = None,
    total_signal_tokens_processed: int = 0,
    continuation_provenance: dict[str, Any] | None = None,
) -> str:
    snap = snapshot_s20_lora_weights(model)
    sha = hash_lora_snapshot(snap)
    cuda_rng = torch.cuda.get_rng_state_all() if torch.cuda.is_available() else None
    payload: dict[str, Any] = {
        "spec_id": S22R2_SPEC_ID,
        "domain_prefix": S22A_DOMAIN_PREFIX,
        "codec_name": codec_name,
        "expected_signal_tokens": int(S22R2_CODEC_EXPECTED_TOKENS[codec_name]),
        "stage": str(stage),
        "step": int(step),
        "total_steps": int(total_steps),
        "is_mock": bool(is_mock),
        "init_seed": int(init_seed),
        "lora_state": snap,
        "lora_sha256": sha,
        "source_checkpoint_sha256": source_checkpoint_sha256,
        "parent_checkpoint_sha256": parent_checkpoint_sha256,
        "optimizer_state": optimizer.state_dict() if optimizer is not None else None,
        "torch_rng_state": torch.get_rng_state().clone(),
        "cuda_rng_state": [s.clone() for s in cuda_rng] if cuda_rng is not None else None,
        "history": list(history),
        "checks": dict(checks) if checks is not None else {},
        "exposure_counts": dict(exposure_counts) if exposure_counts is not None else {},
        "total_signal_tokens_processed": int(total_signal_tokens_processed),
        "continuation_provenance": dict(continuation_provenance) if continuation_provenance is not None else None,
    }
    _atomic_torch_save(payload, path)
    return sha


def load_verified_r2_checkpoint(
    path: Path,
    *,
    expected_stage: str,
    expected_codec: str,
    expect_mock: bool,
    forbid_stage: str | None = None,
) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required Stage 22 R2 checkpoint: {path.name}")
    ckpt = torch.load(path, map_location="cpu", weights_only=False)
    if not isinstance(ckpt, dict):
        raise RuntimeError(f"Corrupt checkpoint {path.name}")
    stage = ckpt.get("stage")
    if forbid_stage is not None and stage == forbid_stage:
        raise RuntimeError(
            f"A-D0R ISOLATION GUARD VIOLATION on {path.name}: stage={stage!r} is strictly forbidden here "
            f"(expected {expected_stage!r})"
        )
    if stage != expected_stage:
        raise RuntimeError(
            f"Checkpoint stage guard triggered on {path.name}: expected {expected_stage!r}, got {stage!r}"
        )
    ckpt_codec = ckpt.get("codec_name")
    if ckpt_codec is not None and str(ckpt_codec) != str(expected_codec):
        raise RuntimeError(
            f"Checkpoint codec guard triggered on {path.name}: expected {expected_codec!r}, got {ckpt_codec!r}"
        )
    if ckpt_codec is None and expected_codec != "table_352":
        raise RuntimeError(
            f"Checkpoint {path.name} missing codec_name metadata; refusing to load under {expected_codec!r}"
        )
    if bool(ckpt.get("is_mock")) != bool(expect_mock):
        raise RuntimeError(f"Checkpoint mock/real mismatch in {path.name}")
    lora_state = ckpt.get("lora_state")
    if not isinstance(lora_state, dict) or hash_lora_snapshot(lora_state) != ckpt.get("lora_sha256"):
        raise RuntimeError(f"Checkpoint SHA-256 verification failed for {path.name}")
    return ckpt


# ---------------------------------------------------------------------------
# Subcommand 1: `smoke`
# ---------------------------------------------------------------------------

def cmd_smoke(
    *,
    out_dir: Path,
    codec_name: str = "table_352",
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
) -> dict[str, Any]:
    """Run same-card smoke check (spacing, tokenizer, 2 TF steps, 5-frame parity, bypass == 0.0)."""
    t0 = time.monotonic()
    validate_codec_name(codec_name)
    eff_device, eff_dtype = resolve_device_and_dtype(device, dtype_str, mock=mock)
    _log(f"[S22-R2 smoke] START codec={codec_name} device={eff_device} dtype={eff_dtype} mock={mock}")
    _seed_everything()
    out_dir.mkdir(parents=True, exist_ok=True)

    spacing_audit = audit_spacing_supports()
    bundle = load_s20_host_bundle(device=eff_device, dtype_str=eff_dtype, mock=mock)
    codec_bundle = load_optional_compact_codec(codec_name, tokenizer=bundle.tokenizer, mock=mock)

    if codec_name == "table_352":
        tok_audit = verify_tokenizer_s20_contract(bundle.tokenizer, expect_qwen_352=(not mock))
    else:
        assert codec_bundle is not None
        tok_audit = verify_compact_tokenizer_contract(bundle.tokenizer, codec_bundle, expect_real_qwen=(not mock))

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

    tf_cfg = S22ATrainConfig(warmup_steps=2)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)
    step_logs: list[dict[str, Any]] = []
    parity_records: list[dict[str, Any]] = []
    ser_stats: dict[str, int] = {}
    enforce_len = enforce_compact_token_len_flag(codec_name, mock=mock)

    with r2_signal_serializer_context(
        codec_name, codec_bundle=codec_bundle, tokenizer=bundle.tokenizer, mock=mock, stats=ser_stats
    ):
        for st_i in (1, 2):
            rec = run_s22a_tf_train_step(
                bundle, smoke_batch, optimizer=opt, cfg=tf_cfg, step_1based=st_i, total_steps=2, eos_id=eos_id
            )
            step_logs.append(rec)

        tol = 0.25 if bundle.dtype == torch.bfloat16 else 1e-4
        for pr in smoke_batch:
            st_raw = extract_s20_operator_state(pr.page_a, mode="full")
            st_c, _, _ = canonicalize_state_and_aliases(st_raw)
            sig_txt = render_signal_text_for_codec(st_c, codec_name=codec_name, codec_bundle=codec_bundle)
            p_ids, sig_ids, s_ids = render_s20_chat_segments(
                bundle.tokenizer, user_suffix=pr.query_a.user_suffix, signal_text=sig_txt
            )
            assert sig_ids is not None
            if enforce_len and len(sig_ids) != S22R2_CODEC_EXPECTED_TOKENS[codec_name]:
                raise RuntimeError(
                    f"smoke signal token len {len(sig_ids)} != expected {S22R2_CODEC_EXPECTED_TOKENS[codec_name]}"
                )
            pres = verify_fork_vs_uncached_parity_s20(
                bundle.model,
                bundle.tokenizer,
                prefix_ids=p_ids,
                signal_embeds=None,
                signal_text_ids=sig_ids,
                query=pr.query_a,
                suffix_ids=s_ids,
                device=bundle.device,
                dtype=bundle.dtype,
                gate_mode="prefix_latched",
                max_logit_tol=tol,
            )
            if not pres["passed"]:
                raise RuntimeError(f"smoke fork parity failed on {pr.query_a.task_type}: {pres}")
            parity_records.append(
                {
                    "task_type": pr.query_a.task_type,
                    "signal_tokens": len(sig_ids),
                    "prompt_tokens": len(p_ids) + len(sig_ids) + len(s_ids),
                    "result": pres,
                }
            )

    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    if not bypass_after["passed"]:
        raise RuntimeError(f"smoke deceptive bypass failed: {bypass_after}")
    frozen_after = _base_frozen_weights_sha256(bundle.model)
    if frozen_before != frozen_after:
        raise RuntimeError("smoke frozen base weights mutated!")
    if codec_name != "table_352" and ser_stats.get("encode_calls", 0) <= 0:
        raise RuntimeError(f"Compact serializer never invoked in smoke: {ser_stats}")

    reset_s20_lora_weights(bundle.model, init_seed=S22A_INIT_SEEDS["smoke"])
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("smoke", "PASS", codec_name=codec_name, mock=mock, wall_s=elapsed),
        "env": _collect_env(bundle, codec_name=codec_name, mock=mock),
        "spacing_audit_passed": bool(spacing_audit["passed"]),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "tokenizer_audit": tok_audit,
        "lora_audit": lora_audit,
        "serializer_stats": ser_stats,
        "smoke_2step_telemetry": step_logs,
        "parity_5frames_after_2steps": parity_records,
        "deceptive_text_bypass": bypass_after,
        "frozen_weights_unchanged": True,
    }
    write_json_lf(out_dir / "smoke_receipt.json", receipt)
    _log(f"[S22-R2 smoke] PASS codec={codec_name} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 2: `run_a_s1`
# ---------------------------------------------------------------------------

def cmd_run_a_s1(
    *,
    out_dir: Path,
    codec_name: str = "table_352",
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
) -> dict[str, Any]:
    """Run matched `A-S1` warmup (`160` steps real / `5` mock) -> `checkpoints/a_s1_final.pt`."""
    t0 = time.monotonic()
    validate_codec_name(codec_name)
    eff_device, eff_dtype = resolve_device_and_dtype(device, dtype_str, mock=mock)
    _log(f"[S22-R2 run_a_s1] START codec={codec_name} device={eff_device} dtype={eff_dtype} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)

    sm_rec = read_r2_receipt_checked(out_dir / "smoke_receipt.json", expect_codec=codec_name, expect_mock=mock)
    if sm_rec.get("status") != "PASS":
        raise RuntimeError("run_a_s1 blocked: upstream smoke_receipt is not PASS")

    bundle = load_s20_host_bundle(device=eff_device, dtype_str=eff_dtype, mock=mock)
    codec_bundle = load_optional_compact_codec(codec_name, tokenizer=bundle.tokenizer, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s1"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    s1_fit = build_s22a_s1_pools("a_s1_fit", n_per_task=sched.s1_roots_per_task, verify_oracles=True)
    s1_cov = audit_s22a_s1_coverage(s1_fit)
    s1_batches = build_s22a_s1_step_batches(
        s1_fit, split="a_s1_fit", epochs=sched.s1_epochs, pairs_per_step=S22A_S1_PAIRS_PER_STEP
    )
    assert len(s1_batches) == sched.s1_total_steps

    root_to_flow = {pr.root_id: pr.flow_name for task_list in s1_fit.values() for pr in task_list}
    tf_cfg = S22ATrainConfig(warmup_steps=sched.warmup_steps)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)
    view_cache: dict[str, Any] = {}
    history: list[dict[str, Any]] = []
    exposure_counts: Counter[str] = Counter()
    total_sig_tokens = 0
    ser_stats: dict[str, int] = {}

    with r2_signal_serializer_context(
        codec_name, codec_bundle=codec_bundle, tokenizer=bundle.tokenizer, mock=mock, stats=ser_stats
    ):
        for step_idx, batch in enumerate(s1_batches, start=1):
            rec = run_s22a_tf_train_step(
                bundle,
                batch,
                optimizer=opt,
                cfg=tf_cfg,
                step_1based=step_idx,
                total_steps=sched.s1_total_steps,
                eos_id=eos_id,
                view_cache=view_cache,
            )
            history.append(rec)
            for pr in batch:
                exposure_counts[pr.root_id] += 1
                va, vb = view_cache[pr.root_id]
                total_sig_tokens += len(va.sig_ids) + len(vb.sig_ids)
            _log(
                f"[S22-R2 A-S1:{codec_name}] step={step_idx}/{sched.s1_total_steps} lr={rec['lr']:.2e} "
                f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} elapsed={time.monotonic() - t0:.1f}s"
            )

        ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
        s1_sha = save_verified_r2_checkpoint(
            ckpt_path,
            model=bundle.model,
            stage="a_s1",
            codec_name=codec_name,
            step=sched.s1_total_steps,
            total_steps=sched.s1_total_steps,
            is_mock=mock,
            init_seed=S22A_INIT_SEEDS["a_s1"],
            optimizer=opt,
            history=history,
            exposure_counts=exposure_counts,
            total_signal_tokens_processed=total_sig_tokens,
        )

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
        **_receipt_base("run_a_s1", "PASS" if passed else "FAIL", codec_name=codec_name, mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "total_steps": int(sched.s1_total_steps),
        "checkpoint_relpath": "checkpoints/a_s1_final.pt",
        "checkpoint_lora_sha256": s1_sha,
        "serializer_stats": ser_stats,
        "per_sample_exposure_counts": dict(sorted(exposure_counts.items())),
        "exposure_summary": _summarize_exposures(exposure_counts, root_to_flow),
        "total_signal_tokens_processed": int(total_sig_tokens),
        "s1_coverage": s1_cov,
        "val_anti_shortcut_audit": val_audit,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_s1_receipt.json", receipt)
    _log(f"[S22-R2 run_a_s1] END codec={codec_name} status={receipt['status']} ckpt_sha={s1_sha[:12]} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 3: `run_a_d0r` (256 or 512 Steps + Clean 256 -> 512 Continuation)
# ---------------------------------------------------------------------------

def cmd_run_a_d0r(
    *,
    out_dir: Path,
    codec_name: str = "table_352",
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
    total_steps: int | None = None,
    save_checkpoints: bool = True,
    resume_from_ckpt: Path | None = None,
) -> dict[str, Any]:
    """Run `A-D0R` recovery diagnostic (`256` or `512` real; `4` or `8` mock), saving checkpoints & supporting resume."""
    t0 = time.monotonic()
    validate_codec_name(codec_name)
    eff_device, eff_dtype = resolve_device_and_dtype(device, dtype_str, mock=mock)
    sched = _schedule_for(mock)
    eff_total_steps = int(total_steps) if total_steps is not None else int(sched.d0r_total_steps)
    if (not mock) and eff_total_steps not in (256, 512):
        raise ValueError(f"Real A-D0R --total-steps must be 256 or 512, got {eff_total_steps}")
    if eff_total_steps < 1:
        raise ValueError(f"total_steps must be >= 1, got {eff_total_steps}")

    _log(
        f"[S22-R2 run_a_d0r] START codec={codec_name} total_steps={eff_total_steps} "
        f"resume={resume_from_ckpt.name if resume_from_ckpt else None} mock={mock}"
    )
    _seed_everything()

    s1_rec = read_r2_receipt_checked(out_dir / "a_s1_receipt.json", expect_codec=codec_name, expect_mock=mock)
    if s1_rec.get("status") != "PASS":
        raise RuntimeError("run_a_d0r blocked: upstream a_s1_receipt is not PASS")

    s1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt = load_verified_r2_checkpoint(
        s1_ckpt_path, expected_stage="a_s1", expected_codec=codec_name, expect_mock=mock
    )

    bundle = load_s20_host_bundle(device=eff_device, dtype_str=eff_dtype, mock=mock)
    codec_bundle = load_optional_compact_codec(codec_name, tokenizer=bundle.tokenizer, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_d0r"])
    load_s20_lora_weights(bundle.model, s1_ckpt["lora_state"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    d0r_man = build_s22a_d0r_manifest("a_d0r_fit", n_roots=sched.d0r_roots_per_panel, verify_oracles=True)
    d0r_batches = build_s22a_four_flow_step_batches(
        d0r_man["train_pools"], split="a_d0r_fit", stage_tag="D0R", total_steps=eff_total_steps
    )
    eval_p = d0r_man["eval_panels"]
    root_to_flow = {pr.root_id: pr.flow_name for fl_list in d0r_man["train_pools"].values() for pr in fl_list}

    tf_cfg = S22ATrainConfig(warmup_steps=sched.warmup_steps)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)

    start_step = 1
    history: list[dict[str, Any]] = []
    checks: dict[str, Any] = {}
    exposure_counts: Counter[str] = Counter()
    total_sig_tokens = 0
    parent_d0r_sha: str | None = None
    continuation_provenance: dict[str, Any] = {
        "is_continuation": False,
        "resumed_from_ckpt_name": None,
        "resumed_from_step": 0,
        "resumed_from_total_steps_original": None,
        "resumed_from_lora_sha256": None,
        "optimizer_state_restored": False,
        "rng_state_restored": False,
        "lr_schedule_mode": "fresh_from_a_s1",
        "lr_schedule_total_steps_new": eff_total_steps,
    }

    if resume_from_ckpt is not None:
        res_ckpt = load_verified_r2_checkpoint(
            resume_from_ckpt, expected_stage="a_d0r", expected_codec=codec_name, expect_mock=mock
        )
        res_step = int(res_ckpt["step"])
        if res_step >= eff_total_steps:
            raise ValueError(
                f"Cannot resume A-D0R from step {res_step} to total_steps={eff_total_steps} (must be strictly larger)"
            )
        if res_ckpt.get("source_checkpoint_sha256") != s1_ckpt["lora_sha256"]:
            raise RuntimeError("A-D0R resume checkpoint source_checkpoint_sha256 does not match A-S1 checkpoint!")

        load_s20_lora_weights(bundle.model, res_ckpt["lora_state"])
        opt_restored = False
        if res_ckpt.get("optimizer_state") is not None:
            opt.load_state_dict(res_ckpt["optimizer_state"])
            opt_restored = True
        rng_restored = False
        if res_ckpt.get("torch_rng_state") is not None:
            torch.set_rng_state(res_ckpt["torch_rng_state"].cpu())
            rng_restored = True
        if torch.cuda.is_available() and res_ckpt.get("cuda_rng_state") is not None:
            torch.cuda.set_rng_state_all([s.cpu() for s in res_ckpt["cuda_rng_state"]])

        history = list(res_ckpt.get("history", []))
        checks = dict(res_ckpt.get("checks", {}))
        exposure_counts = Counter({k: int(v) for k, v in (res_ckpt.get("exposure_counts") or {}).items()})
        total_sig_tokens = int(res_ckpt.get("total_signal_tokens_processed", 0))
        parent_d0r_sha = str(res_ckpt["lora_sha256"])
        start_step = res_step + 1
        orig_total = int(res_ckpt["total_steps"])
        continuation_provenance = {
            "is_continuation": True,
            "resumed_from_ckpt_name": resume_from_ckpt.name,
            "resumed_from_step": res_step,
            "resumed_from_total_steps_original": orig_total,
            "resumed_from_lora_sha256": parent_d0r_sha,
            "optimizer_state_restored": opt_restored,
            "rng_state_restored": rng_restored,
            "lr_schedule_mode": (
                "exact_resume_same_total_steps"
                if orig_total == eff_total_steps
                else "extended_schedule_from_shorter_run"
            ),
            "lr_schedule_total_steps_new": eff_total_steps,
            "lr_at_prev_step": float(history[-1]["lr"]) if history else None,
            "lr_at_first_resumed_step": float(
                s22a_lr_schedule(start_step, eff_total_steps, warmup_steps=tf_cfg.warmup_steps)
            ),
        }
        _log(
            f"[S22-R2 run_a_d0r] RESUMED {resume_from_ckpt.name} step={res_step}->{eff_total_steps} "
            f"opt_restored={opt_restored} rng_restored={rng_restored}"
        )

    # Determine eval steps & milestone checkpoint steps
    if mock:
        eval_steps = {s for s in (2, 4, eff_total_steps) if start_step <= s <= eff_total_steps}
        ckpt_milestone_steps = {s for s in (4, eff_total_steps) if start_step <= s <= eff_total_steps}
    else:
        eval_steps = {s for s in (S22A_D0R_DIAG_STEP, 256, eff_total_steps) if start_step <= s <= eff_total_steps}
        ckpt_milestone_steps = {s for s in (256, eff_total_steps) if start_step <= s <= eff_total_steps}

    view_cache: dict[str, Any] = {}
    ser_stats: dict[str, int] = {}
    saved_ckpts: dict[str, str] = {}
    total_nonfinite = sum(int(h.get("nonfinite_grad_count", 0)) for h in history)
    any_nonfinite_loss = any(not math.isfinite(float(h.get("loss", 0.0))) for h in history)
    max_grad_seen = max((float(h.get("grad_norm_preclip", 0.0)) for h in history), default=0.0)
    ckpt_dir = out_dir / "checkpoints"

    with r2_signal_serializer_context(
        codec_name, codec_bundle=codec_bundle, tokenizer=bundle.tokenizer, mock=mock, stats=ser_stats
    ):
        for step_idx in range(start_step, eff_total_steps + 1):
            batch = d0r_batches[step_idx - 1]
            rec = run_s22a_tf_train_step(
                bundle,
                batch,
                optimizer=opt,
                cfg=tf_cfg,
                step_1based=step_idx,
                total_steps=eff_total_steps,
                eos_id=eos_id,
                view_cache=view_cache,
            )
            history.append(rec)
            total_nonfinite += int(rec["nonfinite_grad_count"])
            if not math.isfinite(rec["loss"]):
                any_nonfinite_loss = True
            max_grad_seen = max(max_grad_seen, float(rec["grad_norm_preclip"]))
            for pr in batch:
                exposure_counts[pr.root_id] += 1
                va, vb = view_cache[pr.root_id]
                total_sig_tokens += len(va.sig_ids) + len(vb.sig_ids)

            _log(
                f"[S22-R2 A-D0R:{codec_name}] step={step_idx}/{eff_total_steps} lr={rec['lr']:.2e} "
                f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} elapsed={time.monotonic() - t0:.1f}s"
            )

            if step_idx in eval_steps:
                ev = evaluate_s22a_main_panels(
                    bundle,
                    b1_roots=eval_p["B1"],
                    ab_roots=eval_p["B_ABST"],
                    b2_roots=eval_p["B2"],
                    gate_mode="prefix_latched",
                    mode="full",
                    include_cf64=False,
                    include_field_diag=True,
                    progress_label=f"r2_{codec_name}_a_d0r_step{step_idx}",
                )
                checks[str(step_idx)] = {
                    "is_diagnostic_only": (step_idx != eff_total_steps),
                    "B1": ev["B1"],
                    "B_ABST": ev["B_ABST"],
                    "B2": ev["B2"],
                    "joint_root": ev["joint_root64"],
                    "b2_comp_field_diagnostics_only": ev["b2_comp_field_diagnostics_only"],
                    "cache_intact_all": ev["cache_intact_all"],
                }

            if save_checkpoints and step_idx in ckpt_milestone_steps:
                m_path = ckpt_dir / f"a_d0r_step{step_idx}.pt"
                m_sha = save_verified_r2_checkpoint(
                    m_path,
                    model=bundle.model,
                    stage="a_d0r",
                    codec_name=codec_name,
                    step=step_idx,
                    total_steps=eff_total_steps,
                    is_mock=mock,
                    init_seed=S22A_INIT_SEEDS["a_d0r"],
                    optimizer=opt,
                    history=history,
                    checks=checks,
                    source_checkpoint_sha256=s1_ckpt["lora_sha256"],
                    parent_checkpoint_sha256=parent_d0r_sha,
                    exposure_counts=exposure_counts,
                    total_signal_tokens_processed=total_sig_tokens,
                    continuation_provenance=continuation_provenance,
                )
                saved_ckpts[f"checkpoints/a_d0r_step{step_idx}.pt"] = m_sha

    if save_checkpoints:
        final_d0r_sha = save_verified_r2_checkpoint(
            ckpt_dir / "a_d0r_final.pt",
            model=bundle.model,
            stage="a_d0r",
            codec_name=codec_name,
            step=eff_total_steps,
            total_steps=eff_total_steps,
            is_mock=mock,
            init_seed=S22A_INIT_SEEDS["a_d0r"],
            optimizer=opt,
            history=history,
            checks=checks,
            source_checkpoint_sha256=s1_ckpt["lora_sha256"],
            parent_checkpoint_sha256=parent_d0r_sha,
            exposure_counts=exposure_counts,
            total_signal_tokens_processed=total_sig_tokens,
            continuation_provenance=continuation_provenance,
        )
        saved_ckpts["checkpoints/a_d0r_final.pt"] = final_d0r_sha

    final_ev = checks[str(eff_total_steps)]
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
        **_receipt_base("run_a_d0r", verdict["status"], codec_name=codec_name, mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "resumed_from_checkpoint": (
            resume_from_ckpt.name if resume_from_ckpt is not None else "checkpoints/a_s1_final.pt"
        ),
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "d0r_weights_migrated": False,
        "gate_step": eff_total_steps,
        "pass_threshold": int(sched.d0r_pass_thresh),
        "continuation_provenance": continuation_provenance,
        "saved_checkpoints": saved_ckpts,
        "serializer_stats": ser_stats,
        "per_sample_exposure_counts": dict(sorted(exposure_counts.items())),
        "exposure_summary": _summarize_exposures(exposure_counts, root_to_flow),
        "total_signal_tokens_processed": int(total_sig_tokens),
        "checks": checks,
        "verdict": verdict,
        "deceptive_text_bypass": bypass_after,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_d0r_receipt.json", receipt)
    _log(f"[S22-R2 run_a_d0r] END codec={codec_name} steps={eff_total_steps} status={verdict['status']} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 4: `run_a_s2` (Strictly From Matching-Codec A-S1, NEVER A-D0R!)
# ---------------------------------------------------------------------------

def cmd_run_a_s2(
    *,
    out_dir: Path,
    codec_name: str = "table_352",
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
    total_steps: int | None = None,
    init_ckpt: Path | None = None,
) -> dict[str, Any]:
    """Run `A-S2` (`256` engineering ckpt, `512` ceiling), strictly resuming from matching-codec `A-S1` (NEVER `A-D0R`)."""
    t0 = time.monotonic()
    validate_codec_name(codec_name)
    eff_device, eff_dtype = resolve_device_and_dtype(device, dtype_str, mock=mock)
    sched = _schedule_for(mock)
    eff_total_steps = int(total_steps) if total_steps is not None else int(sched.s2_total_steps)
    if eff_total_steps > S22R2_A_S2_FIXED_CEILING_STEP:
        raise ValueError(
            f"A-S2 total_steps={eff_total_steps} exceeds fixed ceiling {S22R2_A_S2_FIXED_CEILING_STEP}"
        )
    if (not mock) and eff_total_steps not in (S22R2_A_S2_ENGINEERING_CKPT_STEP, S22R2_A_S2_FIXED_CEILING_STEP):
        raise ValueError(
            f"Real A-S2 --total-steps must be {S22R2_A_S2_ENGINEERING_CKPT_STEP} or {S22R2_A_S2_FIXED_CEILING_STEP}, "
            f"got {eff_total_steps}"
        )

    _log(f"[S22-R2 run_a_s2] START codec={codec_name} total_steps={eff_total_steps} mock={mock}")
    _seed_everything()

    s1_rec = read_r2_receipt_checked(out_dir / "a_s1_receipt.json", expect_codec=codec_name, expect_mock=mock)
    d0r_rec = read_r2_receipt_checked(out_dir / "a_d0r_receipt.json", expect_codec=codec_name, expect_mock=mock)
    if s1_rec.get("status") != "PASS":
        raise RuntimeError("run_a_s2 blocked: upstream a_s1_receipt is not PASS")
    if d0r_rec.get("status") != "PASS":
        raise RuntimeError(
            f"run_a_s2 blocked: upstream a_d0r_receipt stopped with {d0r_rec.get('status')!r} "
            f"(reason={d0r_rec.get('verdict', {}).get('reason')})"
        )

    # STRICT A-D0R ISOLATION GUARD: must be verified matching-codec a_s1 checkpoint, NEVER a_d0r!
    s1_ckpt_path = init_ckpt if init_ckpt is not None else (out_dir / "checkpoints" / "a_s1_final.pt")
    s1_ckpt = load_verified_r2_checkpoint(
        s1_ckpt_path,
        expected_stage="a_s1",
        expected_codec=codec_name,
        expect_mock=mock,
        forbid_stage="a_d0r",
    )

    bundle = load_s20_host_bundle(device=eff_device, dtype_str=eff_dtype, mock=mock)
    codec_bundle = load_optional_compact_codec(codec_name, tokenizer=bundle.tokenizer, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s2"])
    load_s20_lora_weights(bundle.model, s1_ckpt["lora_state"])
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    s2_pools = build_s22a_s2_pools("a_s2_fit", n_per_flow=sched.s2_roots_per_flow, verify_oracles=True)
    s2_bal = audit_s22a_s2_balance(s2_pools)
    s2_batches = build_s22a_four_flow_step_batches(
        s2_pools, split="a_s2_fit", stage_tag="S2", total_steps=eff_total_steps, pairs_per_flow_per_step=2
    )
    assert len(s2_batches) == eff_total_steps
    root_to_flow = {pr.root_id: pr.flow_name for fl_list in s2_pools.values() for pr in fl_list}

    tf_cfg = S22ATrainConfig(warmup_steps=sched.warmup_steps)
    opt = create_s22a_optimizer(bundle.model, tf_cfg)
    view_cache: dict[str, Any] = {}
    history: list[dict[str, Any]] = []
    ckpt_shas: dict[str, str] = {}
    exposure_counts: Counter[str] = Counter()
    total_sig_tokens = 0
    ser_stats: dict[str, int] = {}

    if mock:
        eng_step = min(4, eff_total_steps)
        s2_ckpt_steps = tuple(sorted({max(1, eff_total_steps // 2), eng_step, eff_total_steps}))
    else:
        eng_step = S22R2_A_S2_ENGINEERING_CKPT_STEP
        s2_ckpt_steps = tuple(sorted({128, eng_step, eff_total_steps}))

    ckpt_dir = out_dir / "checkpoints"
    with r2_signal_serializer_context(
        codec_name, codec_bundle=codec_bundle, tokenizer=bundle.tokenizer, mock=mock, stats=ser_stats
    ):
        for step_idx in range(1, eff_total_steps + 1):
            batch = s2_batches[step_idx - 1]
            rec = run_s22a_tf_train_step(
                bundle,
                batch,
                optimizer=opt,
                cfg=tf_cfg,
                step_1based=step_idx,
                total_steps=eff_total_steps,
                eos_id=eos_id,
                view_cache=view_cache,
            )
            history.append(rec)
            for pr in batch:
                exposure_counts[pr.root_id] += 1
                va, vb = view_cache[pr.root_id]
                total_sig_tokens += len(va.sig_ids) + len(vb.sig_ids)
            _log(
                f"[S22-R2 A-S2:{codec_name}] step={step_idx}/{eff_total_steps} lr={rec['lr']:.2e} "
                f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} elapsed={time.monotonic() - t0:.1f}s"
            )
            if step_idx in s2_ckpt_steps:
                sha_s = save_verified_r2_checkpoint(
                    ckpt_dir / f"a_s2_step{step_idx}.pt",
                    model=bundle.model,
                    stage="a_s2",
                    codec_name=codec_name,
                    step=step_idx,
                    total_steps=eff_total_steps,
                    is_mock=mock,
                    init_seed=S22A_INIT_SEEDS["a_s2"],
                    optimizer=opt,
                    history=history,
                    source_checkpoint_sha256=s1_ckpt["lora_sha256"],
                    exposure_counts=exposure_counts,
                    total_signal_tokens_processed=total_sig_tokens,
                )
                ckpt_shas[str(step_idx)] = sha_s

    final_sha = save_verified_r2_checkpoint(
        ckpt_dir / "a_s2_final.pt",
        model=bundle.model,
        stage="a_s2",
        codec_name=codec_name,
        step=eff_total_steps,
        total_steps=eff_total_steps,
        is_mock=mock,
        init_seed=S22A_INIT_SEEDS["a_s2"],
        optimizer=opt,
        history=history,
        source_checkpoint_sha256=s1_ckpt["lora_sha256"],
        exposure_counts=exposure_counts,
        total_signal_tokens_processed=total_sig_tokens,
    )

    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("run_a_s2", "PASS" if bypass_after["passed"] else "FAIL", codec_name=codec_name, mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "resumed_from_checkpoint": s1_ckpt_path.name,
        "resumed_from_a_d0r": False,
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "engineering_checkpoint_step": int(eng_step),
        "fixed_ceiling_step": int(S22R2_A_S2_FIXED_CEILING_STEP),
        "total_steps": int(eff_total_steps),
        "checkpoint_relpath": "checkpoints/a_s2_final.pt",
        "checkpoint_lora_sha256": final_sha,
        "milestone_checkpoint_shas": ckpt_shas,
        "serializer_stats": ser_stats,
        "per_sample_exposure_counts": dict(sorted(exposure_counts.items())),
        "exposure_summary": _summarize_exposures(exposure_counts, root_to_flow),
        "total_signal_tokens_processed": int(total_sig_tokens),
        "s2_balance_audit": s2_bal,
        "deceptive_text_bypass": bypass_after,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_s2_receipt.json", receipt)
    _log(f"[S22-R2 run_a_s2] END codec={codec_name} status={receipt['status']} ckpt_sha={final_sha[:12]} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 5: `eval_public`
# ---------------------------------------------------------------------------

def cmd_eval_public(
    *,
    out_dir: Path,
    codec_name: str = "table_352",
    device: str | None = None,
    dtype_str: str | None = None,
    mock: bool = False,
    checkpoint_path: Path | None = None,
) -> dict[str, Any]:
    """Evaluate trained `A-S2` checkpoint on all public panels & anti-shortcut/equivariance audits."""
    t0 = time.monotonic()
    validate_codec_name(codec_name)
    eff_device, eff_dtype = resolve_device_and_dtype(device, dtype_str, mock=mock)
    _log(f"[S22-R2 eval_public] START codec={codec_name} device={eff_device} dtype={eff_dtype} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)

    ckpt_file = checkpoint_path if checkpoint_path is not None else (out_dir / "checkpoints" / "a_s2_final.pt")
    ckpt = load_verified_r2_checkpoint(
        ckpt_file,
        expected_stage="a_s2",
        expected_codec=codec_name,
        expect_mock=mock,
        forbid_stage="a_d0r",
    )

    bundle = load_s20_host_bundle(device=eff_device, dtype_str=eff_dtype, mock=mock)
    codec_bundle = load_optional_compact_codec(codec_name, tokenizer=bundle.tokenizer, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s2"])
    load_s20_lora_weights(bundle.model, ckpt["lora_state"])

    ser_stats: dict[str, int] = {}
    with r2_signal_serializer_context(
        codec_name, codec_bundle=codec_bundle, tokenizer=bundle.tokenizer, mock=mock, stats=ser_stats
    ):
        dev_g = build_s22a_dev_gate64("dev_gate64", n_roots=sched.dev_gate_n, verify_oracles=True)
        ev_dev_full = evaluate_s22a_main_panels(
            bundle,
            b1_roots=dev_g["B1"],
            ab_roots=dev_g["B_ABST"],
            b2_roots=dev_g["B2"],
            gate_mode="prefix_latched",
            mode="full",
            include_cf64=True,
            include_field_diag=True,
            progress_label=f"r2_{codec_name}_dev_gate64_full",
        )
        ev_dev_pow = evaluate_s22a_main_panels(
            bundle,
            b1_roots=dev_g["B1"],
            ab_roots=dev_g["B_ABST"],
            b2_roots=dev_g["B2"],
            gate_mode="prefix_latched",
            mode="power_68",
            include_cf64=False,
            include_field_diag=False,
            progress_label=f"r2_{codec_name}_dev_gate64_power68",
        )
        ev_dev_null = evaluate_s22a_main_panels(
            bundle,
            b1_roots=dev_g["B1"],
            ab_roots=dev_g["B_ABST"],
            b2_roots=dev_g["B2"],
            gate_mode="prefix_latched",
            mode="null_68",
            include_cf64=False,
            include_field_diag=False,
            progress_label=f"r2_{codec_name}_dev_gate64_null68",
        )

        nd_roots = build_s22a_b2_nondeg64_panel("b2_nondeg64", n_roots=sched.nondeg_n, verify_oracles=True)
        ev_nondeg = evaluate_s22a_b2_nondeg64(bundle, nd_roots, gate_mode="prefix_latched", mode="full")

        eng_roots = build_s22a_eng8_regression("eng_8_reg", n_roots=sched.eng_n, verify_oracles=True)
        ev_eng8 = evaluate_s22a_eng8_regression(bundle, eng_roots, gate_mode="prefix_latched", mode="full")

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
        and anti_shortcut["deceptive_text_bypass"]["max_abs_diff"] == 0.0
        and anti_shortcut["prefix_hash_invariance"]["passed"]
        and ev_dev_full["cache_intact_all"]
        and ev_nondeg["cache_intact_all"]
        and ev_eng8["cache_intact_all"]
        and anti_shortcut["cache_intact_all"]
    )

    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base(
            "eval_public",
            "PASS" if hard_controls_ok else "FAIL_CONTROLS",
            codec_name=codec_name,
            mock=mock,
            wall_s=elapsed,
        ),
        "evaluated_checkpoint_name": ckpt_file.name,
        "evaluated_checkpoint_lora_sha256": ckpt["lora_sha256"],
        "hard_controls_and_invariance_ok": hard_controls_ok,
        "serializer_stats": ser_stats,
        "dev_gate64_full": ev_dev_full,
        "dev_gate64_power_68": ev_dev_pow,
        "dev_gate64_null_68": ev_dev_null,
        "b2_nondeg64_full": ev_nondeg,
        "eng_8_regression_stress": ev_eng8,
        "anti_shortcut_and_equivariance": anti_shortcut,
    }
    write_json_lf(out_dir / "eval_public_receipt.json", receipt)
    _log(
        f"[S22-R2 eval_public] END codec={codec_name} status={receipt['status']} "
        f"dev_B2_comp={ev_dev_full['B2']['comp_strict_roots']}/{ev_dev_full['B2']['n_roots']} "
        f"nondeg64={ev_nondeg['strict_roots_both_queries']}/{ev_nondeg['n_roots']} elapsed={elapsed:.1f}s"
    )
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# CLI Argument Parser & Entrypoint
# ---------------------------------------------------------------------------

def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="r2_host_runner",
        description="Stage 22 Round-2 Unified Same-Card Host Runner (table_352 | compact63 | dense131).",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)
    default_out = Path(__file__).resolve().parent / "results"

    def _add_common(sp: argparse.ArgumentParser) -> None:
        sp.add_argument("--out-dir", type=Path, default=default_out)
        sp.add_argument("--codec", type=str, default="table_352", choices=S22R2_SUPPORTED_CODECS)
        sp.add_argument("--device", type=str, default=None)
        sp.add_argument("--dtype", type=str, default=None, choices=("bfloat16", "float32"))
        sp.add_argument("--mock", action="store_true")

    p_sm = sub.add_parser("smoke", help="2-step TF telemetry, 5-frame parity & bypass smoke check")
    _add_common(p_sm)

    p_s1 = sub.add_parser("run_a_s1", help="Matched A-S1 5-task warmup (160 steps) -> checkpoints/a_s1_final.pt")
    _add_common(p_s1)

    p_d0r = sub.add_parser("run_a_d0r", help="A-D0R 16-root recovery diagnostic (256 or 512 steps, resumable)")
    _add_common(p_d0r)
    p_d0r.add_argument("--total-steps", type=int, default=None, help="Total A-D0R steps (256 or 512 real; 4 or 8 mock)")
    p_d0r.add_argument(
        "--save-checkpoints",
        action="store_true",
        default=True,
        help="Save milestone & final A-D0R checkpoints (enabled by default)",
    )
    p_d0r.add_argument("--resume-from-ckpt", type=Path, default=None, help="Resume A-D0R from prior checkpoint (e.g. 256->512)")

    p_s2 = sub.add_parser("run_a_s2", help="A-S2 balanced training strictly from matching-codec A-S1 (NEVER A-D0R)")
    _add_common(p_s2)
    p_s2.add_argument("--total-steps", type=int, default=None, help="Total A-S2 steps (256 eng ckpt or 512 ceiling)")
    p_s2.add_argument("--init-ckpt", type=Path, default=None, help="Optional A-S1 init checkpoint path (A-D0R forbidden)")

    p_ev = sub.add_parser("eval_public", help="Evaluate trained A-S2 checkpoint on all public panels & audits")
    _add_common(p_ev)
    p_ev.add_argument("--checkpoint", type=Path, default=None, help="Optional A-S2 checkpoint path")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    cmd = args.cmd
    if cmd == "smoke":
        cmd_smoke(out_dir=args.out_dir, codec_name=args.codec, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
        return 0
    if cmd == "run_a_s1":
        cmd_run_a_s1(out_dir=args.out_dir, codec_name=args.codec, device=args.device, dtype_str=args.dtype, mock=bool(args.mock))
        return 0
    if cmd == "run_a_d0r":
        cmd_run_a_d0r(
            out_dir=args.out_dir,
            codec_name=args.codec,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            total_steps=args.total_steps,
            save_checkpoints=bool(args.save_checkpoints),
            resume_from_ckpt=args.resume_from_ckpt,
        )
        return 0
    if cmd == "run_a_s2":
        cmd_run_a_s2(
            out_dir=args.out_dir,
            codec_name=args.codec,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            total_steps=args.total_steps,
            init_ckpt=args.init_ckpt,
        )
        return 0
    if cmd == "eval_public":
        cmd_eval_public(
            out_dir=args.out_dir,
            codec_name=args.codec,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            checkpoint_path=args.checkpoint,
        )
        return 0
    raise ValueError(f"Unknown command: {cmd!r}")


if __name__ == "__main__":
    raise SystemExit(main())
