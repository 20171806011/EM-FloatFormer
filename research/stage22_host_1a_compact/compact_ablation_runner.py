"""Stage 22A Wave-2 Drop-In Certified Compact BPE Ablation Runner (`stage22_host_1a_compact`).

Strictly matched Round-2 GPU ablation driver implementing Astra 6.3 §4.2:
Reuses the EXACT same `EMFF_STAGE22_HOST_1A_V1` roots, step orders, LoRA init seeds,
`100% Teacher-Forcing` optimizer (`lr 2e-4 -> 2e-5`, warmup `16`, `max_grad_norm=1.0`,
`enable_thinking=False`), `A-S1` (`160` steps), `A-D0R` (`256` steps), `A-S2` (`256` steps),
`dev_gate64`, `CF64`, `B2_NONDEG64`, `ENG-8` regression stress set, and `matched_signal_shuffle`
as locked Round-1 `research/stage22_host_1a/`, swapping ONLY the signal-table serializer:
  - `render_s20_struct_table` (`352` tokens) ->
  - `space_alpha_bijective_63` (`63` tokens, default), OR
  - `dense_offset_digit_131` (`131` tokens, pure-numeric alternative).

CLI usage:
    python -B -m research.stage22_host_1a_compact.compact_ablation_runner preflight
    python -B -m research.stage22_host_1a_compact.compact_ablation_runner smoke --device cuda --dtype bfloat16
    python -B -m research.stage22_host_1a_compact.compact_ablation_runner run_a_s1 --device cuda --dtype bfloat16
    python -B -m research.stage22_host_1a_compact.compact_ablation_runner run_a_d0r --device cuda --dtype bfloat16
    python -B -m research.stage22_host_1a_compact.compact_ablation_runner run_a_s2 --device cuda --dtype bfloat16
    python -B -m research.stage22_host_1a_compact.compact_ablation_runner eval_public --device cuda --dtype bfloat16
"""
from __future__ import annotations

import argparse
import gc
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import platform
import tempfile
import time
from typing import Any, Sequence

import numpy as np
import torch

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
)
from research.stage22_host_1a import (
    S22A_D0R_TOTAL_STEPS,
    S22A_DOMAIN_PREFIX,
    S22A_GLOBAL_TORCH_SEED,
    S22A_HOST_REPO,
    S22A_HOST_REV,
    S22A_INIT_SEEDS,
    S22A_S1_PAIRS_PER_STEP,
    S22A_S2_TOTAL_STEPS,
)
from research.stage22_host_1a.compact_bpe_audit import load_real_qwen35_tokenizer
from research.stage22_host_1a.data_s22a import (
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
from research.stage22_host_1a.stage22a_runner import (
    MOCK_S22A_SCHEDULE,
    REAL_S22A_SCHEDULE,
    write_json_lf,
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
)

from . import (
    S22C_BASELINE_TABLE_TOKENS,
    S22C_CERTIFIED_CHAT_TEMPLATE_SHA256,
    S22C_CERTIFIED_TOKENIZER_JSON_SHA256,
    S22C_CODEC_EXPECTED_TOKENS,
    S22C_DEFAULT_CODEC,
    S22C_DOMAIN_PREFIX,
    S22C_MATCHED_BASELINE_SPEC_ID,
    S22C_SPEC_ID,
    S22C_SUPPORTED_CODECS,
)
from .compact_codec_s22c import (
    CompactCodecBundle,
    assert_state_roundtrip_and_encode,
    audit_compact_codec_across_all_datasets,
    compact_signal_serializer_context,
    load_certified_compact_codec,
    verify_compact_tokenizer_contract,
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


def preflight_filename_for_codec(codec_name: str) -> str:
    if codec_name == "space_alpha_bijective_63":
        return "compact63_cpu_preflight.json"
    if codec_name == "dense_offset_digit_131":
        return "compact131_cpu_preflight.json"
    raise ValueError(f"Unsupported compact codec: {codec_name!r}")


def _enforce_token_len_flag(codec_name: str, *, mock: bool) -> bool:
    """Enforce exact constant signal token length on every real run and on pure-digit 131-token mock runs."""
    return (not mock) or (codec_name == "dense_offset_digit_131")


def read_compact_json_checked(
    path: Path,
    *,
    expect_codec: str,
    expect_mock: bool | None = None,
) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required upstream Stage 22 Compact receipt: {path.name}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("spec_id") != S22C_SPEC_ID:
        raise RuntimeError(f"Invalid or mismatched spec_id in {path.name}: {data.get('spec_id')}")
    if data.get("codec_name") != expect_codec:
        raise RuntimeError(
            f"Codec isolation violation in {path.name}: receipt codec={data.get('codec_name')!r} vs {expect_codec!r}"
        )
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


def save_verified_compact_lora_checkpoint(
    path: Path,
    *,
    model: torch.nn.Module,
    stage: str,
    step: int,
    total_steps: int,
    is_mock: bool,
    init_seed: int,
    codec_bundle: CompactCodecBundle,
    optimizer: torch.optim.Optimizer | None = None,
    history: Sequence[dict[str, Any]] = (),
    source_checkpoint_sha256: str | None = None,
) -> str:
    snap = snapshot_s20_lora_weights(model)
    sha = hash_lora_snapshot(snap)
    payload: dict[str, Any] = {
        "spec_id": S22C_SPEC_ID,
        "matched_baseline_spec_id": S22C_MATCHED_BASELINE_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "codec_name": codec_bundle.name,
        "expected_signal_tokens": codec_bundle.expected_signal_tokens,
        "alphabet_sha256": codec_bundle.alphabet_sha256,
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


def load_verified_compact_lora_checkpoint(
    path: Path,
    *,
    expected_stage: str,
    expected_codec: str,
    expect_mock: bool,
) -> dict[str, Any]:
    if not path.is_file():
        raise FileNotFoundError(f"Missing required Stage 22 Compact checkpoint: {path.name}")
    ckpt = torch.load(path, map_location="cpu", weights_only=False)
    if not isinstance(ckpt, dict):
        raise RuntimeError(f"Corrupt checkpoint {path.name}")
    if ckpt.get("spec_id") != S22C_SPEC_ID:
        raise RuntimeError(f"Checkpoint spec_id mismatch in {path.name}: {ckpt.get('spec_id')!r}")
    if ckpt.get("codec_name") != expected_codec:
        raise RuntimeError(
            f"Checkpoint codec guard triggered on {path.name}: expected {expected_codec!r}, got {ckpt.get('codec_name')!r}"
        )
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


def _collect_env(bundle: S20HostBundle | None, *, mock: bool, codec_bundle: CompactCodecBundle) -> dict[str, Any]:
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
        "spec_id": S22C_SPEC_ID,
        "matched_baseline_spec_id": S22C_MATCHED_BASELINE_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "codec_name": codec_bundle.name,
        "expected_signal_tokens": codec_bundle.expected_signal_tokens,
        "baseline_signal_tokens": S22C_BASELINE_TABLE_TOKENS,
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


def _receipt_base(
    stage: str,
    status: str,
    *,
    codec_bundle: CompactCodecBundle,
    mock: bool,
    wall_s: float,
) -> dict[str, Any]:
    return {
        "spec_id": S22C_SPEC_ID,
        "matched_baseline_spec_id": S22C_MATCHED_BASELINE_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "codec_name": codec_bundle.name,
        "expected_signal_tokens": codec_bundle.expected_signal_tokens,
        "baseline_signal_tokens": S22C_BASELINE_TABLE_TOKENS,
        "signal_compression_ratio": codec_bundle.signal_compression_ratio,
        "alphabet_sha256": codec_bundle.alphabet_sha256,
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


def _assert_compact_view_cache(
    view_cache: dict[str, Any],
    *,
    codec_bundle: CompactCodecBundle,
    enforce_exact_token_len: bool,
    ser_stats: dict[str, int],
) -> dict[str, Any]:
    if ser_stats.get("encode_calls", 0) <= 0:
        raise RuntimeError("Compact serializer was never invoked during training/eval!")
    if ser_stats.get("roundtrip_verified", 0) != ser_stats.get("encode_calls", 0):
        raise RuntimeError(f"Roundtrip verification count mismatch: {ser_stats}")
    lens: list[int] = []
    for va, vb in view_cache.values():
        lens.append(len(va.sig_ids))
        lens.append(len(vb.sig_ids))
    if enforce_exact_token_len and lens and set(lens) != {codec_bundle.expected_signal_tokens}:
        raise RuntimeError(
            f"Compact view_cache signal token lengths {sorted(set(lens))} != {codec_bundle.expected_signal_tokens}"
        )
    return {
        "encode_calls": int(ser_stats["encode_calls"]),
        "roundtrip_verified": int(ser_stats["roundtrip_verified"]),
        "token_len_checked": int(ser_stats.get("token_len_checked", 0)),
        "cached_views_checked": len(lens),
        "cached_sig_len_min": min(lens) if lens else 0,
        "cached_sig_len_max": max(lens) if lens else 0,
    }


# ---------------------------------------------------------------------------
# Embedded CPU `--mock` E2E Verification (`preflight -> smoke -> run_a_s1 -> run_a_d0r -> run_a_s2 -> eval_public`)
# ---------------------------------------------------------------------------

def run_mock_e2e_verification(
    *,
    codec_name: str = S22C_DEFAULT_CODEC,
    include_s2_and_eval: bool = True,
) -> dict[str, Any]:
    """Run full isolated CPU `--mock` E2E pipeline in a temporary directory and return structured receipt."""
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        mock_dir = Path(tmp) / f"s22c_mock_{codec_name}"
        pre = cmd_preflight(out_dir=mock_dir, codec_name=codec_name, mock=True, include_mock_e2e=False)
        sm = cmd_smoke(out_dir=mock_dir, codec_name=codec_name, device="cpu", dtype_str="float32", mock=True)
        s1 = cmd_run_a_s1(out_dir=mock_dir, codec_name=codec_name, device="cpu", dtype_str="float32", mock=True)
        d0r = cmd_run_a_d0r(out_dir=mock_dir, codec_name=codec_name, device="cpu", dtype_str="float32", mock=True)
        stages_run = ["preflight", "smoke", "run_a_s1", "run_a_d0r"]
        summary: dict[str, Any] = {
            "codec_name": codec_name,
            "stages_run": stages_run,
            "preflight_status": pre["status"],
            "smoke_status": sm["status"],
            "smoke_bypass_max_abs_diff": sm["deceptive_text_bypass"]["max_abs_diff"],
            "smoke_encode_calls": sm["compact_serializer_stats"]["encode_calls"],
            "a_s1_status": s1["status"],
            "a_s1_steps": s1["total_steps"],
            "a_s1_checkpoint_lora_sha256": s1["checkpoint_lora_sha256"],
            "a_s1_power68_twin_identical": s1["val_anti_shortcut_audit"]["POWER_68"]["ctrl_twin_identical_all"],
            "a_s1_null68_twin_identical": s1["val_anti_shortcut_audit"]["NULL_68"]["ctrl_twin_identical_all"],
            "a_s1_bypass_max_abs_diff": s1["val_anti_shortcut_audit"]["deceptive_text_bypass"]["max_abs_diff"],
            "a_s1_matched_signal_shuffle_all_matched": (
                s1["val_anti_shortcut_audit"]["matched_signal_shuffle"]["all_swaps_matched_template_slot_snr"]
            ),
            "a_d0r_status": d0r["status"],
            "a_d0r_gate_step": d0r["gate_step"],
            "a_d0r_source_a_s1_lora_sha256": d0r["source_a_s1_lora_sha256"],
            "a_d0r_weights_migrated": d0r["d0r_weights_migrated"],
            "a_d0r_bypass_max_abs_diff": d0r["deceptive_text_bypass"]["max_abs_diff"],
        }
        all_ok = bool(
            pre["status"] == "PASS"
            and sm["status"] == "PASS"
            and s1["status"] == "PASS"
            and d0r["status"] == "PASS"
            and (not d0r["d0r_weights_migrated"])
            and d0r["source_a_s1_lora_sha256"] == s1["checkpoint_lora_sha256"]
            and sm["deceptive_text_bypass"]["max_abs_diff"] == 0.0
            and s1["val_anti_shortcut_audit"]["deceptive_text_bypass"]["max_abs_diff"] == 0.0
            and d0r["deceptive_text_bypass"]["max_abs_diff"] == 0.0
        )

        if include_s2_and_eval:
            s2 = cmd_run_a_s2(out_dir=mock_dir, codec_name=codec_name, device="cpu", dtype_str="float32", mock=True)
            ev = cmd_eval_public(out_dir=mock_dir, codec_name=codec_name, device="cpu", dtype_str="float32", mock=True)
            stages_run.extend(["run_a_s2", "eval_public"])
            summary.update(
                {
                    "a_s2_status": s2["status"],
                    "a_s2_steps": s2["total_steps"],
                    "a_s2_resumed_from_a_d0r": s2["resumed_from_a_d0r"],
                    "a_s2_source_a_s1_lora_sha256": s2["source_a_s1_lora_sha256"],
                    "a_s2_checkpoint_lora_sha256": s2["checkpoint_lora_sha256"],
                    "eval_public_status": ev["status"],
                    "eval_hard_controls_ok": ev["hard_controls_and_invariance_ok"],
                    "eval_eng8_is_unseen_blind": ev["eng_8_regression_stress"]["is_unseen_blind"],
                    "eval_power68_twin_identical": ev["dev_gate64_power_68"]["ctrl_twin_identical_all"],
                    "eval_null68_twin_identical": ev["dev_gate64_null_68"]["ctrl_twin_identical_all"],
                    "eval_bypass_max_abs_diff": ev["anti_shortcut_and_equivariance"]["deceptive_text_bypass"]["max_abs_diff"],
                }
            )
            all_ok = bool(
                all_ok
                and s2["status"] == "PASS"
                and (not s2["resumed_from_a_d0r"])
                and s2["source_a_s1_lora_sha256"] == s1["checkpoint_lora_sha256"]
                and ev["status"] == "PASS"
                and ev["hard_controls_and_invariance_ok"]
            )

        summary["passed"] = all_ok
        summary["wall_seconds"] = round(time.monotonic() - t0, 3)
        return summary


# ---------------------------------------------------------------------------
# Subcommand 1: `preflight`
# ---------------------------------------------------------------------------

def cmd_preflight(
    *,
    out_dir: Path,
    codec_name: str = S22C_DEFAULT_CODEC,
    mock: bool = False,
    include_mock_e2e: bool = True,
) -> dict[str, Any]:
    """Run CPU-only Stage 22 Compact preflight: exact Stage 22A dataset parity, ALL-pages real Qwen3.5
    bijective/constant-width/zero-merge/twin-control audit, 5-task token-speedup benchmark & `--mock` E2E."""
    t0 = time.monotonic()
    _log(f"[S22C preflight] START codec={codec_name} mock={mock}")
    _seed_everything()
    out_dir.mkdir(parents=True, exist_ok=True)

    spacing_audit = audit_spacing_supports()

    s1_n = 128 if not mock else 4
    s2_n = 256 if not mock else 4
    d0r_n = 16 if not mock else 2
    nd_n = 64 if not mock else 4
    dev_n = 64 if not mock else 2
    eng_n = 8 if not mock else 1

    s1_pools = build_s22a_s1_pools("a_s1_fit", n_per_task=s1_n, verify_oracles=True)
    s1_cov = audit_s22a_s1_coverage(s1_pools)
    s1_batches = build_s22a_s1_step_batches(s1_pools, split="a_s1_fit", epochs=2, pairs_per_step=S22A_S1_PAIRS_PER_STEP)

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

    dev_sample = build_s22a_dev_gate64("dev_gate64", n_roots=dev_n, verify_oracles=True)
    eng_sample = build_s22a_eng8_regression("eng_8_reg", n_roots=eng_n, verify_oracles=True)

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

    # Full page-audit groups also include D0R B2-comp counterfactual train pages!
    page_audit_groups: dict[str, Sequence[Any]] = {
        **iso_groups,
        "d0r_train_B2_comp": d0r_man["train_pools"]["B2-comp"],
    }

    # Mock tokenizer contract & native bypass check (always runs on CPU)
    mock_bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
    mock_codec = load_certified_compact_codec(codec_name, tokenizer=mock_bundle.tokenizer, require_real_tokenizer=False)
    tok_audits: dict[str, Any] = {
        "mock_tokenizer": verify_compact_tokenizer_contract(
            mock_bundle.tokenizer, mock_codec, expect_real_qwen=False
        )
    }

    # Verify deceptive pure-text native bypass == 0.0 on CPU mock host post-LoRA injection
    ref_byp = verify_deceptive_text_native_bypass_s20(mock_bundle.model, mock_bundle.tokenizer, device=mock_bundle.device)
    inject_s20_lora(mock_bundle.model, init_seed=S22A_INIT_SEEDS["smoke"])
    cpu_bypass = verify_deceptive_text_native_bypass_s20(
        mock_bundle.model, mock_bundle.tokenizer, device=mock_bundle.device, ref_snapshots=ref_byp["snapshots"]
    )

    real_tok_meta: dict[str, Any] | None = None
    all_pages_audit: dict[str, Any] | None = None
    codec_bundle = mock_codec

    if not mock:
        qtok, real_tok_meta = load_real_qwen35_tokenizer()
        if real_tok_meta["chat_template_hash"] != S22C_CERTIFIED_CHAT_TEMPLATE_SHA256:
            raise RuntimeError(f"chat_template_hash drift: {real_tok_meta['chat_template_hash']}")
        if real_tok_meta["tokenizer_json_sha256"] != S22C_CERTIFIED_TOKENIZER_JSON_SHA256:
            raise RuntimeError(f"tokenizer_json_sha256 drift: {real_tok_meta['tokenizer_json_sha256']}")

        codec_bundle = load_certified_compact_codec(codec_name, tokenizer=qtok, require_real_tokenizer=True)
        other_codecs = [
            load_certified_compact_codec(c, tokenizer=qtok, require_real_tokenizer=True)
            for c in S22C_SUPPORTED_CODECS
            if c != codec_name
        ]
        tok_audits["qwen35_4b_tokenizer"] = verify_compact_tokenizer_contract(
            qtok, codec_bundle, expect_real_qwen=True
        )
        tok_audits["qwen35_4b_tokenizer_meta"] = real_tok_meta
        for oc in other_codecs:
            tok_audits[f"qwen35_4b_compare_{oc.name}"] = verify_compact_tokenizer_contract(
                qtok, oc, expect_real_qwen=True
            )

        all_pages_audit = audit_compact_codec_across_all_datasets(
            qtok,
            codec_bundle,
            root_groups=page_audit_groups,
            compare_codecs=other_codecs,
        )
    else:
        tok_audits["qwen35_4b_tokenizer"] = {"skipped_in_mock": True}

    mock_e2e_summary: dict[str, Any] | None = None
    if (not mock) and include_mock_e2e:
        _log(f"[S22C preflight] Running embedded --mock E2E verification for codec={codec_name}...")
        mock_e2e_summary = run_mock_e2e_verification(codec_name=codec_name, include_s2_and_eval=True)

    all_ok = bool(
        spacing_audit["passed"]
        and s1_cov["passed"]
        and (mock or s2_bal["passed"])
        and nd_aud["passed"]
        and iso_audit["passed"]
        and cpu_bypass["passed"]
        and cpu_bypass["max_abs_diff"] == 0.0
        and (mock or (all_pages_audit is not None and all_pages_audit["all_passed"]))
        and (mock_e2e_summary is None or mock_e2e_summary["passed"])
    )

    elapsed = time.monotonic() - t0
    receipt: dict[str, Any] = {
        **_receipt_base("preflight", "PASS" if all_ok else "FAIL", codec_bundle=codec_bundle, mock=mock, wall_s=elapsed),
        "env": _collect_env(None, mock=mock, codec_bundle=codec_bundle),
        "matched_round1_contract": {
            "baseline_spec_id": S22C_MATCHED_BASELINE_SPEC_ID,
            "domain_prefix": S22A_DOMAIN_PREFIX,
            "global_torch_seed": S22A_GLOBAL_TORCH_SEED,
            "init_seeds": dict(S22A_INIT_SEEDS),
            "only_swapped_component": f"render_s20_struct_table (352 tok) -> {codec_bundle.name} ({codec_bundle.expected_signal_tokens} tok)",
            "locked_train_config": _locked_tf_cfg_dict(S22ATrainConfig()),
        },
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
        "dev_gate64_roots_audited": dev_n,
        "b2_nondeg64_audit": nd_aud,
        "eng_8_metadata": {
            "panel_role": "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND",
            "is_unseen_blind": False,
            "n_roots_checked": len(eng_sample),
        },
        "isolation_audit": iso_audit,
        "cpu_deceptive_text_bypass": cpu_bypass,
        "tokenizer_audits": tok_audits,
        "all_pages_compact_audit": all_pages_audit["primary_audit"] if all_pages_audit is not None else None,
        "all_codecs_compact_audit": all_pages_audit["all_codec_audits"] if all_pages_audit is not None else None,
        "token_speedup_benchmark": all_pages_audit["token_speedup_benchmark"] if all_pages_audit is not None else None,
        "mock_e2e_verification": mock_e2e_summary,
    }
    out_path = out_dir / preflight_filename_for_codec(codec_name)
    write_json_lf(out_path, receipt)
    if not all_ok:
        raise RuntimeError(f"Stage 22 Compact preflight failed for codec={codec_name}!")
    _log(f"[S22C preflight] PASS codec={codec_name} out={out_path.name} elapsed={elapsed:.1f}s")
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 2: `smoke`
# ---------------------------------------------------------------------------

def cmd_smoke(
    *,
    out_dir: Path,
    codec_name: str = S22C_DEFAULT_CODEC,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run L4 BF16 (or CPU `--mock`) matched compact 100% TF telemetry, 5-frame parity & bypass smoke test."""
    t0 = time.monotonic()
    _log(f"[S22C smoke] START codec={codec_name} device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    pre = read_compact_json_checked(
        out_dir / preflight_filename_for_codec(codec_name),
        expect_codec=codec_name,
        expect_mock=mock,
    )
    if pre.get("status") != "PASS":
        raise RuntimeError("smoke blocked: upstream compact preflight is not PASS")

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    codec_bundle = load_certified_compact_codec(
        codec_name, tokenizer=bundle.tokenizer, require_real_tokenizer=(not mock)
    )
    enforce_len = _enforce_token_len_flag(codec_name, mock=mock)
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

    with compact_signal_serializer_context(
        codec_bundle,
        tokenizer=bundle.tokenizer,
        enforce_exact_token_len=enforce_len,
        stats=ser_stats,
    ):
        for st_i in (1, 2):
            rec = run_s22a_tf_train_step(
                bundle, smoke_batch, optimizer=opt, cfg=tf_cfg, step_1based=st_i, total_steps=2, eos_id=eos_id
            )
            step_logs.append(rec)
            _log(
                f"[S22C smoke:{codec_name}] step={st_i}/2 lr={rec['lr']:.2e} loss={rec['loss']:.4f} "
                f"g_pre={rec['grad_norm_preclip']:.3f} g_post={rec['grad_norm_postclip']:.3f} "
                f"upd={rec['optimizer_update_norm']:.5f}"
            )

        tol = 0.25 if bundle.dtype == torch.bfloat16 else 1e-4
        for pr in smoke_batch:
            st_raw = extract_s20_operator_state(pr.page_a, mode="full")
            st_c, _, _ = canonicalize_state_and_aliases(st_raw)
            compact_tbl = assert_state_roundtrip_and_encode(
                codec_bundle,
                st_c,
                tokenizer=bundle.tokenizer,
                enforce_exact_token_len=enforce_len,
            )
            p_ids, sig_ids, s_ids = render_s20_chat_segments(
                bundle.tokenizer, user_suffix=pr.query_a.user_suffix, signal_text=compact_tbl
            )
            assert sig_ids is not None
            if enforce_len and len(sig_ids) != codec_bundle.expected_signal_tokens:
                raise RuntimeError(
                    f"smoke compact sig_ids len {len(sig_ids)} != {codec_bundle.expected_signal_tokens}"
                )
            pres = verify_fork_vs_uncached_parity_s20(
                bundle.model, bundle.tokenizer, prefix_ids=p_ids, signal_embeds=None, signal_text_ids=sig_ids,
                query=pr.query_a, suffix_ids=s_ids, device=bundle.device, dtype=bundle.dtype,
                gate_mode="prefix_latched", max_logit_tol=tol,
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
    if ser_stats.get("encode_calls", 0) <= 0 or ser_stats.get("roundtrip_verified") != ser_stats.get("encode_calls"):
        raise RuntimeError(f"smoke compact serializer stats invalid: {ser_stats}")

    reset_s20_lora_weights(bundle.model, init_seed=S22A_INIT_SEEDS["smoke"])
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("smoke", "PASS", codec_bundle=codec_bundle, mock=mock, wall_s=elapsed),
        "env": _collect_env(bundle, mock=mock, codec_bundle=codec_bundle),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "tokenizer_audit": tok_audit,
        "lora_audit": lora_audit,
        "compact_serializer_stats": ser_stats,
        "smoke_2step_telemetry": step_logs,
        "parity_5frames_after_2steps": parity_records,
        "deceptive_text_bypass": bypass_after,
        "frozen_weights_unchanged": True,
    }
    write_json_lf(out_dir / "smoke_receipt.json", receipt)
    _log(f"[S22C smoke] PASS codec={codec_name} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 3: `run_a_s1` (Matched 5-Task Atomic + Addressing Warmup, 160 Steps)
# ---------------------------------------------------------------------------

def cmd_run_a_s1(
    *,
    out_dir: Path,
    codec_name: str = S22C_DEFAULT_CODEC,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run matched compact `A-S1` warmup (`160` steps real / `5` mock), save `checkpoints/a_s1_final.pt`."""
    t0 = time.monotonic()
    _log(f"[S22C run_a_s1] START codec={codec_name} device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)
    sm_rec = read_compact_json_checked(out_dir / "smoke_receipt.json", expect_codec=codec_name, expect_mock=mock)
    if sm_rec.get("status") != "PASS":
        raise RuntimeError("run_a_s1 blocked: upstream smoke_receipt is not PASS")

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    codec_bundle = load_certified_compact_codec(
        codec_name, tokenizer=bundle.tokenizer, require_real_tokenizer=(not mock)
    )
    enforce_len = _enforce_token_len_flag(codec_name, mock=mock)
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
    ser_stats: dict[str, int] = {}

    with compact_signal_serializer_context(
        codec_bundle,
        tokenizer=bundle.tokenizer,
        enforce_exact_token_len=enforce_len,
        stats=ser_stats,
    ):
        for step_idx, batch in enumerate(s1_batches, start=1):
            rec = run_s22a_tf_train_step(
                bundle, batch, optimizer=opt, cfg=tf_cfg, step_1based=step_idx,
                total_steps=sched.s1_total_steps, eos_id=eos_id, view_cache=view_cache,
            )
            history.append(rec)
            _log(
                f"[S22C A-S1:{codec_name}] step={step_idx}/{sched.s1_total_steps} lr={rec['lr']:.2e} "
                f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} "
                f"g_post={rec['grad_norm_postclip']:.3f} upd={rec['optimizer_update_norm']:.5f} "
                f"elapsed={time.monotonic() - t0:.1f}s"
            )

        ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
        s1_sha = save_verified_compact_lora_checkpoint(
            ckpt_path,
            model=bundle.model,
            stage="a_s1",
            step=sched.s1_total_steps,
            total_steps=sched.s1_total_steps,
            is_mock=mock,
            init_seed=S22A_INIT_SEEDS["a_s1"],
            codec_bundle=codec_bundle,
            optimizer=opt,
            history=history,
        )

        s1_val_pools = build_s22a_s1_pools("a_s1_val", n_per_task=sched.s1_val_per_task, verify_oracles=True)
        s1_val_flat = [r for task in sorted(s1_val_pools.keys()) for r in s1_val_pools[task]]
        val_audit = run_s22a_anti_shortcut_and_equivariance_audit(
            bundle, s1_val_flat, ref_bypass_snapshots=ref_bypass["snapshots"], gate_mode="prefix_latched"
        )

    ser_check = _assert_compact_view_cache(
        view_cache, codec_bundle=codec_bundle, enforce_exact_token_len=enforce_len, ser_stats=ser_stats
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
        **_receipt_base("run_a_s1", "PASS" if passed else "FAIL", codec_bundle=codec_bundle, mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "total_steps": sched.s1_total_steps,
        "checkpoint_relpath": "checkpoints/a_s1_final.pt",
        "checkpoint_lora_sha256": s1_sha,
        "compact_serializer_audit": ser_check,
        "s1_coverage": s1_cov,
        "val_anti_shortcut_audit": val_audit,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_s1_receipt.json", receipt)
    _log(f"[S22C run_a_s1] END codec={codec_name} status={receipt['status']} ckpt_sha={s1_sha[:12]} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 4: `run_a_d0r` (Matched 16-Root Recovery Diagnostic From A-S1, 256 Steps)
# ---------------------------------------------------------------------------

def cmd_run_a_d0r(
    *,
    out_dir: Path,
    codec_name: str = S22C_DEFAULT_CODEC,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run matched compact `A-D0R` recovery diagnostic starting from saved `A-S1` checkpoint (`256` steps)."""
    t0 = time.monotonic()
    _log(f"[S22C run_a_d0r] START codec={codec_name} device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)
    s1_rec = read_compact_json_checked(out_dir / "a_s1_receipt.json", expect_codec=codec_name, expect_mock=mock)
    if s1_rec.get("status") != "PASS":
        raise RuntimeError("run_a_d0r blocked: upstream a_s1_receipt is not PASS")

    s1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt = load_verified_compact_lora_checkpoint(
        s1_ckpt_path, expected_stage="a_s1", expected_codec=codec_name, expect_mock=mock
    )

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    codec_bundle = load_certified_compact_codec(
        codec_name, tokenizer=bundle.tokenizer, require_real_tokenizer=(not mock)
    )
    enforce_len = _enforce_token_len_flag(codec_name, mock=mock)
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
    ser_stats: dict[str, int] = {}
    total_nonfinite = 0
    any_nonfinite_loss = False
    max_grad_seen = 0.0

    with compact_signal_serializer_context(
        codec_bundle,
        tokenizer=bundle.tokenizer,
        enforce_exact_token_len=enforce_len,
        stats=ser_stats,
    ):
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
                f"[S22C A-D0R:{codec_name}] step={step_idx}/{sched.d0r_total_steps} lr={rec['lr']:.2e} "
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
                    progress_label=f"compact_a_d0r_step{step_idx}",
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

    ser_check = _assert_compact_view_cache(
        view_cache, codec_bundle=codec_bundle, enforce_exact_token_len=enforce_len, ser_stats=ser_stats
    )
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
        **_receipt_base("run_a_d0r", verdict["status"], codec_bundle=codec_bundle, mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "resumed_from_checkpoint": "checkpoints/a_s1_final.pt",
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "d0r_weights_migrated": False,
        "diag_step": sched.d0r_diag_step,
        "gate_step": sched.d0r_total_steps,
        "pass_threshold": sched.d0r_pass_thresh,
        "compact_serializer_audit": ser_check,
        "checks": checks,
        "verdict": verdict,
        "deceptive_text_bypass": bypass_after,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_d0r_receipt.json", receipt)
    _log(f"[S22C run_a_d0r] END codec={codec_name} status={verdict['status']} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 5: `run_a_s2` (Matched 4-Flow Balanced Training From A-S1, 256 Steps)
# ---------------------------------------------------------------------------

def cmd_run_a_s2(
    *,
    out_dir: Path,
    codec_name: str = S22C_DEFAULT_CODEC,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
) -> dict[str, Any]:
    """Run matched compact `A-S2` (`256` steps), strictly resuming from `A-S1` checkpoint (NEVER `A-D0R`)."""
    t0 = time.monotonic()
    _log(f"[S22C run_a_s2] START codec={codec_name} device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)

    s1_rec = read_compact_json_checked(out_dir / "a_s1_receipt.json", expect_codec=codec_name, expect_mock=mock)
    d0r_rec = read_compact_json_checked(out_dir / "a_d0r_receipt.json", expect_codec=codec_name, expect_mock=mock)
    if s1_rec.get("status") != "PASS":
        raise RuntimeError("run_a_s2 blocked: upstream a_s1_receipt is not PASS")
    if d0r_rec.get("status") != "PASS":
        raise RuntimeError(
            f"run_a_s2 blocked: upstream a_d0r_receipt stopped with {d0r_rec.get('status')!r} "
            f"(reason={d0r_rec.get('verdict', {}).get('reason')})"
        )

    s1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt = load_verified_compact_lora_checkpoint(
        s1_ckpt_path, expected_stage="a_s1", expected_codec=codec_name, expect_mock=mock
    )

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    codec_bundle = load_certified_compact_codec(
        codec_name, tokenizer=bundle.tokenizer, require_real_tokenizer=(not mock)
    )
    enforce_len = _enforce_token_len_flag(codec_name, mock=mock)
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
    ser_stats: dict[str, int] = {}

    start_step = 1
    ckpt_dir = out_dir / "checkpoints"
    for cand_step in sorted(sched.s2_ckpt_steps, reverse=True):
        cpath = ckpt_dir / f"a_s2_step{cand_step}.pt"
        if cpath.is_file():
            loaded = load_verified_compact_lora_checkpoint(
                cpath, expected_stage="a_s2", expected_codec=codec_name, expect_mock=mock
            )
            if loaded.get("source_checkpoint_sha256") == s1_ckpt["lora_sha256"] and int(loaded["step"]) == cand_step:
                load_s20_lora_weights(bundle.model, loaded["lora_state"])
                if loaded.get("optimizer_state") is not None:
                    opt.load_state_dict(loaded["optimizer_state"])
                history = list(loaded.get("history", []))
                ckpt_shas[str(cand_step)] = str(loaded["lora_sha256"])
                start_step = cand_step + 1
                _log(f"[S22C run_a_s2:{codec_name}] RESUMED verified A-S2 checkpoint step={cand_step}/{sched.s2_total_steps}")
                break

    with compact_signal_serializer_context(
        codec_bundle,
        tokenizer=bundle.tokenizer,
        enforce_exact_token_len=enforce_len,
        stats=ser_stats,
    ):
        for step_idx in range(start_step, sched.s2_total_steps + 1):
            batch = s2_batches[step_idx - 1]
            rec = run_s22a_tf_train_step(
                bundle, batch, optimizer=opt, cfg=tf_cfg, step_1based=step_idx,
                total_steps=sched.s2_total_steps, eos_id=eos_id, view_cache=view_cache,
            )
            history.append(rec)
            _log(
                f"[S22C A-S2:{codec_name}] step={step_idx}/{sched.s2_total_steps} lr={rec['lr']:.2e} "
                f"loss={rec['loss']:.4f} g_pre={rec['grad_norm_preclip']:.3f} "
                f"g_post={rec['grad_norm_postclip']:.3f} upd={rec['optimizer_update_norm']:.5f} "
                f"elapsed={time.monotonic() - t0:.1f}s"
            )
            if step_idx in sched.s2_ckpt_steps:
                sha_s = save_verified_compact_lora_checkpoint(
                    ckpt_dir / f"a_s2_step{step_idx}.pt",
                    model=bundle.model,
                    stage="a_s2",
                    step=step_idx,
                    total_steps=sched.s2_total_steps,
                    is_mock=mock,
                    init_seed=S22A_INIT_SEEDS["a_s2"],
                    codec_bundle=codec_bundle,
                    optimizer=opt,
                    history=history,
                    source_checkpoint_sha256=s1_ckpt["lora_sha256"],
                )
                ckpt_shas[str(step_idx)] = sha_s

    final_sha = save_verified_compact_lora_checkpoint(
        ckpt_dir / "a_s2_final.pt",
        model=bundle.model,
        stage="a_s2",
        step=sched.s2_total_steps,
        total_steps=sched.s2_total_steps,
        is_mock=mock,
        init_seed=S22A_INIT_SEEDS["a_s2"],
        codec_bundle=codec_bundle,
        optimizer=opt,
        history=history,
        source_checkpoint_sha256=s1_ckpt["lora_sha256"],
    )

    ser_check = (
        _assert_compact_view_cache(
            view_cache, codec_bundle=codec_bundle, enforce_exact_token_len=enforce_len, ser_stats=ser_stats
        )
        if start_step <= sched.s2_total_steps
        else {"resumed_already_complete": True}
    )
    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    elapsed = time.monotonic() - t0
    receipt = {
        **_receipt_base("run_a_s2", "PASS" if bypass_after["passed"] else "FAIL", codec_bundle=codec_bundle, mock=mock, wall_s=elapsed),
        "locked_train_config": _locked_tf_cfg_dict(tf_cfg),
        "resumed_from_checkpoint": "checkpoints/a_s1_final.pt",
        "resumed_from_a_d0r": False,
        "source_a_s1_lora_sha256": s1_ckpt["lora_sha256"],
        "total_steps": sched.s2_total_steps,
        "checkpoint_relpath": "checkpoints/a_s2_final.pt",
        "checkpoint_lora_sha256": final_sha,
        "milestone_checkpoint_shas": ckpt_shas,
        "compact_serializer_audit": ser_check,
        "s2_balance_audit": s2_bal,
        "deceptive_text_bypass": bypass_after,
        "final_step_telemetry": history[-1],
        "history": history,
    }
    write_json_lf(out_dir / "a_s2_receipt.json", receipt)
    _log(f"[S22C run_a_s2] END codec={codec_name} status={receipt['status']} ckpt_sha={final_sha[:12]} elapsed={elapsed:.1f}s")
    _cleanup_mem()
    return receipt


# ---------------------------------------------------------------------------
# Subcommand 6: `eval_public` (Matched dev_gate64, CF64, B2_NONDEG64, ENG-8 & Anti-Shortcut)
# ---------------------------------------------------------------------------

def cmd_eval_public(
    *,
    out_dir: Path,
    codec_name: str = S22C_DEFAULT_CODEC,
    device: str = "cuda",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    checkpoint_path: Path | None = None,
) -> dict[str, Any]:
    """Evaluate trained compact `A-S2` checkpoint on all public panels + anti-shortcut/equivariance audits."""
    t0 = time.monotonic()
    _log(f"[S22C eval_public] START codec={codec_name} device={device} dtype={dtype_str} mock={mock}")
    _seed_everything()
    sched = _schedule_for(mock)

    ckpt_file = checkpoint_path if checkpoint_path is not None else (out_dir / "checkpoints" / "a_s2_final.pt")
    ckpt = load_verified_compact_lora_checkpoint(
        ckpt_file, expected_stage="a_s2", expected_codec=codec_name, expect_mock=mock
    )

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    codec_bundle = load_certified_compact_codec(
        codec_name, tokenizer=bundle.tokenizer, require_real_tokenizer=(not mock)
    )
    enforce_len = _enforce_token_len_flag(codec_name, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s2"])
    load_s20_lora_weights(bundle.model, ckpt["lora_state"])

    ser_stats: dict[str, int] = {}
    with compact_signal_serializer_context(
        codec_bundle,
        tokenizer=bundle.tokenizer,
        enforce_exact_token_len=enforce_len,
        stats=ser_stats,
    ):
        dev_g = build_s22a_dev_gate64("dev_gate64", n_roots=sched.dev_gate_n, verify_oracles=True)
        ev_dev_full = evaluate_s22a_main_panels(
            bundle, b1_roots=dev_g["B1"], ab_roots=dev_g["B_ABST"], b2_roots=dev_g["B2"],
            gate_mode="prefix_latched", mode="full", include_cf64=True, include_field_diag=True,
            progress_label=f"compact_{codec_name}_dev_gate64_full",
        )
        ev_dev_pow = evaluate_s22a_main_panels(
            bundle, b1_roots=dev_g["B1"], ab_roots=dev_g["B_ABST"], b2_roots=dev_g["B2"],
            gate_mode="prefix_latched", mode="power_68", include_cf64=False, include_field_diag=False,
            progress_label=f"compact_{codec_name}_dev_gate64_power68",
        )
        ev_dev_null = evaluate_s22a_main_panels(
            bundle, b1_roots=dev_g["B1"], ab_roots=dev_g["B_ABST"], b2_roots=dev_g["B2"],
            gate_mode="prefix_latched", mode="null_68", include_cf64=False, include_field_diag=False,
            progress_label=f"compact_{codec_name}_dev_gate64_null68",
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

    if ser_stats.get("encode_calls", 0) <= 0 or ser_stats.get("roundtrip_verified") != ser_stats.get("encode_calls"):
        raise RuntimeError(f"eval_public compact serializer stats invalid: {ser_stats}")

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
        **_receipt_base(
            "eval_public",
            "PASS" if hard_controls_ok else "FAIL_CONTROLS",
            codec_bundle=codec_bundle,
            mock=mock,
            wall_s=elapsed,
        ),
        "evaluated_checkpoint_lora_sha256": ckpt["lora_sha256"],
        "hard_controls_and_invariance_ok": hard_controls_ok,
        "compact_serializer_stats": ser_stats,
        "dev_gate64_full": ev_dev_full,
        "dev_gate64_power_68": ev_dev_pow,
        "dev_gate64_null_68": ev_dev_null,
        "b2_nondeg64_full": ev_nondeg,
        "eng_8_regression_stress": ev_eng8,
        "anti_shortcut_and_equivariance": anti_shortcut,
    }
    write_json_lf(out_dir / "eval_public_receipt.json", receipt)
    _log(
        f"[S22C eval_public] END codec={codec_name} status={receipt['status']} "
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
        prog="compact_ablation_runner",
        description="Stage 22A Wave-2 Drop-In Certified 63/131-Token Compact BPE Ablation Runner",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)
    default_out = Path(__file__).resolve().parent / "results"

    p_pre = sub.add_parser("preflight", help="Real CPU preflight, ALL-pages BPE audit & token-speedup benchmark")
    p_pre.add_argument("--out-dir", type=Path, default=default_out)
    p_pre.add_argument("--codec", type=str, default=S22C_DEFAULT_CODEC, choices=S22C_SUPPORTED_CODECS)
    p_pre.add_argument("--mock", action="store_true")
    p_pre.add_argument("--skip-mock-e2e", action="store_true")

    for name, hlp in (
        ("smoke", "L4 BF16 (or CPU --mock) compact structural, TF telemetry, 5-frame parity & bypass smoke test"),
        ("run_a_s1", "Matched compact A-S1 5-task warmup (160 steps) -> checkpoints/a_s1_final.pt"),
        ("run_a_d0r", "Matched compact A-D0R 16-root recovery diagnostic from A-S1 (256 steps, structured stop codes)"),
        ("run_a_s2", "Matched compact A-S2 4-flow balanced training resuming from A-S1 (NEVER A-D0R, 256 steps)"),
    ):
        sp = sub.add_parser(name, help=hlp)
        sp.add_argument("--out-dir", type=Path, default=default_out)
        sp.add_argument("--codec", type=str, default=S22C_DEFAULT_CODEC, choices=S22C_SUPPORTED_CODECS)
        sp.add_argument("--device", type=str, default="cuda")
        sp.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
        sp.add_argument("--mock", action="store_true")

    p_ev = sub.add_parser("eval_public", help="Evaluate compact checkpoint on dev_gate64, CF64, B2_NONDEG64, ENG-8")
    p_ev.add_argument("--out-dir", type=Path, default=default_out)
    p_ev.add_argument("--codec", type=str, default=S22C_DEFAULT_CODEC, choices=S22C_SUPPORTED_CODECS)
    p_ev.add_argument("--device", type=str, default="cuda")
    p_ev.add_argument("--dtype", type=str, default="bfloat16", choices=("bfloat16", "float32"))
    p_ev.add_argument("--mock", action="store_true")
    p_ev.add_argument("--checkpoint", type=Path, default=None)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    cmd = args.cmd
    if cmd == "preflight":
        cmd_preflight(
            out_dir=args.out_dir,
            codec_name=args.codec,
            mock=bool(args.mock),
            include_mock_e2e=(not bool(args.skip_mock_e2e)),
        )
        return 0
    if cmd == "smoke":
        cmd_smoke(
            out_dir=args.out_dir,
            codec_name=args.codec,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
        )
        return 0
    if cmd == "run_a_s1":
        cmd_run_a_s1(
            out_dir=args.out_dir,
            codec_name=args.codec,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
        )
        return 0
    if cmd == "run_a_d0r":
        cmd_run_a_d0r(
            out_dir=args.out_dir,
            codec_name=args.codec,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
        )
        return 0
    if cmd == "run_a_s2":
        cmd_run_a_s2(
            out_dir=args.out_dir,
            codec_name=args.codec,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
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
