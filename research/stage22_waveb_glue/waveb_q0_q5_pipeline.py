"""Unified Colab L4 Wave-B Q0-Q5 Execution Glue (`waveb_q0_q5_pipeline.py`).

Directly imports and wires all six merged Stage 22 packages into a single
fail-closed CLI supporting `--stage q0|q1|q2|q3|q4|q5|all`, `--mock`,
`--device cuda --dtype bfloat16`, and `--out-dir`:
  - Q0: Archived 352 5-replay clamp + T1/T2 split + M16 16-step SIGN orientation probe.
  - Q1: M14 Phase-0 parity microbench + 6-criterion Q14 strict batch/cache certification
        with automatic fail-closed fallback to `SERIAL_B1_UNCACHED` on any failure.
  - Q2: B=4 `base352` anchor locked to Q1's `backend_tuple` and execution mode.
  - Q3: `Stack v2` (`A-S1 v2` strict 6-condition intersection -> 3-seed `A-D0R` ->
        `WSD-512 A-S2` with zero `A-D0R -> A-S2` checkpoint leakage).
  - Q4: 3-arm signed decimal codec matrix (`base352` vs `dense_signed_no_delim_155` vs
        `arrow_colon_209`) gated on Dot #58 dual `T_ORACLE` (`>=58/64` AND `<=3/64` drop
        vs 10 dB), hard-banning `alpha63` from `1B-T` and `blind64`.
  - Q5: Frozen winning strong-host `1B-T pub128` + `1B-T-HOL` A-D + Q12 non-zero margin
        interval inversion (`+0.20 / -0.05`) + Row 0 `RuleHost` ceiling table.

Never modifies frozen directories, never calls Lean/network/Colab APIs, and never
opens `blind64` (`HOLD_BLIND_SEALED_UNTOUCHED`).
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("TRITON_F32_DEFAULT", "ieee")
os.environ.setdefault("EMFF_QWEN35_GDN_BACKEND", "torch_ref")
if os.environ.get("EMFF_QWEN35_GDN_BACKEND", "torch_ref").strip().lower() != "fla" and "fla" not in sys.modules:
    sys.modules["fla"] = None  # type: ignore[assignment]
if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_waveb_glue"

import argparse
from dataclasses import replace as _dc_replace
import gc
import inspect
import json
import math
import time
from typing import Any, Mapping, Sequence

import numpy as np
import torch

# --- Direct imports of all 6 merged Stage 22 packages ---
from research.stage20_rcg_rnd.data_s20 import (
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    page_sha256,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20MockTokenizer,
    _locate_text_layers,
    build_causal_gate_mask,
    load_s20_host_bundle,
    modality_gate_context,
    render_s20_chat_segments,
    resolve_primary_eos_id,
    verify_deceptive_text_native_bypass_s20,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import W_10_SUM_FRAME
from research.stage22_codecs_v2 import (
    S22V2_DEFAULT_SNR_GRID_DB,
    S22V2_DISQUALIFICATION_TAG_ALPHA63,
    S22V2_NEGCTRL_CODEC,
    S22V2_SUFFIX_CANON_SPEC_ID,
    S22V2_SUFFIX_V1_SPEC_ID,
)
from research.stage22_codecs_v2.codecs_signed_s22r2 import (
    MockQwen35CodecTokenizer,
    PromptBlindCodecRenderHook,
    assert_roundtrip,
    audit_alias_bpe_consistency,
    audit_codec_merges,
    audit_snr_shift_token_coverage,
    generate_synthetic_snr_states,
    get_signed_codec,
    render_signal_table,
    try_load_local_qwen35_tokenizer,
    validate_codec_for_target,
)
try:
    from research.stage22_codecs_v2.codecs_signed_s22r2 import (
        format_s22a_user_suffix_canon_v1 as _format_s22a_user_suffix_canon_v1,
    )
except ImportError:  # pragma: no cover - graceful fallback when CANON-v1 helper absent
    _format_s22a_user_suffix_canon_v1 = None
from research.stage22_host_1a_v2 import (
    S22A_V2_DOMAIN_PREFIX,
    S22A_V2_INIT_SEEDS_3,
    S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
    S22A_V2_S1_PAIRS_PER_STEP,
    S22A_V2_SPEC_ID,
    S22A_V2_WSD_TOTAL_STEPS,
)
from research.stage22_host_1a_v2.data_s22a_v2 import (
    build_s22a_v2_d0r_manifest,
    build_s22a_v2_s1_pools,
    build_s22a_v2_s1_step_batches,
)
from research.stage22_host_1a_v2.train_eval_s22a_v2 import (
    DynamicEMAFieldWeighter,
    S22AV2TrainConfig,
    WSDController,
    _base_frozen_weights_sha256_v2,
    build_s22a_v2_tf_view,
    cmd_run_a_d0r_v2,
    cmd_run_a_s1_v2,
    cmd_run_a_s2_v2,
    create_s22a_v2_optimizer,
    evaluate_a_d0r_3seed_gate,
    evaluate_a_s1_gate_v2,
    evaluate_a_s2_gate_v2,
    evaluate_s22a_v2_5replay_clamp,
    evaluate_s22a_v2_per_view_ce,
    inject_s22a_v2_lora,
    load_s22a_v2_lora_weights,
    load_verified_v2_checkpoint,
    rslora_scaling_v2,
    run_s22a_v2_tf_train_step,
    save_verified_v2_checkpoint,
    select_wsd_branch_blind,
    validate_q_gate_flags,
)
from research.stage22_l4_engine import (
    S22_L4_ENGINE_SPEC_ID,
    S22_L4_GDN_PAGE_MIB,
    S22_L4_VRAM_LIMIT_GIB,
)
from research.stage22_l4_engine.l4_accel_primitives import (
    assert_backend_tuple_match,
    frozen_weights_sha256,
    lock_backend_tuple,
    validate_qproj_flags,
)
from research.stage22_l4_engine.parity_microbench import run_phase0_parity_suite
from research.stage22_l4_engine.wave_b_l4_plan import (
    GpuStopSafetyGuard,
    build_default_wave_b_manifest,
    validate_wave_b_manifest,
)
from research.stage22_parity_strict import (
    LOCKED_BETA2,
    LOCKED_GLOBAL_CLIP_NORM,
    LOCKED_PER_FLOW_CLIP_NORM,
    PARITY_STRICT_SPEC_ID,
)
from research.stage22_parity_strict.batch_gradient_cert import (
    certify_live_host_batch_vs_serial_6criterion,
    certify_or_fallback,
)
from research.stage22_parity_strict.per_flow_clip_order import (
    LaggedTrainingOnlyW10EMA,
    PerFlowClipConfig,
    active_lora_q_rows_summary,
    adamw_beta2_half_life,
    audit_jump_spike_decoupling,
    rslora_scaling as strict_rslora_scaling,
    wsd_lr_segment_integrals,
)
from research.stage22_parity_strict.swiglu_dtype_exit_bench import (
    DEFAULT_REGIMES as SWIGLU_DEFAULT_REGIMES,
    run_benchmark as run_swiglu_dtype_bench,
)
from research.stage22_phys_1b_v2 import (
    ALL_FRONTENDS_V2,
    COPRIMARY_FRONTENDS_V2,
    DEPLOYABLE_FRONTENDS_V2,
    STAGE22_1B_V2_BASE_SPLIT,
    STAGE22_1B_V2_Q4_CALIB_SPLIT,
    STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
    STAGE22_1B_V2_SPEC_ID,
    verify_disjoint_physical_root_splits,
)
from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import (
    evaluate_1bt_hol_on_frozen_host_v2,
    run_frozen_host_paired_eval_v2,
    verify_runtime_bundle_tokenizer_binding,
)
from research.stage22_phys_1b_v2.frontend_1bt_v2 import (
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadataV2,
    PromptBlindPhysicalFrontend1BTV2,
    solve_sealed_table_rule_host,
)
from research.stage22_phys_1b_v2.panels_1bt_hol import (
    ALL_PANELS_1BT_V2,
    build_1bt_hol_suite,
    build_shared_panels_for_cell_v2,
)
from research.stage22_stats_v2 import (
    STATS_V2_SPEC_ID,
)
from research.stage22_stats_v2.multiseed_and_power_sim import (
    Confirm128PowerConfig,
    evaluate_multiseed_b_condition,
    exact_binomial_gate_calibration,
    exact_shared_root_betabinomial_calibration,
)
from research.stage22_stats_v2.paired_nonzero_inference import (
    CERT_OUTWARD_METHOD,
    clopper_pearson_bounds,
    evaluate_hol_paired_root_family,
    evaluate_independent_control_events,
    evaluate_primary_k2_family,
)

from . import (
    Q0_DIAGNOSTIC_OPT_IN_MODE,
    Q0_DIAGNOSTIC_VERDICTS,
    Q0_MAX_B_GOLD_A_T2_COUNT_32,
    Q0_MIN_LEGAL_WRONG_A_COUNT_32,
    Q0_MIN_RESCUE_A_FRAC,
    Q0_SIGN_PROBE_STEPS,
    Q3_AD0R_EXPECTED_N_ROOTS,
    Q3_AD0R_SEEDS,
    Q3_AS1_MAX_SAME_PRED_RATE,
    Q3_AS1_MAX_TAIL16_SINGLE_ANS,
    Q3_AS1_MIN_DROP,
    Q3_AS1_MIN_GOLD_LOGIT_DELTA,
    Q3_AS1_MIN_PHASE_DEN,
    Q3_AS1_MIN_PHASE_NUM,
    Q3_AS1_MIN_STRICT_DEN,
    Q3_AS1_MIN_STRICT_NUM,
    Q3_AS2_EXPECTED_B2_N,
    Q3_AS2_EXPECTED_CF64_N,
    Q3_AS2_EXPECTED_CTRL_N,
    Q3_AS2_EXPECTED_NONDEG64_N,
    Q3_AS2_EXPECTED_T12_N,
    Q4_ALLOWED_CODECS_3ARM,
    Q4_BANNED_CODEC_ALIASES,
    Q4_COLON_PROMOTE_A_DELTA_PP,
    Q4_COLON_PROMOTE_ERR_A_REL_DROP,
    Q4_COMPACT_PARITY_MAX_DROP_VS_BASE352_64,
    Q4_TORACLE_MAX_DROP_VS_10DB_64,
    Q4_TORACLE_MIN_HITS_64,
    Q4_TORACLE_SNR_GRID_DB,
    Q5_BLIND64_STATUS,
    Q5_CLEAN_G_RAD,
    Q5_CLEAN_SNR_DB,
    Q5_DEGRADED_G_RAD,
    Q5_DEGRADED_SNR_DB,
    Q5_DELTA_MIN_DEGRADED,
    Q5_DELTA_NI_BLIND64,
    Q5_DELTA_NI_PUB128,
    Q5_EXPECTED_CONTROL_MODES,
    Q5_PREREGISTERED_LIVE_CTRL_N,
    Q5_PREREGISTERED_LIVE_FRONTENDS,
    Q5_PREREGISTERED_LIVE_N_ROOTS,
    Q5_PREREGISTERED_LIVE_PANELS,
    WAVEB_CLI_STAGE_CHOICES,
    WAVEB_EXECUTION_MODES,
    WAVEB_GLUE_SCHEMA_VERSION,
    WAVEB_GLUE_SPEC_ID,
    WAVEB_STAGES,
    read_json,
    sha256_bytes,
    sha256_file,
    write_finite_json_lf,
)


# ---------------------------------------------------------------------------
# Cross-Package Policy Guards & Fail-Closed Helpers
# ---------------------------------------------------------------------------

def _assert_mock_cpu_only(*, mock: bool, device: str) -> None:
    if mock and str(device).strip().lower().startswith("cuda"):
        raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA device")


def check_ruling_h6_flag_mapping() -> dict[str, Any]:
    """Reconcile and verify the distinct P0_act / q_gate flag semantics across packages.

    - `stage22_host_1a_v2`: `p0_act_active_q_only=True` REQUIRES `isolate_q_gate=True`.
    - `stage22_l4_engine`:  `compact_q_only=True` REQUIRES `isolate_q_gate=False`.
    """
    validate_q_gate_flags(p0_act_active_q_only=True, isolate_q_gate=True)
    validate_qproj_flags(compact_q_only=True, isolate_q_gate=False)
    host_rslora = rslora_scaling_v2(16)
    strict_rs = strict_rslora_scaling(16)
    if not math.isclose(host_rslora, 1.0, abs_tol=1e-12) or not math.isclose(strict_rs, 1.0, abs_tol=1e-12):
        raise RuntimeError(f"rsLoRA scaling mismatch at r=16: host={host_rslora}, strict={strict_rs}")
    return {
        "host_1a_v2_p0_act_flags": {"p0_act_active_q_only": True, "isolate_q_gate": True},
        "l4_engine_p0_act_flags": {"compact_q_only": True, "isolate_q_gate": False},
        "rslora_scaling_r16_host_v2": host_rslora,
        "rslora_scaling_r16_parity_strict": strict_rs,
        "verified": True,
    }


def validate_q4_codec_allowlist(codecs: Sequence[str], *, target: str = "1B-T") -> tuple[str, ...]:
    """Hard-ban `alpha63` aliases and verify every codec against `stage22_codecs_v2` target gate."""
    cleaned = tuple(str(c).strip() for c in codecs if str(c).strip())
    if not cleaned:
        raise ValueError("Q4 codec list must be non-empty")
    out: list[str] = []
    for c in cleaned:
        if c.lower() in {b.lower() for b in Q4_BANNED_CODEC_ALIASES}:
            raise ValueError(
                f"Codec {c!r} is HARD-BANNED ({S22V2_DISQUALIFICATION_TAG_ALPHA63}) "
                f"for Q4/1B-T/blind64 primary matrix"
            )
        validate_codec_for_target(c, target=target, allow_disqualified_negctrl=False)
        out.append(c)
    return tuple(out)


def evaluate_dual_t_oracle_gate(
    *,
    hits_0db: int,
    hits_5db: int,
    hits_10db: int,
    n_roots: int = 64,
) -> dict[str, Any]:
    """Dot #58 Amendment #1 dual `T_ORACLE` gate (TWO DISTINCT conditions!).

    At `n_roots = 64`:
      - Condition 1 (absolute floor): `hits_0db >= 58` AND `hits_5db >= 58`.
      - Condition 2 (relative drop vs 10 dB): `hits_10db - hits_0db <= 3` AND `hits_10db - hits_5db <= 3`.
        (If `hits_10db == 64`, minimum required at 0 dB and 5 dB is `61/64`, NOT `58/64`!)
    """
    n = int(n_roots)
    if n < 1:
        raise ValueError(f"n_roots must be >= 1, got {n}")
    for lbl, val in (("0dB", hits_0db), ("5dB", hits_5db), ("10dB", hits_10db)):
        if not (0 <= int(val) <= n):
            raise ValueError(f"hits_{lbl}={val} out of [0, {n}]")

    h0, h5, h10 = int(hits_0db), int(hits_5db), int(hits_10db)
    if n == 64:
        min_abs = Q4_TORACLE_MIN_HITS_64
        max_drop = Q4_TORACLE_MAX_DROP_VS_10DB_64
    else:
        min_abs = int(math.ceil(float(Q4_TORACLE_MIN_HITS_64) * float(n) / 64.0))
        max_drop = int(math.floor(float(Q4_TORACLE_MAX_DROP_VS_10DB_64) * float(n) / 64.0))

    drop_0 = h10 - h0
    drop_5 = h10 - h5
    abs_0_ok = h0 >= min_abs
    abs_5_ok = h5 >= min_abs
    rel_0_ok = drop_0 <= max_drop
    rel_5_ok = drop_5 <= max_drop
    abs_ok = abs_0_ok and abs_5_ok
    rel_ok = rel_0_ok and rel_5_ok
    passed = abs_ok and rel_ok

    return {
        "gate_spec": "DOT58_AMEND1_DUAL_TORACLE",
        "two_conditions_distinct": True,
        "n_roots": n,
        "hits_0db": h0,
        "hits_5db": h5,
        "hits_10db": h10,
        "min_abs_hits_required": min_abs,
        "max_drop_vs_10db_allowed": max_drop,
        "effective_min_hits_0db": max(min_abs, h10 - max_drop),
        "effective_min_hits_5db": max(min_abs, h10 - max_drop),
        "drop_0db_vs_10db": drop_0,
        "drop_5db_vs_10db": drop_5,
        "abs_floor_0db_passed": abs_0_ok,
        "abs_floor_5db_passed": abs_5_ok,
        "abs_floor_passed": abs_ok,
        "rel_drop_0db_passed": rel_0_ok,
        "rel_drop_5db_passed": rel_5_ok,
        "rel_drop_passed": rel_ok,
        "passed": passed,
    }


def evaluate_as1_strict_6_intersection(audit: Mapping[str, Any]) -> dict[str, Any]:
    """Verify Dot #58 Amendment #3 strict 6-condition intersection alongside W01 gate verdict.

    Returns `PASS_SIGNAL_GROUNDED` iff integrity + all 6 signal-grounding conditions hold:
      1. `signal_causal_drop >= 0.30`
      2. `gold_logit_delta >= 1.0`
      3. `same_pred_despite_shuffle_rate < 0.50`
      4. `PHASE >= 5/8`
      5. `strict >= 10/40`
      6. `tail16_single_ans <= 0.45`
    `FORMAT_INIT_ONLY` NEVER issues a downstream ticket.
    """
    w01_verdict = evaluate_a_s1_gate_v2(dict(audit))
    shuf = audit.get("matched_signal_shuffle", {})
    full_m = audit.get("full_pair_metrics", {})
    phase_rec = full_m.get("by_flow", {}).get("PHASE", {})

    drop = float(shuf.get("signal_causal_drop", -1.0))
    gold_delta = float(audit.get("gold_logit_delta", -1.0))
    same_pred = float(shuf.get("same_pred_despite_shuffle_rate", 1.0))
    phase_cnt = int(phase_rec.get("strict_pair", audit.get("phase_strict_pair_count", 0)))
    phase_n = max(1, int(phase_rec.get("n", audit.get("phase_n_pairs", Q3_AS1_MIN_PHASE_DEN))))
    strict_cnt = int(full_m.get("strict_pair_count", audit.get("strict_pair_count", 0)))
    strict_n = max(1, int(full_m.get("n_pairs", audit.get("n_pairs", Q3_AS1_MIN_STRICT_DEN))))
    tail16 = audit.get("tail16_single_ans")

    cond_6 = {
        "drop_ge_0p30": math.isfinite(drop) and drop >= Q3_AS1_MIN_DROP,
        "gold_logit_delta_ge_1p0": math.isfinite(gold_delta) and gold_delta >= Q3_AS1_MIN_GOLD_LOGIT_DELTA,
        "same_pred_lt_0p50": math.isfinite(same_pred) and same_pred < Q3_AS1_MAX_SAME_PRED_RATE,
        "phase_ge_5_of_8": (phase_cnt >= Q3_AS1_MIN_PHASE_NUM)
        if phase_n == Q3_AS1_MIN_PHASE_DEN
        else ((phase_cnt / float(phase_n)) >= (float(Q3_AS1_MIN_PHASE_NUM) / float(Q3_AS1_MIN_PHASE_DEN))),
        "strict_ge_10_of_40": (strict_cnt >= Q3_AS1_MIN_STRICT_NUM)
        if strict_n == Q3_AS1_MIN_STRICT_DEN
        else ((strict_cnt / float(strict_n)) >= (float(Q3_AS1_MIN_STRICT_NUM) / float(Q3_AS1_MIN_STRICT_DEN))),
        "tail16_single_ans_le_0p45": (
            tail16 is not None and math.isfinite(float(tail16)) and float(tail16) <= Q3_AS1_MAX_TAIL16_SINGLE_ANS
        ),
    }
    ok_6 = all(cond_6.values())
    passed = bool(w01_verdict["passed"] and ok_6)
    status = "PASS_SIGNAL_GROUNDED" if passed else "FORMAT_INIT_ONLY"
    return {
        "passed": passed,
        "status": status,
        "equivariance_status": "GROUNDED" if passed else "VACUOUS_SIGNAL_BLIND",
        "downstream_ticket_issued": passed,
        "intersection_6_conditions": cond_6,
        "all_6_conditions_met": ok_6,
        "w01_gate_verdict": w01_verdict,
    }


def guard_no_d0r_to_s2_leak(source_ckpt_path: Path, *, expect_mock: bool) -> dict[str, Any]:
    """Fail-closed guard guaranteeing `A-S2` launches ONLY from `a_s1`, NEVER from `a_d0r`."""
    ckpt = load_verified_v2_checkpoint(
        source_ckpt_path,
        expected_stage="a_s1",
        expect_mock=expect_mock,
        forbid_stage="a_d0r",
    )
    return ckpt


def _extract_a_s2_gate_dict(s2_receipt: Mapping[str, Any]) -> Mapping[str, Any] | None:
    """Read the real A-S2 gate dict emitted by `cmd_run_a_s2_v2` (`a_s2_gate_verdict` or `a_s2_gate`)."""
    raw = s2_receipt.get("a_s2_gate_verdict")
    if raw is None and "a_s2_gate" in s2_receipt:
        raw = s2_receipt.get("a_s2_gate")
    return raw if isinstance(raw, Mapping) else None


def _is_finite_number(val: Any) -> bool:
    if isinstance(val, bool) or val is None:
        return False
    try:
        return math.isfinite(float(val))
    except (TypeError, ValueError):
        return False


def _call_with_supported_kwargs(fn: Any, /, *args: Any, **kwargs: Any) -> Any:
    """Invoke `fn` forwarding optional kwargs (e.g. `use_prefix_cache`) only when supported."""
    try:
        sig = inspect.signature(fn)
    except (TypeError, ValueError):
        return fn(*args, **kwargs)
    params = sig.parameters
    if any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params.values()):
        return fn(*args, **kwargs)
    filtered = {k: v for k, v in kwargs.items() if k in params}
    return fn(*args, **filtered)


def _q14_c1_to_c5_passed(q14: Mapping[str, Any]) -> bool:
    """Check whether Q14 criteria C1..C5 all passed (sufficient for `BATCHED_B4_UNCACHED`)."""
    if q14.get("c1_to_c5_passed") is False or q14.get("c1_to_c5_ok") is False:
        return False
    if q14.get("c1_to_c5_passed") is True or q14.get("c1_to_c5_ok") is True:
        return True
    if q14.get("passed") is True:
        return True
    crit = q14.get("criteria")
    if isinstance(crit, Mapping):
        c15 = [
            v
            for k, v in crit.items()
            if isinstance(k, str)
            and len(k) >= 2
            and k[0] in ("1", "2", "3", "4", "5")
            and k[1] == "_"
            and isinstance(v, Mapping)
        ]
        if len(c15) >= 5:
            return all(v.get("passed") is True for v in c15)
    return False


def _render_q4_query_for_codec(
    query: Any,
    aliases: Sequence[str],
    codec_name: str,
) -> tuple[Any, str]:
    """Render CANON-v1 user suffix for V2 compact codecs while keeping V1 immutable for `base352`."""
    if codec_name == "base352" or _format_s22a_user_suffix_canon_v1 is None:
        return query, S22V2_SUFFIX_V1_SPEC_ID
    alias_to_slot = {str(a): int(i) for i, a in enumerate(aliases)}
    opts_line = ";".join(f"{ltr}={val}" for ltr, val in query.option_map)
    is_sealed = bool(getattr(query, "is_sealed", False)) or ("Registry:" in str(query.user_suffix))
    canon_suffix = _format_s22a_user_suffix_canon_v1(
        is_sealed=is_sealed,
        alias_to_slot=alias_to_slot,
        expr=str(query.expr),
        opts_line=opts_line,
        spec_id=S22V2_SUFFIX_CANON_SPEC_ID,
        canonicalize_expr_arrows=True,
    )
    return _dc_replace(query, user_suffix=canon_suffix), S22V2_SUFFIX_CANON_SPEC_ID


def _export_champion_lora_only(src_ckpt: Path, dst_ckpt: Path) -> bool:
    """Export lightweight LoRA-only `.pt` (~10 MiB, stripping optimizer state) for Checkpoint Vault."""
    if not src_ckpt.is_file():
        return False
    payload = torch.load(src_ckpt, map_location="cpu", weights_only=False)
    if not isinstance(payload, dict) or "lora_state" not in payload:
        return False
    slim = dict(payload)
    slim["optimizer_state"] = None
    slim["weighter_state"] = None
    slim["wsd_state"] = None
    slim["rng_torch_cpu"] = None
    slim["history"] = []
    slim["lora_only_export"] = True
    dst_ckpt.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst_ckpt.with_name(f".{dst_ckpt.name}.tmp")
    torch.save(slim, tmp)
    os.replace(tmp, dst_ckpt)
    return True


def _extract_t_oracle_rates_for_parity(arm: Mapping[str, Any]) -> tuple[dict[str, float], int] | None:
    """Extract normalized T_ORACLE hit rates across `{10dB, 5dB, 0dB}` for `-2/64` parity comparison."""
    gate = arm.get("dual_t_oracle_gate")
    gate_map = gate if isinstance(gate, Mapping) else {}
    l1 = arm.get("layer1_physical_oracle_table")
    l1_map = l1 if isinstance(l1, Mapping) else {}
    raw_n = gate_map.get("n_roots") or l1_map.get("n_roots_per_snr")
    n_roots = int(raw_n) if (isinstance(raw_n, int) and not isinstance(raw_n, bool) and raw_n > 0) else 64

    hits = arm.get("t_oracle_hits_by_snr")
    rates: dict[str, float] = {}
    if isinstance(hits, Mapping):
        for snr_key in ("10dB", "5dB", "0dB"):
            val = hits.get(snr_key)
            if _is_finite_number(val):
                rates[snr_key] = float(val) / float(n_roots)
    if not rates:
        for snr_key, g_key in (("10dB", "hits_10db"), ("5dB", "hits_5db"), ("0dB", "hits_0db")):
            val = gate_map.get(g_key)
            if _is_finite_number(val):
                rates[snr_key] = float(val) / float(n_roots)
    if not rates:
        return None
    return rates, n_roots


def select_q4_winning_codec(
    arm_metrics: Mapping[str, Mapping[str, Any]],
    *,
    require_matched_base352_parity: bool = False,
) -> dict[str, Any]:
    """Deterministic Q4 codec promotion rule among validated signed-decimal arms only.

    - Hard-rejects any `alpha63` alias.
    - Requires passing A-S1/A-S2 qualification (not blocked) AND Dot #58 dual `T_ORACLE` gate
      (`>=58/64 & <=3/64 drop vs 10 dB`).
    - Enforces `-2/64` compact-codec parity guard vs `base352` across ALL required SNRs
      `("10dB", "5dB", "0dB")` on matched root counts (`base_n == c_n`):
      - Clearly separates `MATCHED_PARITY_VERIFIED_VS_PASSED_BASE352`,
        `MATCHED_COMPARISON_BEAT_FAILED_BASE352`, and incomparable/missing `base352` states
        (NEVER conflating `evaluated=False` with verified `-2/64` parity!).
      - When `require_matched_base352_parity=True` (default in `run_stage_q4`), any compact
        arm lacking complete matched-root `base352` SNR counts is blocked fail-closed.
    - Promotes `arrow_colon_209` over `dense_signed_no_delim_155` iff measured `A_exact >= +3 pp`
      or measured `u>v ERR_A` drops `>= 30%`; NEVER promotes on missing (`None`) data.
    """
    for name in arm_metrics:
        if name.lower() in {b.lower() for b in Q4_BANNED_CODEC_ALIASES}:
            raise ValueError(f"Refusing to select banned codec {name!r} as Q4 winner")

    passing = [
        name
        for name, m in arm_metrics.items()
        if (not bool(m.get("a_s1_blocked", False)))
        and (not bool(m.get("a_s2_blocked", False)))
        and bool(m.get("dual_t_oracle_gate", {}).get("passed", False))
    ]
    if not passing:
        return {
            "winner": None,
            "reason": "NO_SIGNED_DECIMAL_ARM_PASSED_DUAL_T_ORACLE_GATE",
            "passing_arms": [],
            "promotion_rule": "FAIL_CLOSED_NONE",
            "compact_qualification_mode": "NO_PASSING_ARM",
        }

    # `-2/64` compact-codec parity guard against `base352` across ALL 3 required SNRs on matched roots
    required_snrs = ("10dB", "5dB", "0dB")
    max_drop_frac = float(Q4_COMPACT_PARITY_MAX_DROP_VS_BASE352_64) / 64.0
    base352_present = "base352" in arm_metrics
    base352_passed = "base352" in passing
    base_rates_info = (
        _extract_t_oracle_rates_for_parity(arm_metrics["base352"])
        if base352_present
        else None
    )
    base_has_all_snrs = bool(
        base_rates_info is not None
        and all(k in base_rates_info[0] for k in required_snrs)
        and int(base_rates_info[1]) > 0
    )
    parity_audit: dict[str, Any] = {
        "max_allowed_drop_vs_base352_64": int(Q4_COMPACT_PARITY_MAX_DROP_VS_BASE352_64),
        "max_allowed_drop_rate": max_drop_frac,
        "required_snrs": list(required_snrs),
        "require_matched_base352_parity": bool(require_matched_base352_parity),
        "base352_present": base352_present,
        "base352_passed_dual_gate": base352_passed,
        "base352_has_complete_snr_counts": base_has_all_snrs,
        "base352_comparable": False,
        "matched_root_count_64": False,
        "evaluated": False,
        "compact_arms": {},
    }
    eligible_passing = list(passing)
    compact_passing = [c for c in passing if c != "base352"]
    any_compact_blocked_incomparable = False
    for cname in compact_passing:
        c_info = _extract_t_oracle_rates_for_parity(arm_metrics[cname])
        c_has_all_snrs = bool(
            c_info is not None and all(k in c_info[0] for k in required_snrs) and int(c_info[1]) > 0
        )
        matched_comparable = bool(
            base_has_all_snrs
            and c_has_all_snrs
            and base_rates_info is not None
            and c_info is not None
            and int(base_rates_info[1]) == int(c_info[1])
        )
        if matched_comparable and base_rates_info is not None and c_info is not None:
            base_rates, base_n = base_rates_info
            c_rates, c_n = c_info
            parity_audit["evaluated"] = True
            parity_audit["base352_comparable"] = True
            parity_audit["matched_root_count_64"] = bool(int(base_n) == 64 and int(c_n) == 64)
            drops_by_snr = {k: round(base_rates[k] - c_rates[k], 6) for k in required_snrs}
            max_drop_obs = max(base_rates[k] - c_rates[k] for k in required_snrs)
            within_parity = bool(max_drop_obs <= max_drop_frac + 1e-12)
            parity_audit["compact_arms"][cname] = {
                "comparable": True,
                "base_n_roots": int(base_n),
                "compact_n_roots": int(c_n),
                "matched_root_count_64": bool(int(base_n) == 64 and int(c_n) == 64),
                "base352_passed_dual_gate": base352_passed,
                "drops_vs_base352_by_snr": drops_by_snr,
                "max_drop_rate": round(float(max_drop_obs), 6),
                "within_2_of_64_parity": within_parity,
            }
            if not within_parity:
                eligible_passing.remove(cname)
        else:
            parity_audit["compact_arms"][cname] = {
                "comparable": False,
                "base_n_roots": int(base_rates_info[1]) if base_rates_info is not None else None,
                "compact_n_roots": int(c_info[1]) if c_info is not None else None,
                "matched_root_count_64": False,
                "base352_passed_dual_gate": base352_passed,
                "reason": "MISSING_OR_MISMATCHED_REQUIRED_SNR_COUNTS_VS_BASE352",
                "within_2_of_64_parity": None,
            }
            if require_matched_base352_parity:
                any_compact_blocked_incomparable = True
                eligible_passing.remove(cname)

    if not eligible_passing:
        return {
            "winner": None,
            "reason": (
                "Compact arm(s) passed standalone dual T_ORACLE, but matched-root base352 "
                "SNR counts across {10dB,5dB,0dB} were unavailable or mismatched "
                "(require_matched_base352_parity=True failed closed)"
                if any_compact_blocked_incomparable
                else "NO_ELIGIBLE_SIGNED_DECIMAL_ARM_AFTER_PARITY_GUARD"
            ),
            "passing_arms": sorted(passing),
            "promotion_rule": (
                "FAIL_CLOSED_BASE352_INCOMPARABLE"
                if any_compact_blocked_incomparable
                else "FAIL_CLOSED_NONE"
            ),
            "compact_qualification_mode": (
                "BLOCKED_BASE352_INCOMPARABLE_MISSING_MATCHED_COUNTS"
                if any_compact_blocked_incomparable
                else "NO_ELIGIBLE_ARM"
            ),
            "compact_parity_guard": parity_audit,
        }

    def _compact_qual_mode(winner_name: str) -> str:
        if winner_name == "base352":
            return "BASE352_REFERENCE_WINNER"
        c_row = parity_audit["compact_arms"].get(winner_name, {})
        if bool(c_row.get("comparable")) and bool(c_row.get("within_2_of_64_parity")):
            return (
                "MATCHED_PARITY_VERIFIED_VS_PASSED_BASE352"
                if base352_passed
                else "MATCHED_COMPARISON_BEAT_FAILED_BASE352"
            )
        return "UNCOMPARED_STANDALONE_COMPACT_NO_PARITY_VERIFICATION"

    if "arrow_colon_209" in eligible_passing and "dense_signed_no_delim_155" in eligible_passing:
        col = arm_metrics["arrow_colon_209"]
        den = arm_metrics["dense_signed_no_delim_155"]
        a_col = col.get("a_exact")
        a_den = den.get("a_exact")
        err_col = col.get("u_gt_v_err_a")
        err_den = den.get("u_gt_v_err_a")

        a_delta: float | None = None
        if _is_finite_number(a_col) and _is_finite_number(a_den):
            a_delta = float(a_col) - float(a_den)

        rel_err_drop: float | None = None
        if _is_finite_number(err_col) and _is_finite_number(err_den) and float(err_den) > 0.0:
            rel_err_drop = (float(err_den) - float(err_col)) / float(err_den)

        promote_a = (a_delta is not None) and (a_delta >= Q4_COLON_PROMOTE_A_DELTA_PP)
        promote_err = (rel_err_drop is not None) and (rel_err_drop >= Q4_COLON_PROMOTE_ERR_A_REL_DROP)
        if promote_a or promote_err:
            return {
                "winner": "arrow_colon_209",
                "reason": (
                    f"arrow_colon_209 promoted: a_delta={a_delta}, "
                    f"u_gt_v_err_a_rel_drop={rel_err_drop}"
                ),
                "passing_arms": sorted(passing),
                "promotion_rule": "COLON209_OVER_DENSE155",
                "compact_qualification_mode": _compact_qual_mode("arrow_colon_209"),
                "a_delta": a_delta,
                "u_gt_v_err_a_rel_drop": rel_err_drop,
                "compact_parity_guard": parity_audit,
            }
        if a_delta is None and rel_err_drop is None:
            reason = (
                "dense_signed_no_delim_155 retained "
                "(missing a_exact/u_gt_v_err_a; no promotion on missing data)"
            )
            rule = "DENSE155_MISSING_FIELDS_NO_PROMOTION"
        else:
            reason = (
                f"dense_signed_no_delim_155 retained (tie/shorter): a_delta={a_delta}, "
                f"u_gt_v_err_a_rel_drop={rel_err_drop}"
            )
            rule = "DENSE155_TIE_DEFAULT"
        return {
            "winner": "dense_signed_no_delim_155",
            "reason": reason,
            "passing_arms": sorted(passing),
            "promotion_rule": rule,
            "compact_qualification_mode": _compact_qual_mode("dense_signed_no_delim_155"),
            "a_delta": a_delta,
            "u_gt_v_err_a_rel_drop": rel_err_drop,
            "compact_parity_guard": parity_audit,
        }

    for pref in ("dense_signed_no_delim_155", "arrow_colon_209", "base352"):
        if pref in eligible_passing:
            if pref == "base352" and len(eligible_passing) < len(passing):
                return {
                    "winner": "base352",
                    "reason": (
                        "base352 retained: compact V2 arm(s) trailed base352 by > 2/64 "
                        "or lacked matched base352 comparison under Q4 compact-codec parity guard"
                    ),
                    "passing_arms": sorted(passing),
                    "promotion_rule": "BASE352_COMPACT_PARITY_GUARD_FALLBACK",
                    "compact_qualification_mode": _compact_qual_mode("base352"),
                    "compact_parity_guard": parity_audit,
                }
            return {
                "winner": pref,
                "reason": f"Selected highest-priority passing signed-decimal codec {pref!r}",
                "passing_arms": sorted(passing),
                "promotion_rule": "PRIORITY_PASSING_ARM",
                "compact_qualification_mode": _compact_qual_mode(pref),
                "compact_parity_guard": parity_audit,
            }
    fb = sorted(eligible_passing)[0]
    return {
        "winner": fb,
        "reason": "Selected first passing validated codec",
        "passing_arms": sorted(passing),
        "promotion_rule": "FALLBACK_PASSING_ARM",
        "compact_qualification_mode": _compact_qual_mode(fb),
        "compact_parity_guard": parity_audit,
    }


def _execution_mode_params_for(exec_mode: str) -> dict[str, Any]:
    if exec_mode == "BATCHED_CACHED":
        return {
            "selected_micro_batch_size": 4,
            "micro_batch_size": 4,
            "use_prefix_cache": True,
            "use_batched_kernel": True,
            "use_batched_decode": True,
        }
    if exec_mode == "BATCHED_B4_UNCACHED":
        return {
            "selected_micro_batch_size": 4,
            "micro_batch_size": 4,
            "use_prefix_cache": False,
            "use_batched_kernel": True,
            "use_batched_decode": False,
        }
    if exec_mode == "SERIAL_B1_UNCACHED":
        return {
            "selected_micro_batch_size": 1,
            "micro_batch_size": 1,
            "use_prefix_cache": False,
            "use_batched_kernel": False,
            "use_batched_decode": False,
        }
    raise RuntimeError(f"Unknown execution_mode_locked={exec_mode!r}")


def _check_backend_lock(
    out_dir: Path,
    current_backend_dict: Mapping[str, Any],
    *,
    stage_id: str,
    mock: bool = False,
) -> dict[str, Any]:
    """Fail-closed Q1 ticket & backend_tuple lock check before any downstream paid call.

    In live mode (`not mock`), missing, failed, mock, synthetic-toy, uncertified, or
    backend-mismatched Q1 receipts raise `RuntimeError` immediately. Never defaults to
    `BATCHED_CACHED` when `q1/q1_receipt.json` is absent.
    """
    q1_path = out_dir / "q1" / "q1_receipt.json"
    if not q1_path.is_file():
        raise RuntimeError(
            f"Missing required Q1 receipt ({q1_path.name}) before stage={stage_id}; "
            "live and resumed execution fail closed with zero default execution mode"
        )
    q1 = read_json(q1_path)

    if q1.get("passed") is not True:
        raise RuntimeError(f"Q1 receipt did not pass (passed={q1.get('passed')!r}) before stage={stage_id}")
    if q1.get("downstream_ticket_issued") is not True:
        raise RuntimeError(
            f"Q1 receipt issued no downstream ticket (downstream_ticket_issued="
            f"{q1.get('downstream_ticket_issued')!r}) before stage={stage_id}"
        )

    q1_is_mock = q1.get("is_mock")
    if not mock and q1_is_mock is not False:
        raise RuntimeError(
            f"Live stage={stage_id} rejected Q1 receipt with is_mock={q1_is_mock!r} (must be False)"
        )
    if mock and q1_is_mock is not True:
        raise RuntimeError(
            f"Mock stage={stage_id} rejected Q1 receipt with is_mock={q1_is_mock!r} (must be True)"
        )

    q14 = q1.get("q14_strict_6criterion_cert")
    if not isinstance(q14, Mapping):
        raise RuntimeError(f"Q1 receipt missing q14_strict_6criterion_cert dict before stage={stage_id}")
    if q14.get("host_model_verified") is not True:
        raise RuntimeError(
            f"Q1 q14_strict_6criterion_cert.host_model_verified is not True before stage={stage_id}"
        )
    if q14.get("is_synthetic_toy") is True or q1.get("is_synthetic_toy") is True:
        raise RuntimeError(
            f"Q1 receipt used synthetic CPU toy instead of real loaded host before stage={stage_id}"
        )

    exec_mode = q1.get("execution_mode_locked")
    if exec_mode not in WAVEB_EXECUTION_MODES:
        raise RuntimeError(
            f"Q1 execution_mode_locked={exec_mode!r} is invalid before stage={stage_id}; "
            f"expected one of {WAVEB_EXECUTION_MODES}"
        )
    if exec_mode == "BATCHED_CACHED" and q14.get("passed") is not True:
        raise RuntimeError(
            f"Q1 locked BATCHED_CACHED without passing 6-criterion host cert before stage={stage_id}"
        )
    if exec_mode == "BATCHED_B4_UNCACHED":
        c15_ok = bool(_q14_c1_to_c5_passed(q14) or q1.get("c1_to_c5_passed") is True)
        serial_verified = bool(
            q1.get("serial_reference_verified_uncached_unbatched") is True
            and q14.get("serial_reference_verified_uncached_unbatched", True) is True
        )
        if not (c15_ok and serial_verified):
            raise RuntimeError(
                f"Q1 BATCHED_B4_UNCACHED lock requires C1..C5 pass and "
                f"serial_reference_verified_uncached_unbatched=True before stage={stage_id}"
            )
    if exec_mode == "SERIAL_B1_UNCACHED":
        serial_verified = bool(
            q1.get("serial_reference_verified_uncached_unbatched") is True
            and q14.get("serial_reference_verified_uncached_unbatched", True) is True
        )
        if not serial_verified:
            raise RuntimeError(
                f"Q1 SERIAL_B1_UNCACHED fallback lacks serial_reference_verified_uncached_unbatched=True "
                f"before stage={stage_id}"
            )

    from research.stage22_l4_engine.l4_accel_primitives import BackendTuple

    bt_fields = ("torch", "cuda", "triton", "fla", "causal_conv1d", "gpu_name", "sm_arch")
    raw_q1_bt = q1.get("backend_tuple")
    if not isinstance(raw_q1_bt, Mapping):
        raise RuntimeError(f"Q1 receipt missing backend_tuple before stage={stage_id}")
    q1_bt_dict = dict(raw_q1_bt)
    if q1_bt_dict.get("tf32_enabled", False) is not False:
        raise RuntimeError(f"Q1 backend_tuple violated TF32=False lock at waveb_{stage_id}")
    if dict(current_backend_dict).get("tf32_enabled", False) is not False:
        raise RuntimeError(f"Current backend_tuple violated TF32=False lock at waveb_{stage_id}")
    ref_bt = BackendTuple(**{k: q1_bt_dict[k] for k in bt_fields})
    cur_bt = BackendTuple(**{k: current_backend_dict[k] for k in bt_fields})
    assert_backend_tuple_match(ref_bt, cur_bt)

    locked_params = _execution_mode_params_for(str(exec_mode))
    return {
        "q1_receipt_found": True,
        "q1_ticket_verified": True,
        "backend_matched": True,
        "backend_tuple_sha256": str(q1.get("backend_tuple_sha256") or ref_bt.digest_sha256()),
        "execution_mode_locked": str(exec_mode),
        "execution_mode_params": locked_params,
        "serial_reference_verified_uncached_unbatched": bool(
            q1.get("serial_reference_verified_uncached_unbatched", False)
        ),
    }


def _resolve_eos_token_id_safe(tokenizer: Any) -> int | None:
    """Safely extract primary `<|im_end|>` / EOS token ID without mutating tokenizer state."""
    if hasattr(tokenizer, "token_to_id"):
        try:
            im_end = tokenizer.token_to_id("<|im_end|>")
            if isinstance(im_end, int) and not isinstance(im_end, bool) and im_end >= 0:
                return int(im_end)
        except Exception:
            pass
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        try:
            im_end = tokenizer.convert_tokens_to_ids("<|im_end|>")
            if isinstance(im_end, int) and not isinstance(im_end, bool) and im_end >= 0:
                return int(im_end)
        except Exception:
            pass
    raw_eos = getattr(tokenizer, "eos_token_id", None)
    if isinstance(raw_eos, int) and not isinstance(raw_eos, bool) and raw_eos >= 0:
        return int(raw_eos)
    return None


def _encode_ids_generic(tokenizer: Any, text: str) -> list[int]:
    """Encode text into integer token IDs for both `tokenizers.Tokenizer` and HF/mock tokenizers."""
    try:
        out = tokenizer.encode(text, add_special_tokens=False)
    except TypeError:
        out = tokenizer.encode(text)
    if hasattr(out, "ids"):
        return [int(x) for x in out.ids]
    return [int(x) for x in out]


def _extract_tokenizer_binding_metadata(
    tokenizer: Any,
    tok_meta_raw: Mapping[str, Any] | None,
    codec_name: str,
) -> dict[str, Any]:
    """Capture tokenizer digest, vocab size, EOS ID, and deterministic codec-splice token SHA-256."""
    meta = tok_meta_raw if isinstance(tok_meta_raw, Mapping) else {}
    raw_sha = meta.get("tokenizer_json_sha256")
    if raw_sha is None:
        raw_sha = getattr(tokenizer, "tokenizer_json_sha256", None)
    tok_sha = str(raw_sha).strip() if isinstance(raw_sha, str) and raw_sha.strip() else None

    vocab_size: int | None = None
    raw_vs = meta.get("vocab_size")
    if isinstance(raw_vs, int) and not isinstance(raw_vs, bool) and raw_vs > 0:
        vocab_size = int(raw_vs)
    elif hasattr(tokenizer, "get_vocab_size"):
        try:
            vs = tokenizer.get_vocab_size()
            if isinstance(vs, int) and not isinstance(vs, bool) and vs > 0:
                vocab_size = int(vs)
        except Exception:
            pass
    elif hasattr(tokenizer, "vocab_size"):
        vs = getattr(tokenizer, "vocab_size", None)
        if isinstance(vs, int) and not isinstance(vs, bool) and vs > 0:
            vocab_size = int(vs)

    raw_eos = meta.get("eos_token_id")
    if isinstance(raw_eos, int) and not isinstance(raw_eos, bool) and raw_eos >= 0:
        eos_id: int | None = int(raw_eos)
    else:
        eos_id = _resolve_eos_token_id_safe(tokenizer)

    probe_state = generate_synthetic_snr_states(10.0, n_states=1, seed=2204)[0]
    rendered = render_signal_table(
        codec_name,
        probe_state,
        target="1B-T",
        allow_disqualified_negctrl=False,
        newline_wrapped=True,
    )
    splice_text = f"<iq_signal>{rendered.table_text}</iq_signal>"
    splice_ids = _encode_ids_generic(tokenizer, splice_text)
    splice_sha = sha256_bytes(",".join(str(i) for i in splice_ids).encode("ascii"))
    return {
        "tokenizer_json_sha256": tok_sha,
        "tokenizer_vocab_size": vocab_size,
        "tokenizer_eos_token_id": eos_id,
        "codec_splice_sha256": splice_sha,
        "codec_splice_token_count": int(len(splice_ids)),
    }


def _map_q1_mode_to_hol_mode(exec_mode: str) -> str:
    """Map Q1 locked execution mode to `evaluate_1bt_hol_on_frozen_host_v2` mode (fail closed).

    `BATCHED_B4_UNCACHED` MUST keep HOL strictly `SERIAL_NO_CACHE` (uncached serial decode).
    """
    if exec_mode == "BATCHED_CACHED":
        return "BATCHED_CACHED"
    if exec_mode in ("BATCHED_B4_UNCACHED", "SERIAL_B1_UNCACHED", "SERIAL_NO_CACHE"):
        return "SERIAL_NO_CACHE"
    raise RuntimeError(
        f"Unsupported Q1 execution_mode_locked={exec_mode!r} for HOL propagation; "
        "expected 'BATCHED_CACHED', 'BATCHED_B4_UNCACHED', 'SERIAL_B1_UNCACHED', or 'SERIAL_NO_CACHE'"
    )


def _verify_q0_advancement_gate(
    q0_rec_or_out_dir: Mapping[str, Any] | Path,
    *,
    mock: bool,
    allow_diagnostic_q0_no_ckpt: bool,
) -> tuple[bool, str]:
    """Enforce Dot #60/#61 Item #1: Q0 receipts are mandatory in live mode; diagnostic never auto-advances.

    Accepts either a parsed `q0_receipt.json` Mapping or `out_dir` (`Path`).
    Returns `(q0_scientific_ticket_issued, q0_advancement_mode)`.
    """
    if isinstance(q0_rec_or_out_dir, (str, Path)):
        q0_rec_path = Path(q0_rec_or_out_dir) / "q0" / "q0_receipt.json"
        if not q0_rec_path.is_file():
            if mock:
                return False, "MOCK_MODE"
            raise RuntimeError("Q1 live mode blocked: missing q0/q0_receipt.json")
        q0_rec = read_json(q0_rec_path)
    else:
        q0_rec = q0_rec_or_out_dir

    verdict = str(q0_rec.get("verdict", ""))
    if mock:
        if q0_rec.get("passed") is not True or verdict.startswith(("FAIL", "BLOCKED")):
            raise RuntimeError(f"Mock Q0 failed closed with verdict={verdict!r}")
        return False, "MOCK_MODE"

    if q0_rec.get("is_mock") is not False:
        raise RuntimeError(f"Live advancement rejected mock Q0 receipt (is_mock={q0_rec.get('is_mock')!r})")
    if q0_rec.get("passed") is not True or verdict.startswith(("FAIL", "BLOCKED")):
        raise RuntimeError(f"Live Q0 failed closed before Q1 (verdict={verdict!r})")
    if q0_rec.get("diagnostic_ok") is False:
        raise RuntimeError(f"Live Q0 diagnostic_ok=False blocks Q1 (verdict={verdict!r})")

    non_advancing_reasons: list[str] = []
    if q0_rec.get("authorized_to_advance") is not True:
        non_advancing_reasons.append(f"authorized_to_advance={q0_rec.get('authorized_to_advance')!r}")
    if q0_rec.get("is_diagnostic_only") is True:
        non_advancing_reasons.append("is_diagnostic_only=True")
    if q0_rec.get("downstream_ticket_issued") is not True:
        non_advancing_reasons.append(f"downstream_ticket_issued={q0_rec.get('downstream_ticket_issued')!r}")
    if q0_rec.get("full_q0_qualification_proven") is not True:
        non_advancing_reasons.append(
            f"full_q0_qualification_proven={q0_rec.get('full_q0_qualification_proven')!r}"
        )
    if verdict in Q0_DIAGNOSTIC_VERDICTS or verdict.startswith("DIAGNOSTIC_"):
        non_advancing_reasons.append(f"verdict={verdict!r}")

    if not non_advancing_reasons:
        return True, "FULL_Q0_ARCHIVED_CKPT_QUALIFIED"

    reason_txt = ", ".join(non_advancing_reasons)
    if not allow_diagnostic_q0_no_ckpt:
        raise RuntimeError(
            f"Q0 receipt is diagnostic-only and NOT authorized to advance live Q1..Q5 ({reason_txt}); "
            "pass --allow-diagnostic-q0-no-ckpt / --allow-q0-sign-probe-only only with explicit sign-off"
        )
    if q0_rec.get("diagnostic_ok") is not True or verdict != "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT":
        raise RuntimeError(
            f"Diagnostic Q0 opt-in rejected (requires diagnostic_ok=True and "
            f"verdict='DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT', got diagnostic_ok={q0_rec.get('diagnostic_ok')!r}, "
            f"verdict={verdict!r})"
        )
    return False, Q0_DIAGNOSTIC_OPT_IN_MODE


def _verify_q5_directed_rounding_cert(q12_k2: Mapping[str, Any]) -> tuple[bool, dict[str, Any]]:
    """Require strict directed-rounding Decimal certificate on every Q12 K=2 contrast (Dot #60 #4b)."""
    contrasts = q12_k2.get("contrasts")
    if not isinstance(contrasts, Mapping) or len(contrasts) == 0:
        return False, {"ok": False, "reason": "missing_or_empty_contrasts", "per_contrast": {}}

    per_contrast: dict[str, dict[str, Any]] = {}
    all_ok = True
    for ck, cval in sorted(contrasts.items()):
        eu = cval.get("methods", {}).get("exact_unconditional") if isinstance(cval, Mapping) else None
        cert = eu.get("outward_rounding_certificate") if isinstance(eu, Mapping) else None
        hull = eu.get("coverage_safe_hull_ci") if isinstance(eu, Mapping) else None
        hull_det = hull.get("details", {}).get("one_sided_lower") if isinstance(hull, Mapping) else None
        checks = {
            "eu_mapping_present": isinstance(eu, Mapping),
            "certified_global_supremum": bool(isinstance(eu, Mapping) and eu.get("certified_global_supremum") is True),
            "valid_outer_upper_bound": bool(isinstance(eu, Mapping) and eu.get("valid_outer_upper_bound") is True),
            "cert_mapping_present": isinstance(cert, Mapping),
            "method_directed_rounding_decimal": bool(
                isinstance(cert, Mapping) and cert.get("method") == CERT_OUTWARD_METHOD
            ),
            "zero_float_log_exp_used": bool(
                isinstance(cert, Mapping) and cert.get("zero_float_log_exp_used") is True
            ),
            "partition_covers_domain": bool(
                isinstance(cert, Mapping) and cert.get("partition_covers_domain") is True
            ),
            "outward_float_verified": bool(
                isinstance(cert, Mapping) and cert.get("outward_float_verified") is True
            ),
            "certified_full_outer_exclusion": bool(
                isinstance(hull_det, Mapping) and hull_det.get("certified_full_outer_exclusion") is True
            ),
        }
        c_ok = all(checks.values())
        if not c_ok:
            all_ok = False
        per_contrast[str(ck)] = {
            "ok": c_ok,
            "checks": checks,
            "certificate_method": cert.get("method") if isinstance(cert, Mapping) else None,
        }
    iut_obj = q12_k2.get("decision_frameworks", {}).get("iut_simultaneous") if isinstance(q12_k2.get("decision_frameworks"), Mapping) else None
    iut_composite_enforced = bool(
        isinstance(iut_obj, Mapping)
        and iut_obj.get("composite_exclusion_enforced") is True
        and iut_obj.get("composite_exclusion_verified") is True
    )
    if not iut_composite_enforced:
        all_ok = False
    return all_ok, {
        "ok": all_ok,
        "expected_method": CERT_OUTWARD_METHOD,
        "iut_composite_exclusion_enforced": iut_composite_enforced,
        "per_contrast": per_contrast,
    }


def _verify_q3_receipt_for_q4(
    out_dir: Path,
    current_bt_sha: str,
    *,
    mock: bool,
) -> dict[str, Any]:
    """Fail-closed Q3 ticket and fixed-denominator verification before any Q4 arm training or evaluation."""
    q3_path = out_dir / "q3" / "q3_receipt.json"
    if not q3_path.is_file():
        raise RuntimeError("Q4 requires verified q3/q3_receipt.json (missing)")
    q3 = read_json(q3_path)
    if q3.get("passed") is not True:
        raise RuntimeError(f"Q4 blocked: Q3 receipt did not pass (verdict={q3.get('verdict')!r})")
    if bool(q3.get("is_mock")) != bool(mock):
        raise RuntimeError(f"Q4 blocked: Q3 is_mock={q3.get('is_mock')!r} != current mock={mock!r}")
    if str(q3.get("backend_tuple_sha256", "")) != str(current_bt_sha):
        raise RuntimeError("Q4 blocked: Q3 backend_tuple_sha256 mismatches Q1/current backend tuple")
    if not mock:
        if q3.get("downstream_ticket_issued") is not True:
            raise RuntimeError("Q4 blocked: Q3 live receipt issued no downstream ticket")
        if q3.get("verdict") != "PASS":
            raise RuntimeError(f"Q4 blocked: Q3 live verdict={q3.get('verdict')!r} != 'PASS'")

        # Enforce fixed 3-seed A-D0R root counts and zero-event controls (Dot #60: no shrunk denominators!)
        d0r_blk = q3.get("a_d0r_3seed")
        if not isinstance(d0r_blk, Mapping):
            raise RuntimeError("Q4 blocked: Q3 receipt missing a_d0r_3seed block")
        if list(d0r_blk.get("seeds") or []) != list(Q3_AD0R_SEEDS):
            raise RuntimeError(
                f"Q4 blocked: Q3 a_d0r_3seed.seeds={d0r_blk.get('seeds')!r} != {list(Q3_AD0R_SEEDS)}"
            )
        seed_recs = d0r_blk.get("seed_records")
        if not isinstance(seed_recs, list) or len(seed_recs) != len(Q3_AD0R_SEEDS):
            raise RuntimeError(
                f"Q4 blocked: Q3 expected {len(Q3_AD0R_SEEDS)} A-D0R seed_records"
            )
        b_root_by_seed = d0r_blk.get("b_given_gold_a_root_binary_by_view_4view_by_seed")
        b_item_by_seed = d0r_blk.get("b_given_gold_a_binary_by_view_4view_by_seed")
        for srec in seed_recs:
            if not isinstance(srec, Mapping):
                raise RuntimeError("Q4 blocked: Q3 malformed A-D0R seed record")
            s_id = srec.get("seed")
            if srec.get("b2_n_roots") != Q3_AD0R_EXPECTED_N_ROOTS:
                raise RuntimeError(
                    f"Q4 blocked: Q3 A-D0R seed={s_id} shrunk denominator "
                    f"b2_n_roots={srec.get('b2_n_roots')!r} != {Q3_AD0R_EXPECTED_N_ROOTS}"
                )
            if srec.get("power_68_count") != 0 or srec.get("null_68_count") != 0:
                raise RuntimeError(
                    f"Q4 blocked: Q3 A-D0R seed={s_id} non-zero/missing controls "
                    f"(power={srec.get('power_68_count')!r}, null={srec.get('null_68_count')!r})"
                )
            if isinstance(b_root_by_seed, Mapping) and f"seed_{s_id}" in b_root_by_seed:
                vecs = b_root_by_seed[f"seed_{s_id}"]
                for op in ("T1", "T2", "T12"):
                    if not isinstance(vecs.get(op), list) or len(vecs[op]) != Q3_AD0R_EXPECTED_N_ROOTS:
                        raise RuntimeError(
                            f"Q4 blocked: Q3 A-D0R seed={s_id} {op} root vector length != {Q3_AD0R_EXPECTED_N_ROOTS}"
                        )
            elif isinstance(b_item_by_seed, Mapping) and f"seed_{s_id}" in b_item_by_seed:
                vecs = b_item_by_seed[f"seed_{s_id}"]
                for op in ("T1", "T2", "T12"):
                    if not isinstance(vecs.get(op), list) or len(vecs[op]) < Q3_AD0R_EXPECTED_N_ROOTS:
                        raise RuntimeError(
                            f"Q4 blocked: Q3 A-D0R seed={s_id} {op} item vector length < {Q3_AD0R_EXPECTED_N_ROOTS}"
                        )

        # Enforce fixed A-S2 denominators (T12=16, POWER=64, NULL=64, B2=64, NONDEG64=64)
        s2_blk = q3.get("a_s2_wsd512", {})
        if not isinstance(s2_blk, Mapping) or s2_blk.get("d0r_weights_migrated") is not False:
            raise RuntimeError("Q4 blocked: Q3 receipt missing d0r_weights_migrated=False proof")
        t12_blk = s2_blk.get("t12_independent_eval")
        if not isinstance(t12_blk, Mapping) or t12_blk.get("n_items") != Q3_AS2_EXPECTED_T12_N:
            raise RuntimeError(
                f"Q4 blocked: Q3 A-S2 t12_independent_eval.n_items != {Q3_AS2_EXPECTED_T12_N}"
            )
        p68_blk = s2_blk.get("power_68_eval")
        n68_blk = s2_blk.get("null_68_eval")
        if (
            not isinstance(p68_blk, Mapping)
            or p68_blk.get("power_68_count") != 0
            or not isinstance(n68_blk, Mapping)
            or n68_blk.get("null_68_count") != 0
        ):
            raise RuntimeError("Q4 blocked: Q3 A-S2 power_68_eval/null_68_eval missing or non-zero")
        for lbl, cblk in (("power_68_eval", p68_blk), ("null_68_eval", n68_blk)):
            pe = cblk.get("panel_eval")
            if isinstance(pe, Mapping):
                b2_pe = pe.get("B2")
                if not isinstance(b2_pe, Mapping) or b2_pe.get("n_roots") != Q3_AS2_EXPECTED_CTRL_N:
                    raise RuntimeError(
                        f"Q4 blocked: Q3 A-S2 {lbl} B2 denominator != {Q3_AS2_EXPECTED_CTRL_N}"
                    )
        gate_blk = s2_blk.get("a_s2_gate")
        if not isinstance(gate_blk, Mapping) or gate_blk.get("passed") is not True:
            raise RuntimeError("Q4 blocked: Q3 A-S2 a_s2_gate did not pass")
        if "b2_n" in gate_blk and gate_blk["b2_n"] != Q3_AS2_EXPECTED_B2_N:
            raise RuntimeError(f"Q4 blocked: Q3 A-S2 b2_n={gate_blk['b2_n']!r} != {Q3_AS2_EXPECTED_B2_N}")
        if "t12_n" in gate_blk and gate_blk["t12_n"] != Q3_AS2_EXPECTED_T12_N:
            raise RuntimeError(f"Q4 blocked: Q3 A-S2 t12_n={gate_blk['t12_n']!r} != {Q3_AS2_EXPECTED_T12_N}")
        if "nondeg64_n" in gate_blk and gate_blk["nondeg64_n"] != Q3_AS2_EXPECTED_NONDEG64_N:
            raise RuntimeError(
                f"Q4 blocked: Q3 A-S2 nondeg64_n={gate_blk['nondeg64_n']!r} != {Q3_AS2_EXPECTED_NONDEG64_N}"
            )
    return q3


def _verify_q4_champion_for_q5(
    out_dir: Path,
    *,
    bt_sha: str,
    winning_codec: str | None,
    a_s2_ckpt: Path | None,
    mock: bool,
    load_checkpoint: bool = True,
    verify_runtime_tokenizer: bool = True,
    runtime_tokenizer: Any | None = None,
    runtime_tokenizer_meta: Mapping[str, Any] | None = None,
) -> tuple[str, Path | None, dict[str, Any] | None, dict[str, Any], dict[str, Any] | None]:
    """Fail-closed Q4 champion selection ticket, codec, tokenizer & checkpoint lineage check for Q5.

    ZERO cross-codec fallback to `q3/a_s2/checkpoints/a_s2_final.pt` is permitted.
    Any codec or runtime tokenizer mismatch fails closed BEFORE any paid eval call.
    """
    q4_path = out_dir / "q4" / "q4_receipt.json"
    if not q4_path.is_file():
        raise RuntimeError("Q5 requires verified q4/q4_receipt.json (missing)")
    q4 = read_json(q4_path)
    if q4.get("passed") is not True:
        raise RuntimeError(f"Q5 blocked: Q4 receipt did not pass (verdict={q4.get('verdict')!r})")
    if bool(q4.get("is_mock")) != bool(mock):
        raise RuntimeError(f"Q5 blocked: Q4 is_mock={q4.get('is_mock')!r} != current mock={mock!r}")
    if str(q4.get("backend_tuple_sha256", "")) != str(bt_sha):
        raise RuntimeError("Q5 blocked: Q4 backend_tuple_sha256 mismatches Q1/current backend tuple")

    ticket = q4.get("champion_selection_ticket")
    if not isinstance(ticket, Mapping):
        raise RuntimeError("Q5 blocked: Q4 receipt missing champion_selection_ticket")
    if str(ticket.get("backend_tuple_sha256", "")) != str(bt_sha):
        raise RuntimeError("Q5 blocked: champion_selection_ticket backend_tuple_sha256 mismatch")
    if ticket.get("dual_t_oracle_passed") is not True:
        raise RuntimeError("Q5 blocked: champion_selection_ticket dual_t_oracle_passed is not True")

    ticket_codec = ticket.get("winning_codec")
    if not isinstance(ticket_codec, str) or not ticket_codec.strip():
        raise RuntimeError("Q5 blocked: champion_selection_ticket missing winning_codec")
    if q4.get("winning_codec") != ticket_codec:
        raise RuntimeError(
            f"Q5 blocked: Q4 winning_codec={q4.get('winning_codec')!r} != ticket={ticket_codec!r}"
        )
    if winning_codec is not None and str(winning_codec).strip() != ticket_codec:
        raise RuntimeError(
            f"Q5 blocked: requested winning_codec={winning_codec!r} mismatches Q4 champion {ticket_codec!r}"
        )
    codec_use = validate_q4_codec_allowlist((ticket_codec,), target="1B-T")[0]

    if not mock and ticket.get("downstream_ticket_issued") is not True:
        raise RuntimeError("Q5 blocked: live Q4 champion_selection_ticket has downstream_ticket_issued != True")

    win_rel = ticket.get("winning_ckpt_relpath")
    ckpt_use: Path | None = None
    if a_s2_ckpt is not None:
        ckpt_use = Path(a_s2_ckpt)
    elif isinstance(win_rel, str) and win_rel.strip():
        ckpt_use = out_dir / win_rel

    if not mock:
        if not isinstance(win_rel, str) or not win_rel.strip():
            raise RuntimeError("Q5 live mode blocked: champion_selection_ticket missing winning_ckpt_relpath")
        if ckpt_use is None or not ckpt_use.is_file():
            raise RuntimeError(
                f"Q5 live mode blocked: champion checkpoint missing ({win_rel!r}); "
                "cross-codec fallback to Q3 base352 is forbidden"
            )
    elif ckpt_use is not None and isinstance(win_rel, str) and win_rel.strip() and not ckpt_use.is_file():
        raise RuntimeError(
            f"Q5 mock mode blocked: specified champion checkpoint missing ({win_rel!r}); "
            "cross-codec fallback is forbidden"
        )

    ckpt_meta: dict[str, Any] | None = None
    if load_checkpoint and ckpt_use is not None:
        ckpt_meta = load_verified_v2_checkpoint(
            ckpt_use, expected_stage="a_s2", expect_mock=mock, forbid_stage="a_d0r"
        )
        # Strict checkpoint codec binding (Dot #60 Item #2a)
        ckpt_codec = ckpt_meta.get("codec_name")
        if not mock:
            if not isinstance(ckpt_codec, str) or not ckpt_codec.strip():
                raise RuntimeError(
                    "Q5 live mode blocked: loaded champion checkpoint missing persisted codec_name"
                )
        if ckpt_codec is not None and str(ckpt_codec).strip() != codec_use:
            raise RuntimeError(
                f"Q5 blocked: loaded champion checkpoint codec_name={ckpt_codec!r} "
                f"mismatches champion_selection_ticket winning_codec={codec_use!r}"
            )
        exp_s2_sha = ticket.get("a_s2_lora_sha256")
        exp_s1_sha = ticket.get("a_s1_lora_sha256")
        if not mock:
            if not isinstance(exp_s2_sha, str) or not exp_s2_sha.strip():
                raise RuntimeError("Q5 live mode blocked: champion_selection_ticket missing a_s2_lora_sha256")
            if not isinstance(exp_s1_sha, str) or not exp_s1_sha.strip():
                raise RuntimeError("Q5 live mode blocked: champion_selection_ticket missing a_s1_lora_sha256")
        if isinstance(exp_s2_sha, str) and exp_s2_sha.strip():
            if str(ckpt_meta.get("lora_sha256", "")) != exp_s2_sha:
                raise RuntimeError(
                    "Q5 blocked: loaded champion checkpoint lora_sha256 mismatches champion_selection_ticket"
                )
        if isinstance(exp_s1_sha, str) and exp_s1_sha.strip():
            actual_s1_sha = ckpt_meta.get("source_checkpoint_sha256")
            if actual_s1_sha is not None and str(actual_s1_sha) != exp_s1_sha:
                raise RuntimeError(
                    "Q5 blocked: loaded champion checkpoint source_checkpoint_sha256 mismatches "
                    "champion_selection_ticket a_s1_lora_sha256"
                )
            elif actual_s1_sha is None and not mock:
                raise RuntimeError(
                    "Q5 live mode blocked: loaded champion checkpoint missing source_checkpoint_sha256"
                )

    rt_tok_binding: dict[str, Any] | None = None
    if verify_runtime_tokenizer:
        if runtime_tokenizer is not None:
            rt_tok = runtime_tokenizer
            rt_meta_raw = runtime_tokenizer_meta or {}
        else:
            rt_tok, rt_meta_raw = try_load_local_qwen35_tokenizer()
            if rt_tok is None:
                if not mock:
                    raise RuntimeError(
                        "Q5 live mode blocked: runtime tokenizer unavailable; "
                        "cannot verify tokenizer binding against Q4 champion_selection_ticket"
                    )
                rt_tok = MockQwen35CodecTokenizer()
                rt_meta_raw = {}
        rt_tok_binding = _extract_tokenizer_binding_metadata(rt_tok, rt_meta_raw, codec_use)

        exp_tok_sha = ticket.get("tokenizer_json_sha256")
        if not mock:
            if not isinstance(exp_tok_sha, str) or not exp_tok_sha.strip():
                raise RuntimeError(
                    "Q5 live mode blocked: champion_selection_ticket missing tokenizer_json_sha256"
                )
            if rt_tok_binding["tokenizer_json_sha256"] != exp_tok_sha.strip():
                raise RuntimeError(
                    f"Q5 blocked: runtime tokenizer_json_sha256={rt_tok_binding['tokenizer_json_sha256']!r} "
                    f"mismatches Q4 ticket={exp_tok_sha!r}"
                )
        elif isinstance(exp_tok_sha, str) and exp_tok_sha.strip():
            if rt_tok_binding["tokenizer_json_sha256"] != exp_tok_sha.strip():
                raise RuntimeError(
                    f"Q5 blocked: runtime tokenizer_json_sha256={rt_tok_binding['tokenizer_json_sha256']!r} "
                    f"mismatches Q4 ticket={exp_tok_sha!r}"
                )

        exp_vocab = ticket.get("tokenizer_vocab_size")
        if not mock and exp_vocab is None:
            raise RuntimeError("Q5 live mode blocked: champion_selection_ticket missing tokenizer_vocab_size")
        if exp_vocab is not None and rt_tok_binding["tokenizer_vocab_size"] != int(exp_vocab):
            raise RuntimeError(
                f"Q5 blocked: runtime tokenizer_vocab_size={rt_tok_binding['tokenizer_vocab_size']!r} "
                f"mismatches Q4 ticket={exp_vocab!r}"
            )

        exp_eos = ticket.get("tokenizer_eos_token_id")
        if exp_eos is not None and rt_tok_binding["tokenizer_eos_token_id"] != int(exp_eos):
            raise RuntimeError(
                f"Q5 blocked: runtime tokenizer_eos_token_id={rt_tok_binding['tokenizer_eos_token_id']!r} "
                f"mismatches Q4 ticket={exp_eos!r}"
            )

        exp_splice = ticket.get("codec_splice_sha256")
        if not mock and (not isinstance(exp_splice, str) or not exp_splice.strip()):
            raise RuntimeError("Q5 live mode blocked: champion_selection_ticket missing codec_splice_sha256")
        if isinstance(exp_splice, str) and exp_splice.strip():
            if rt_tok_binding["codec_splice_sha256"] != exp_splice.strip():
                raise RuntimeError(
                    f"Q5 blocked: runtime codec_splice_sha256={rt_tok_binding['codec_splice_sha256']!r} "
                    f"mismatches Q4 ticket={exp_splice!r}"
                )

    return codec_use, ckpt_use, ckpt_meta, dict(ticket), rt_tok_binding


def _load_frozen_host_for_eval(
    *,
    ckpt_path: Path | None,
    device: str,
    dtype_str: str,
    mock: bool,
) -> tuple[Any, dict[str, Any]]:
    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    lora_info = inject_s22a_v2_lora(
        bundle.model,
        init_seed=22100,
        p0_act_active_q_only=True,
        isolate_q_gate=True,
    )
    if ckpt_path is not None:
        ckpt = load_verified_v2_checkpoint(
            ckpt_path, expected_stage="a_s2", expect_mock=mock, forbid_stage="a_d0r"
        )
        load_s22a_v2_lora_weights(bundle.model, ckpt["lora_state"])
    bundle.model.eval()
    return bundle, lora_info


# ---------------------------------------------------------------------------
# Stage Q0: 5-Replay Clamp + T1/T2 Split + M16 16-Step SIGN Orientation Probe
# ---------------------------------------------------------------------------

@torch.no_grad()
def _measure_layer_hidden_diff_ratio(
    bundle: Any,
    pair_root: Any,
    *,
    eos_id: int,
    state_cache: dict[tuple[int, str], Any],
) -> dict[str, float]:
    """Compute `||h_a - h_b||_2 / (||h_a||_2 + 1e-12)` at the final Reply token per layer."""
    va = build_s22a_v2_tf_view(
        bundle.tokenizer, page=pair_root.page_a, query=pair_root.query_a, flow_name="SIGN",
        eos_id=eos_id, stage_name="a_s1", w10_weights=(), mode="full", state_cache=state_cache,
    )
    vb = build_s22a_v2_tf_view(
        bundle.tokenizer, page=pair_root.page_b, query=pair_root.query_b, flow_name="SIGN",
        eos_id=eos_id, stage_name="a_s1", w10_weights=(), mode="full", state_cache=state_cache,
    )
    layers_mod = None
    try:
        _, layers_mod = _locate_text_layers(bundle.model)
    except Exception:
        layers_mod = None
    if layers_mod is None:
        for attr_chain in (
            ("model", "language_model", "layers"),
            ("language_model", "model", "layers"),
            ("language_model", "layers"),
            ("model", "layers"),
            ("layers",),
            ("backbone", "layers"),
        ):
            cur = bundle.model
            ok = True
            for a in attr_chain:
                if hasattr(cur, a):
                    cur = getattr(cur, a)
                else:
                    ok = False
                    break
            if ok and hasattr(cur, "__len__"):
                layers_mod = cur
                break

    if layers_mod is None:
        return {}

    captured: dict[int, torch.Tensor] = {}
    handles = []

    def _mk_hook(li: int):
        def _hook(_mod: Any, _inp: Any, out: Any) -> None:
            t = out[0] if isinstance(out, (tuple, list)) else getattr(out, "last_hidden_state", out)
            if torch.is_tensor(t):
                if t.ndim == 3:
                    captured[li] = t[0, -1, :].detach().to(dtype=torch.float32, device="cpu")
                elif t.ndim == 2:
                    captured[li] = t[-1, :].detach().to(dtype=torch.float32, device="cpu")
        return _hook

    for li, layer in enumerate(layers_mod):
        handles.append(layer.register_forward_hook(_mk_hook(li)))

    try:
        embed = bundle.model.get_input_embeddings()
        outs: list[dict[int, torch.Tensor]] = []
        with torch.no_grad():
            for v in (va, vb):
                captured.clear()
                seq = list(v.p_ids) + list(v.sig_ids) + list(v.s_ids) + list(v.gold_prefix_ids)
                ids_t = torch.tensor([seq], dtype=torch.long, device=bundle.device)
                sig_m = torch.zeros((1, len(seq)), dtype=torch.bool, device=bundle.device)
                sig_m[0, len(v.p_ids) : len(v.p_ids) + len(v.sig_ids)] = True
                g_s, _ = build_causal_gate_mask(
                    "prefix_latched", batch_size=1, seq_len=len(seq), signal_token_mask=sig_m, device=bundle.device
                )
                with modality_gate_context(g_s):
                    bundle.model(
                        inputs_embeds=embed(ids_t).to(dtype=bundle.dtype),
                        attention_mask=torch.ones_like(ids_t),
                        position_ids=torch.arange(len(seq), device=bundle.device).unsqueeze(0),
                        use_cache=False,
                        return_dict=True,
                    )
                outs.append(dict(captured))
    finally:
        for h in handles:
            h.remove()

    ha, hb = outs[0], outs[1]
    ratios: dict[str, float] = {}
    for li in sorted(set(ha.keys()) & set(hb.keys())):
        na = float(torch.linalg.vector_norm(ha[li]).item())
        nd = float(torch.linalg.vector_norm(ha[li] - hb[li]).item())
        ratios[str(li)] = nd / (na + 1e-12)
    return ratios


def _run_sign_orientation_probe(
    *,
    device: str,
    dtype_str: str,
    mock: bool,
    probe_steps: int,
) -> dict[str, Any]:
    """M16 16-step SIGN orientation probe: paired vs POS-only + layer hidden diffs."""
    n_sign = 4 if mock else max(16, probe_steps)
    s1_pools = build_s22a_v2_s1_pools("a_s1_fit", n_per_task=n_sign, verify_oracles=True)
    sign_roots = list(s1_pools["SIGN"])
    pos_only_roots = [r for r in sign_roots if str(r.query_a.truth_fields.get("label")) == "POS"]
    if not pos_only_roots:
        pos_only_roots = sign_roots[:1]

    arms_out: dict[str, Any] = {}
    for arm_name, pool in (("paired", sign_roots), ("pos_only", pos_only_roots)):
        bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
        inject_s22a_v2_lora(bundle.model, init_seed=22100, p0_act_active_q_only=True, isolate_q_gate=True)
        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        cfg = S22AV2TrainConfig(
            stage_name="a_s1",
            warmup_steps=2,
            wsd_total_steps=probe_steps,
            wsd_s_end=max(2, probe_steps),
            ckpt_every=probe_steps,
            micro_batch_size=2,
        )
        opt = create_s22a_v2_optimizer(bundle.model, cfg, device_type=bundle.device.type)
        weighter = DynamicEMAFieldWeighter()
        wsd = WSDController(cfg, total_steps=probe_steps)
        st_cache: dict[tuple[int, str], Any] = {}
        hidden_diff_pre = _measure_layer_hidden_diff_ratio(bundle, sign_roots[0], eos_id=eos_id, state_cache=st_cache)

        view_cache: dict[str, Any] = {}
        sign_norms: list[float] = []
        losses: list[float] = []
        for s_idx in range(1, probe_steps + 1):
            pick = [pool[(s_idx - 1 + j) % len(pool)] for j in range(min(2, len(pool)))]
            rec = run_s22a_v2_tf_train_step(
                bundle, pick, optimizer=opt, cfg=cfg, weighter=weighter, wsd=wsd,
                step_1based=s_idx, eos_id=eos_id, view_cache=view_cache,
            )
            losses.append(float(rec["loss"]))
            g_map = rec.get("grad_norm_by_task") or rec.get("grad_norm_by_task_precap") or {}
            g_s = g_map.get("SIGN", 0.0)
            sign_norms.append(float(g_s))

        hidden_diff_post = _measure_layer_hidden_diff_ratio(bundle, sign_roots[0], eos_id=eos_id, state_cache=st_cache)
        arms_out[arm_name] = {
            "steps_run": probe_steps,
            "micro_batch_size": 2,
            "initial_loss": losses[0],
            "final_loss": losses[-1],
            "median_sign_grad_norm": float(np.median(sign_norms)),
            "max_sign_grad_norm": float(max(sign_norms)),
            "hidden_diff_ratio_pre": hidden_diff_pre,
            "hidden_diff_ratio_post": hidden_diff_post,
        }
        del bundle, opt
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

    p_g = arms_out["paired"]["median_sign_grad_norm"]
    po_g = arms_out["pos_only"]["median_sign_grad_norm"]
    return {
        "probe_steps": probe_steps,
        "micro_batch_size_cap": 2,
        "arms": arms_out,
        "pos_only_to_paired_grad_ratio": (po_g / (p_g + 1e-12)) if math.isfinite(p_g) else 0.0,
    }


def _evaluate_sign_probe_sanity(sign_probe: Mapping[str, Any]) -> dict[str, Any]:
    """Gate Q0 SIGN orientation probe diagnostics (finite losses, positive grad norm, non-zero post hidden diff)."""
    arms = sign_probe.get("arms", {})
    checks: dict[str, bool] = {}
    for arm_name in ("paired", "pos_only"):
        arm = arms.get(arm_name, {}) if isinstance(arms, Mapping) else {}
        init_l = arm.get("initial_loss")
        final_l = arm.get("final_loss")
        med_g = arm.get("median_sign_grad_norm")
        post_hd = arm.get("hidden_diff_ratio_post", {})
        checks[f"{arm_name}_finite_losses"] = _is_finite_number(init_l) and _is_finite_number(final_l)
        checks[f"{arm_name}_positive_median_grad_norm"] = _is_finite_number(med_g) and float(med_g) > 0.0
        checks[f"{arm_name}_nonzero_post_hidden_diff"] = (
            isinstance(post_hd, Mapping)
            and len(post_hd) > 0
            and all(_is_finite_number(v) for v in post_hd.values())
            and any(float(v) > 0.0 for v in post_hd.values())
        )
    return {"checks": checks, "passed": all(checks.values())}


def run_stage_q0(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
    q0_ckpt: Path | None = None,
) -> dict[str, Any]:
    """Execute Q0: 5-replay diagnostic clamp + T1/T2 view split + M16 16-step SIGN probe.

    When `q0_ckpt is None` (no archived A-D0R checkpoint), Q0 is strictly diagnostic-only:
    it emits `DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT`, `full_q0_qualification_proven=False`,
    `downstream_ticket_issued=False`, and `is_diagnostic_only=True`.
    """
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q0_dir = out_dir / "q0"
    q0_dir.mkdir(parents=True, exist_ok=True)

    bt = lock_backend_tuple(device)
    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    frozen_before = _base_frozen_weights_sha256_v2(bundle.model)
    lora_aud = inject_s22a_v2_lora(bundle.model, init_seed=22100, p0_act_active_q_only=True, isolate_q_gate=True)
    if q0_ckpt is not None:
        ck = load_verified_v2_checkpoint(q0_ckpt, expected_stage="a_d0r", expect_mock=mock)
        load_s22a_v2_lora_weights(bundle.model, ck["lora_state"])

    d0r_n = 2 if mock else 16
    man = build_s22a_v2_d0r_manifest("a_d0r_fit", n_roots=d0r_n, random_z4_page_a=True, verify_oracles=True)
    sum_items = [(r.pages_by_tag["CLEAN"], r.queries_by_page["CLEAN"][1]) for r in man["eval_panels"]["B2"]]
    clamp_5 = evaluate_s22a_v2_5replay_clamp(bundle, sum_items)
    pv_diag = evaluate_s22a_v2_per_view_ce(bundle, man["eval_4view_sum_items"] + man["forced_b2_sum_items"])
    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    frozen_after = _base_frozen_weights_sha256_v2(bundle.model)
    frozen_ok = (frozen_before == frozen_after)
    del bundle
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    probe_steps = Q0_SIGN_PROBE_STEPS
    sign_probe = _run_sign_orientation_probe(device=device, dtype_str=dtype_str, mock=mock, probe_steps=probe_steps)
    sign_sanity = _evaluate_sign_probe_sanity(sign_probe)

    # Evaluate Q0 thresholds honestly without masking mock failures or unarchived checkpoints
    rescue_frac = float(clamp_5["rescue_fraction_clamp_a"])
    b_t2_acc = pv_diag["per_view_b_given_gold_a_acc"].get("T2")
    lwa_rate = float(clamp_5["legal_wrong_A_follow_rate"])
    checks = {
        "rescue_a_ge_0p50": rescue_frac >= Q0_MIN_RESCUE_A_FRAC,
        "b_gold_a_t2_le_26_32": (
            b_t2_acc is not None and float(b_t2_acc) <= (float(Q0_MAX_B_GOLD_A_T2_COUNT_32) / 32.0)
        ),
        "legal_wrong_a_ge_30_32": lwa_rate >= (float(Q0_MIN_LEGAL_WRONG_A_COUNT_32) / 32.0),
        "bypass_zero": bool(bypass_after["passed"] and float(bypass_after["max_abs_diff"]) == 0.0),
        "cache_intact": bool(clamp_5["cache_intact_all"]),
        "frozen_weights_intact": frozen_ok,
        "sign_probe_sanity_passed": bool(sign_sanity["passed"]),
    }
    live_gate_passed = all(checks.values())
    integrity_ok = checks["bypass_zero"] and checks["cache_intact"] and checks["frozen_weights_intact"]
    sign_sanity_ok = bool(sign_sanity["passed"])

    if not integrity_ok:
        verdict = "FAIL_INTEGRITY"
        is_diag_only = True
        full_qual = False
        ticket_issued = False
        diag_ok = False
        auth_advance = False
        prod_eligible = False
    elif mock:
        verdict = "PASS_MOCK_DIAGNOSTIC" if sign_sanity_ok else "FAIL_SIGN_PROBE_DIAGNOSTIC"
        is_diag_only = True
        full_qual = False
        ticket_issued = False
        diag_ok = bool(sign_sanity_ok)
        auth_advance = False
        prod_eligible = False
    elif q0_ckpt is None:
        # Fresh container with no archived A-D0R checkpoint: strictly diagnostic only, NOT a training ticket!
        verdict = "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT" if sign_sanity_ok else "FAIL_SIGN_PROBE_DIAGNOSTIC"
        is_diag_only = True
        full_qual = False
        ticket_issued = False
        diag_ok = bool(sign_sanity_ok)
        auth_advance = False
        prod_eligible = False
    elif live_gate_passed:
        verdict = "PASS"
        is_diag_only = False
        full_qual = True
        ticket_issued = True
        diag_ok = True
        auth_advance = True
        prod_eligible = True
    else:
        verdict = "FAIL_Q0_GATE"
        is_diag_only = False
        full_qual = False
        ticket_issued = False
        diag_ok = bool(sign_sanity_ok)
        auth_advance = False
        prod_eligible = False

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q0",
        "is_mock": bool(mock),
        "is_diagnostic_only": is_diag_only,
        "full_q0_qualification_proven": full_qual,
        "downstream_ticket_issued": ticket_issued,
        "diagnostic_ok": diag_ok,
        "authorized_to_advance": auth_advance,
        "production_eligible": prod_eligible,
        "q0_scientific_ticket_issued": ticket_issued,
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "lora_audit": lora_aud,
        "source_q0_ckpt": str(q0_ckpt.name) if q0_ckpt is not None else None,
        "clamp_5replay": {k: v for k, v in clamp_5.items() if k != "records"},
        "per_view_t1_t2_split": pv_diag,
        "sign_orientation_probe_16step": sign_probe,
        "sign_probe_sanity": sign_sanity,
        "deceptive_text_bypass": bypass_after,
        "checks": checks,
        "live_gate_passed": live_gate_passed,
        "verdict": verdict,
        "passed": bool(verdict in ("PASS", "PASS_MOCK_DIAGNOSTIC", "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT")),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(q0_dir / "q0_receipt.json", receipt)
    if not receipt["passed"]:
        raise RuntimeError(f"Q0 failed closed with verdict={verdict}")
    return receipt


# ---------------------------------------------------------------------------
# Stage Q1: M14 Phase-0 Parity + Q14 6-Criterion Strict Batch/Cache Cert + Fallback
# ---------------------------------------------------------------------------

def _build_q1_live_host_cert_views(bundle: Any) -> list[Any]:
    """Build 4 real Stage 22A views (3 single-token flows + 1 multi-token SUM) for Q1 certification."""
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    s1_pools = build_s22a_v2_s1_pools("a_s1_fit", n_per_task=4, verify_oracles=True)
    d0r_man = build_s22a_v2_d0r_manifest("a_d0r_fit", n_roots=2, random_z4_page_a=True, verify_oracles=True)
    st_cache: dict[tuple[int, str], Any] = {}
    views: list[Any] = []
    for task_key in ("SIGN", "JUMP", "PHASE"):
        pr = s1_pools[task_key][0]
        views.append(
            build_s22a_v2_tf_view(
                bundle.tokenizer,
                page=pr.page_a,
                query=pr.query_a,
                flow_name=task_key,
                eos_id=eos_id,
                stage_name="a_s1",
                w10_weights=W_10_SUM_FRAME,
                mode="full",
                state_cache=st_cache,
            )
        )
    sum_it = d0r_man["eval_4view_sum_items"][0]
    views.append(
        build_s22a_v2_tf_view(
            bundle.tokenizer,
            page=sum_it.page,
            query=sum_it.query,
            flow_name="SUM_CLEAN",
            eos_id=eos_id,
            stage_name="a_s2",
            w10_weights=W_10_SUM_FRAME,
            mode="full",
            state_cache=st_cache,
        )
    )
    return views


@torch.no_grad()
def _verify_serial_b1_uncached_reference(bundle: Any, view: Any) -> bool:
    """Verify exact uncached serial B=1 forward yields finite logits on the real loaded host."""
    seq = list(view.p_ids) + list(view.sig_ids) + list(view.s_ids) + list(view.gold_prefix_ids)
    ids_t = torch.tensor([seq], dtype=torch.long, device=bundle.device)
    sig_m = torch.zeros((1, len(seq)), dtype=torch.bool, device=bundle.device)
    sig_m[0, len(view.p_ids) : len(view.p_ids) + len(view.sig_ids)] = True
    g_s, _ = build_causal_gate_mask(
        "prefix_latched", batch_size=1, seq_len=len(seq), signal_token_mask=sig_m, device=bundle.device
    )
    emb = bundle.model.get_input_embeddings()(ids_t).to(dtype=bundle.dtype)
    with modality_gate_context(g_s):
        out = bundle.model(
            inputs_embeds=emb,
            attention_mask=torch.ones_like(ids_t),
            position_ids=torch.arange(len(seq), dtype=torch.long, device=bundle.device).unsqueeze(0),
            use_cache=False,
            return_dict=True,
        )
    return bool(torch.isfinite(out.logits).all().item())


def run_stage_q1(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    attempt_build_causal_conv1d: bool = False,
    simulate_q1_parity_failure: bool = False,
    allow_diagnostic_q0_no_ckpt: bool = False,
) -> dict[str, Any]:
    """Execute Q1: M14 parity microbench + REAL loaded-host 6-criterion Q14 cert + serial fallback."""
    _assert_mock_cpu_only(mock=mock, device=device)

    # Dot #61 Item #1: unconditionally enforce persisted Q0 receipt in live mode BEFORE any host load/work!
    q0_rec_path = out_dir / "q0" / "q0_receipt.json"
    q0_receipt_verdict: str | None = None
    if not mock:
        if not q0_rec_path.is_file():
            raise RuntimeError("Q1 live mode blocked: missing q0/q0_receipt.json")
        q0_pers = read_json(q0_rec_path)
        raw_q0_v = q0_pers.get("verdict")
        q0_receipt_verdict = str(raw_q0_v) if raw_q0_v is not None else None
        q0_scientific_ticket_issued, q0_advancement_mode = _verify_q0_advancement_gate(
            out_dir,
            mock=False,
            allow_diagnostic_q0_no_ckpt=allow_diagnostic_q0_no_ckpt,
        )
        q0_opt_in_diagnostic_only = bool(q0_advancement_mode == Q0_DIAGNOSTIC_OPT_IN_MODE)
    else:
        if q0_rec_path.is_file():
            q0_pers = read_json(q0_rec_path)
            raw_q0_v = q0_pers.get("verdict")
            q0_receipt_verdict = str(raw_q0_v) if raw_q0_v is not None else None
            _verify_q0_advancement_gate(
                out_dir,
                mock=True,
                allow_diagnostic_q0_no_ckpt=allow_diagnostic_q0_no_ckpt,
            )
        q0_scientific_ticket_issued = False
        q0_advancement_mode = "MOCK_MODE"
        q0_opt_in_diagnostic_only = False

    t0 = time.monotonic()
    q1_dir = out_dir / "q1"
    q1_dir.mkdir(parents=True, exist_ok=True)

    dev = torch.device(device)
    bt = lock_backend_tuple(dev)
    flag_map = check_ruling_h6_flag_mapping()

    manifest = build_default_wave_b_manifest(backend_tuple=bt)
    manifest_val = validate_wave_b_manifest(manifest)
    if not manifest_val["passed"]:
        raise RuntimeError(f"Wave-B manifest validation failed: {manifest_val['errors']}")
    write_finite_json_lf(q1_dir / "wave_b_manifest.json", manifest)

    m14_receipt = run_phase0_parity_suite(
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        attempt_build_causal_conv1d=attempt_build_causal_conv1d,
        checksum_sample_mib=(0.25 if mock else 4.0),
    )

    # Real loaded-host Q14 6-criterion batch-vs-serial certification (NO synthetic CPU FP32 toy!)
    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    compute_dtype_str = str(bundle.dtype)
    try:
        inject_s22a_v2_lora(bundle.model, init_seed=22100, p0_act_active_q_only=True, isolate_q_gate=True)
        cert_views = _build_q1_live_host_cert_views(bundle)

        def _run_q14_cert() -> dict[str, Any]:
            if simulate_q1_parity_failure:
                serial_ref_ok = _verify_serial_b1_uncached_reference(bundle, cert_views[0])
                return {
                    "spec_id": PARITY_STRICT_SPEC_ID,
                    "is_synthetic_toy": False,
                    "is_mock_host": bool(mock),
                    "host_model_verified": bool(serial_ref_ok),
                    "compute_dtype": compute_dtype_str,
                    "serial_reference_mode": {
                        "micro_batch_size": 1,
                        "use_prefix_cache": False,
                        "use_batched_kernel": False,
                    },
                    "serial_reference_verified_uncached_unbatched": bool(serial_ref_ok),
                    "c1_to_c5_passed": False,
                    "passed": False,
                    "fallback_mode": "SERIAL_B1_UNCACHED",
                    "failure_reasons": ["SIMULATED_PARITY_FAILURE_TRIGGERING_SERIAL_FALLBACK"],
                }
            live_cert = certify_live_host_batch_vs_serial_6criterion(
                bundle,
                cert_views,
                batch_size=4,
                gate_mode="prefix_latched",
                verify_prefix_cache=True,
            )
            sr_mode = live_cert.get("serial_reference_mode", {})
            c3_loss = live_cert.get("criteria", {}).get("3_loss_scalar_abs_diff", {})
            serial_loss_finite = c3_loss.get("serial_loss") is not None and _is_finite_number(
                c3_loss.get("serial_loss")
            )
            serial_ref_ok = bool(
                live_cert.get("host_model_verified") is True
                and live_cert.get("is_synthetic_toy") is False
                and sr_mode.get("micro_batch_size") == 1
                and sr_mode.get("use_prefix_cache") is False
                and sr_mode.get("use_batched_kernel") is False
                and serial_loss_finite
            )
            c15_ok = _q14_c1_to_c5_passed(live_cert)
            if bool(live_cert.get("passed", False)):
                resolved_mode = "BATCHED_CACHED"
            elif (
                live_cert.get("fallback_mode") == "BATCHED_B4_UNCACHED"
                or (c15_ok and serial_ref_ok)
            ):
                resolved_mode = "BATCHED_B4_UNCACHED"
            else:
                resolved_mode = "SERIAL_B1_UNCACHED"
            return {
                **live_cert,
                "is_synthetic_toy": False,
                "is_mock_host": bool(live_cert.get("is_mock_host", mock)),
                "host_model_verified": bool(live_cert.get("host_model_verified", False)),
                "compute_dtype": str(live_cert.get("compute_dtype", compute_dtype_str)),
                "serial_reference_verified_uncached_unbatched": serial_ref_ok,
                "c1_to_c5_passed": bool(c15_ok),
                "fallback_mode": resolved_mode,
            }

        exec_mode, mode_details, q14_report = certify_or_fallback(
            cert_fn=_run_q14_cert,
            candidate_fn=lambda: _execution_mode_params_for("BATCHED_CACHED"),
            serial_fn=lambda: _execution_mode_params_for("SERIAL_B1_UNCACHED"),
        )
        # Upgrade 2-state certify_or_fallback to 3-state `BATCHED_B4_UNCACHED` when C1..C5 passed & only C6 failed
        if (
            (not simulate_q1_parity_failure)
            and exec_mode == "SERIAL_B1_UNCACHED"
            and q14_report.get("fallback_mode") == "BATCHED_B4_UNCACHED"
            and _q14_c1_to_c5_passed(q14_report)
            and bool(q14_report.get("serial_reference_verified_uncached_unbatched", False))
        ):
            exec_mode = "BATCHED_B4_UNCACHED"
            mode_details = _execution_mode_params_for("BATCHED_B4_UNCACHED")
    finally:
        del bundle
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

    jump_audit = audit_jump_spike_decoupling()
    swiglu_bench = run_swiglu_dtype_bench(
        regimes=SWIGLU_DEFAULT_REGIMES[:2] if mock else SWIGLU_DEFAULT_REGIMES,
        n_rows=(32 if mock else 128),
    )
    opt_telemetry = {
        "beta2_0p98": adamw_beta2_half_life(LOCKED_BETA2),
        "wsd_512_integrals": wsd_lr_segment_integrals(512),
        "active_lora_q_rows_r16": active_lora_q_rows_summary(rank=16, gate_isolated=True),
        "per_flow_clip_config": {
            "per_task_clip_norm": LOCKED_PER_FLOW_CLIP_NORM,
            "global_clip_norm": LOCKED_GLOBAL_CLIP_NORM,
        },
    }

    m14_ok = bool(m14_receipt["passed"])
    jump_ok = all(bool(v) for v in jump_audit["assertions"].values())
    host_verified = bool(
        q14_report.get("host_model_verified") is True
        and q14_report.get("is_synthetic_toy") is False
    )
    serial_ref_verified = bool(q14_report.get("serial_reference_verified_uncached_unbatched", False))
    c15_passed = _q14_c1_to_c5_passed(q14_report)
    if exec_mode == "BATCHED_CACHED":
        mode_cert_ok = bool(host_verified and q14_report.get("passed") is True)
    elif exec_mode == "BATCHED_B4_UNCACHED":
        mode_cert_ok = bool(host_verified and c15_passed and serial_ref_verified)
    else:
        mode_cert_ok = bool(host_verified and serial_ref_verified)

    passed = bool(m14_ok and jump_ok and manifest_val["passed"] and mode_cert_ok)
    if passed and exec_mode == "BATCHED_CACHED":
        verdict = "PASS"
    elif passed and exec_mode == "BATCHED_B4_UNCACHED":
        verdict = "PASS_BATCHED_B4_UNCACHED"
    elif passed and exec_mode == "SERIAL_B1_UNCACHED":
        verdict = "PASS_FALLBACK_SERIAL"
    else:
        verdict = "FAIL_Q1_PARITY"

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q1",
        "is_mock": bool(mock),
        "is_synthetic_toy": False,
        "host_model_verified": host_verified,
        "compute_dtype": compute_dtype_str,
        "serial_reference_verified_uncached_unbatched": serial_ref_verified,
        "c1_to_c5_passed": bool(c15_passed),
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "ruling_h6_flag_mapping": flag_map,
        "wave_b_manifest_validation": manifest_val,
        "m14_phase0_parity": m14_receipt,
        "q14_strict_6criterion_cert": q14_report,
        "execution_mode_locked": exec_mode,
        "use_prefix_cache": bool(mode_details["use_prefix_cache"]),
        "fallback_to_serial_triggered": bool(exec_mode == "SERIAL_B1_UNCACHED"),
        "execution_mode_params": mode_details,
        "per_flow_jump_spike_audit": jump_audit,
        "swiglu_dtype_summary": swiglu_bench["summary_table"],
        "optimization_telemetry": opt_telemetry,
        "q0_advancement_mode": q0_advancement_mode,
        "q0_scientific_ticket_issued": bool(q0_scientific_ticket_issued),
        "q0_opt_in_diagnostic_only": bool(q0_opt_in_diagnostic_only),
        "q0_receipt_verdict": q0_receipt_verdict,
        "downstream_ticket_issued": bool(passed),
        "verdict": verdict,
        "passed": passed,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(q1_dir / "q1_receipt.json", receipt)
    if not passed:
        raise RuntimeError(f"Q1 failed closed with verdict={verdict}")
    return receipt


# ---------------------------------------------------------------------------
# Stage Q2: B=4 `base352` Anchor (`backend_tuple` lock)
# ---------------------------------------------------------------------------

def run_stage_q2(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
    q2_steps: int | None = None,
) -> dict[str, Any]:
    """Execute Q2: fresh `base352` anchor locked to Q1's `backend_tuple` and execution mode."""
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q2_dir = out_dir / "q2"
    q2_dir.mkdir(parents=True, exist_ok=True)

    bt = lock_backend_tuple(device)
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q2", mock=mock)
    exec_mode = str(lock_info["execution_mode_locked"])
    micro_bs = int(lock_info["execution_mode_params"]["micro_batch_size"])
    use_prefix_cache = bool(lock_info["execution_mode_params"]["use_prefix_cache"])

    # Verify canonical base352 codec contract
    base352 = get_signed_codec("base352", target="1A")
    syn_state = generate_synthetic_snr_states(10.0, n_states=1, seed=2202)[0]
    encoded_352 = assert_roundtrip(base352, syn_state)

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
    fw_start = frozen_weights_sha256(bundle.model)
    lora_aud = inject_s22a_v2_lora(bundle.model, init_seed=22100, p0_act_active_q_only=True, isolate_q_gate=True)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)

    steps = int(q2_steps) if q2_steps is not None else (4 if mock else 16)
    s1_n = 4 if mock else 16
    s1_pools = build_s22a_v2_s1_pools("a_s1_fit", n_per_task=s1_n, verify_oracles=True)
    batches = build_s22a_v2_s1_step_batches(
        s1_pools, split="a_s1_fit", epochs=2, pairs_per_step=S22A_V2_S1_PAIRS_PER_STEP
    )
    use_batches = [batches[i % len(batches)] for i in range(steps)]
    cfg = S22AV2TrainConfig(
        stage_name="a_s1",
        warmup_steps=min(2 if mock else 4, steps),
        wsd_total_steps=steps,
        wsd_s_end=max(1, int(round(steps * 0.8))),
        ckpt_every=steps,
        cos_ab_every=max(1, steps // 2),
        micro_batch_size=micro_bs,
    )
    opt = create_s22a_v2_optimizer(bundle.model, cfg, device_type=bundle.device.type)
    weighter = DynamicEMAFieldWeighter()
    wsd = WSDController(cfg, total_steps=steps)
    view_cache: dict[str, Any] = {}
    history = []
    for s_idx in range(1, steps + 1):
        history.append(
            run_s22a_v2_tf_train_step(
                bundle, use_batches[s_idx - 1], optimizer=opt, cfg=cfg,
                weighter=weighter, wsd=wsd, step_1based=s_idx, eos_id=eos_id,
                view_cache=view_cache,
            )
        )

    bypass_after = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass["snapshots"]
    )
    fw_end = frozen_weights_sha256(bundle.model)
    fw_ok = fw_start == fw_end
    nonfinite_total = sum(int(r.get("nonfinite_grad_count", 0)) for r in history)
    ckpt_sha = save_verified_v2_checkpoint(
        q2_dir / "checkpoints" / "anchor_base352.pt",
        model=bundle.model,
        stage="a_s1",
        step=steps,
        total_steps=steps,
        is_mock=mock,
        init_seed=22100,
        cfg=cfg,
        optimizer=opt,
        weighter=weighter,
        wsd=wsd,
        history=history,
    )
    del bundle, opt
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    passed = bool(
        bypass_after["passed"]
        and float(bypass_after["max_abs_diff"]) == 0.0
        and fw_ok
        and nonfinite_total == 0
    )
    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q2",
        "is_mock": bool(mock),
        "codec_name": "base352",
        "codec_expected_tokens": base352.expected_signal_tokens,
        "sample_base352_len_chars": len(encoded_352),
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "backend_lock_check": lock_info,
        "execution_mode_locked": exec_mode,
        "execution_mode_used": exec_mode,
        "micro_batch_size_used": micro_bs,
        "use_prefix_cache": use_prefix_cache,
        "steps_run": steps,
        "nonfinite_grad_count": nonfinite_total,
        "frozen_weights_immutable": fw_ok,
        "deceptive_text_bypass": bypass_after,
        "lora_audit": lora_aud,
        "anchor_ckpt_relpath": "checkpoints/anchor_base352.pt",
        "anchor_lora_sha256": ckpt_sha,
        "loss_first": float(history[0]["loss"]),
        "loss_last": float(history[-1]["loss"]),
        "history": history,
        "verdict": "PASS" if passed else "FAIL_Q2_ANCHOR",
        "passed": passed,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(q2_dir / "q2_receipt.json", receipt)
    if not passed:
        raise RuntimeError(f"Q2 anchor failed closed: {receipt['verdict']}")
    return receipt


# ---------------------------------------------------------------------------
# Stage Q3: Stack v2 (A-S1 6-cond -> 3-seed A-D0R -> WSD-512 A-S2, zero leak)
# ---------------------------------------------------------------------------

def _extract_d0r_ctrl_count(
    d0r_rec: Mapping[str, Any],
    *,
    key: str,
    eval_key: str,
    seed_status: str,
) -> tuple[int | None, str]:
    if key in d0r_rec and d0r_rec[key] is not None:
        return int(d0r_rec[key]), "direct_receipt_field"
    ev_blk = d0r_rec.get(eval_key)
    if isinstance(ev_blk, Mapping) and key in ev_blk and ev_blk[key] is not None:
        return int(ev_blk[key]), f"{eval_key}.{key}"
    impl_c = d0r_rec.get("verdict", {}).get("diagnostic_evidence", {}).get("impl_checks")
    if isinstance(impl_c, Mapping) and key in impl_c and impl_c[key] is not None:
        return int(impl_c[key]), "verdict.impl_checks"
    if seed_status == "PASS":
        return 0, "verdict_pass_invariant_zero"
    return None, "missing"


def _extract_raw_binary_vector(raw_vec: Any, *, label: str, mock: bool) -> list[int]:
    if not isinstance(raw_vec, (list, tuple)) or len(raw_vec) == 0:
        if not mock:
            raise RuntimeError(f"Missing required non-empty raw 0/1 binary vector for {label}")
        return []
    out: list[int] = []
    for x in raw_vec:
        if isinstance(x, bool):
            out.append(1 if x else 0)
        elif isinstance(x, int) and x in (0, 1):
            out.append(int(x))
        else:
            raise RuntimeError(f"Non-binary value {x!r} in raw vector for {label}")
    return out


def _derive_root_binary_from_records(
    records: Any,
    *,
    op: str,
) -> list[int]:
    if not isinstance(records, (list, tuple)):
        return []
    by_root: dict[str, list[int]] = {}
    for rec in records:
        if not isinstance(rec, Mapping):
            continue
        if bool(rec.get("is_forced_b2_stratum", False)):
            continue
        if str(rec.get("view_op", "")) != op:
            continue
        rid = str(rec.get("root_id", ""))
        val = rec.get("b_exact_given_gold_a")
        if rid and isinstance(val, (bool, int)) and int(val) in (0, 1):
            by_root.setdefault(rid, []).append(int(val))
    return [int(all(v == 1 for v in by_root[rid])) for rid in sorted(by_root.keys())]


def run_stage_q3(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
) -> dict[str, Any]:
    """Execute Q3: `A-S1 v2` 6-cond gate -> 3-seed `A-D0R` (gate-before-spend) -> `WSD-512 A-S2`."""
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q3_dir = out_dir / "q3"
    q3_dir.mkdir(parents=True, exist_ok=True)

    # Consume verified Q1 ticket BEFORE any cmd_run_a_s1_v2 call!
    bt = lock_backend_tuple(device)
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q3", mock=mock)
    exec_mode = str(lock_info["execution_mode_locked"])
    micro_bs = int(lock_info["execution_mode_params"]["micro_batch_size"])
    use_prefix_cache = bool(lock_info["execution_mode_params"]["use_prefix_cache"])

    # 1. A-S1 v2 + strict 6-condition intersection
    s1_dir = q3_dir / "a_s1"
    s1_receipt = _call_with_supported_kwargs(
        cmd_run_a_s1_v2,
        out_dir=s1_dir,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        ckpt_every=(2 if mock else 32),
        micro_batch_size=micro_bs,
        use_prefix_cache=use_prefix_cache,
    )
    as1_strict = evaluate_as1_strict_6_intersection(s1_receipt["val_audit"])
    s1_ckpt_path = s1_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt_sha = str(s1_receipt["checkpoint_lora_sha256"])

    # Fail-closed: FORMAT_INIT_ONLY issues NO downstream ticket and launches neither A-D0R nor A-S2!
    if (not mock) and (not as1_strict["downstream_ticket_issued"]):
        w01_gv = as1_strict.get("w01_gate_verdict", {})
        val_aud = s1_receipt.get("val_audit", {})
        full_pm = val_aud.get("full_pair_metrics", {})
        hist_s1 = s1_receipt.get("history", [])
        s1_diag_summary = {
            "failed_clauses": list(w01_gv.get("failed_clauses", [])),
            "checks": dict(w01_gv.get("checks", {})),
            "metrics_summary": dict(w01_gv.get("metrics_summary", {})),
            "by_flow": dict(full_pm.get("by_flow", {})),
            "steps_run": len(hist_s1),
            "loss_first": float(hist_s1[0]["loss"]) if hist_s1 else None,
            "loss_last": float(hist_s1[-1]["loss"]) if hist_s1 else None,
            "checkpoint_lora_sha256": s1_ckpt_sha,
        }
        receipt_blocked = {
            "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
            "spec_id": WAVEB_GLUE_SPEC_ID,
            "stage": "q3",
            "is_mock": False,
            "backend_tuple": bt.to_dict(),
            "backend_tuple_sha256": bt.digest_sha256(),
            "backend_lock_check": lock_info,
            "a_s1_strict_gate": as1_strict,
            "a_s1_diagnostic_summary": s1_diag_summary,
            "a_s2_launched": False,
            "downstream_ticket_issued": False,
            "verdict": "BLOCKED_AS1_FORMAT_INIT_ONLY",
            "passed": False,
            "wall_seconds": round(time.monotonic() - t0, 3),
        }
        write_finite_json_lf(q3_dir / "q3_receipt.json", receipt_blocked)
        sys.stderr.write(
            "[q3][blocked_as1] "
            + json.dumps(s1_diag_summary, sort_keys=True, ensure_ascii=True, allow_nan=False)
            + "\n"
        )
        sys.stderr.flush()
        failed_str = ",".join(str(x) for x in s1_diag_summary["failed_clauses"])
        raise RuntimeError(
            "Q3 blocked: A-S1 v2 returned FORMAT_INIT_ONLY (no downstream ticket issued)"
            + (f" [failed_clauses={failed_str}]" if failed_str else "")
        )

    # 2. 3-seed A-D0R (seeds 22100, 22101, 22102) strictly from A-S1
    d0r_seed_receipts: list[dict[str, Any]] = []
    d0r_seed_ckpts: list[Path] = []
    d0r_seed_shas: list[str] = []
    d0r_gate_records: list[dict[str, Any]] = []
    d0r_gate_eval_rows: list[dict[str, Any]] = []
    b_cond_by_seed: dict[str, dict[str, list[int]]] = {}
    raw_b_item_by_seed: dict[str, dict[str, list[int]]] = {}
    raw_b_root_by_seed: dict[str, dict[str, list[int]]] = {}
    raw_root_seed_view_records: list[dict[str, Any]] = []

    for seed in Q3_AD0R_SEEDS:
        seed_dir = q3_dir / "a_d0r" / f"seed_{seed}"
        ckpt_dst = seed_dir / "checkpoints" / "a_s1_final.pt"
        ckpt_dst.parent.mkdir(parents=True, exist_ok=True)
        # Copy verified A-S1 checkpoint bytes into seed dir so cmd_run_a_d0r_v2 runs unmodified
        ckpt_dst.write_bytes(s1_ckpt_path.read_bytes())
        d0r_rec = _call_with_supported_kwargs(
            cmd_run_a_d0r_v2,
            out_dir=seed_dir,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            ckpt_every=(2 if mock else 32),
            run_seed=int(seed),
            micro_batch_size=micro_bs,
            use_prefix_cache=use_prefix_cache,
        )
        d0r_seed_receipts.append(d0r_rec)
        d0r_seed_ckpts.append(seed_dir / "checkpoints" / "a_d0r_final.pt")
        d0r_seed_shas.append(str(d0r_rec["checkpoint_lora_sha256"]))

        ev_f = d0r_rec["eval_full"]
        pv = d0r_rec["per_view_ce"]
        pv_b_4view_raw = pv.get("b_given_gold_a_binary_by_view_4view")
        if not isinstance(pv_b_4view_raw, Mapping):
            raise RuntimeError(
                f"A-D0R seed={seed} missing raw per_view_ce.b_given_gold_a_binary_by_view_4view "
                "(float-to-binary fabrication is forbidden)"
            )
        pv_b_root_raw = pv.get("b_given_gold_a_root_binary_by_view_4view")
        pv_records = pv.get("records")
        if isinstance(pv_records, (list, tuple)):
            for rec in pv_records:
                if isinstance(rec, Mapping):
                    raw_root_seed_view_records.append({"seed": int(seed), **dict(rec)})

        seed_item_vecs: dict[str, list[int]] = {}
        seed_root_vecs: dict[str, list[int]] = {}
        seed_b_cond_vecs: dict[str, list[int]] = {}
        for op in ("T1", "T2", "T12"):
            iv = _extract_raw_binary_vector(
                pv_b_4view_raw.get(op), label=f"seed_{seed}.item.{op}", mock=mock
            )
            seed_item_vecs[op] = iv
            if isinstance(pv_b_root_raw, Mapping) and op in pv_b_root_raw:
                rv = _extract_raw_binary_vector(
                    pv_b_root_raw.get(op), label=f"seed_{seed}.root.{op}", mock=mock
                )
            else:
                rv = _derive_root_binary_from_records(pv_records, op=op)
            seed_root_vecs[op] = rv
            seed_b_cond_vecs[op] = rv if rv else iv

        raw_b_item_by_seed[f"seed_{seed}"] = seed_item_vecs
        raw_b_root_by_seed[f"seed_{seed}"] = seed_root_vecs
        b_cond_by_seed[f"seed_{seed}"] = seed_b_cond_vecs

        seed_status = str(d0r_rec.get("status") or d0r_rec.get("verdict", {}).get("status") or "")
        p68_c, p68_src = _extract_d0r_ctrl_count(
            d0r_rec, key="power_68_count", eval_key="power_68_eval", seed_status=seed_status
        )
        n68_c, n68_src = _extract_d0r_ctrl_count(
            d0r_rec, key="null_68_count", eval_key="null_68_eval", seed_status=seed_status
        )
        impl_c = d0r_rec.get("verdict", {}).get("diagnostic_evidence", {}).get("impl_checks")
        hist = d0r_rec.get("history", [])
        nonfinite_grads = sum(int(r.get("nonfinite_grad_count", 0)) for r in hist)
        if isinstance(impl_c, Mapping) and impl_c.get("nonfinite_grad_count") is not None:
            nonfinite_grads = max(nonfinite_grads, int(impl_c["nonfinite_grad_count"]))
        cache_intact = bool(
            ev_f.get("cache_intact_all", False)
            and d0r_rec.get("clamp_5replay", {}).get("cache_intact_all", True)
            and (bool(impl_c["cache_intact_all"]) if isinstance(impl_c, Mapping) and "cache_intact_all" in impl_c else True)
        )
        bypass_ok = bool(
            d0r_rec.get("deceptive_text_bypass", {}).get("passed", False)
            and (bool(impl_c["bypass_passed"]) if isinstance(impl_c, Mapping) and "bypass_passed" in impl_c else True)
        )
        abs_gap_raw = pv.get("abs_flip_minus_clean_ce")
        abs_gap: float | None = float(abs_gap_raw) if _is_finite_number(abs_gap_raw) else None

        op_rates: dict[str, float | None] = {}
        for op in ("T1", "T2", "T12"):
            vec_use = seed_b_cond_vecs[op]
            if vec_use:
                op_rates[op] = float(sum(vec_use)) / float(len(vec_use))
            else:
                op_rates[op] = None

        rec_row = {
            "seed": int(seed),
            "seed_status": seed_status,
            "b2_comp_strict_roots": int(ev_f["B2"]["comp_strict_roots"]),
            "b2_n_roots": int(ev_f["B2"]["n_roots"]),
            "b_given_gold_a_T1": op_rates["T1"],
            "b_given_gold_a_T2": op_rates["T2"],
            "b_given_gold_a_T12": op_rates["T12"],
            "abs_flip_minus_clean_ce": abs_gap,
            "power_68_count": p68_c,
            "power_68_source": p68_src,
            "null_68_count": n68_c,
            "null_68_source": n68_src,
            "cache_intact_all": cache_intact,
            "bypass_passed": bypass_ok,
            "nonfinite_grad_count": int(nonfinite_grads),
        }
        d0r_gate_records.append(rec_row)
        d0r_gate_eval_rows.append(
            {
                "seed": int(seed),
                "b2_comp_strict_roots": int(ev_f["B2"]["comp_strict_roots"]),
                "b_given_gold_a_T1": (-1.0 if op_rates["T1"] is None else float(op_rates["T1"])),
                "b_given_gold_a_T2": (-1.0 if op_rates["T2"] is None else float(op_rates["T2"])),
                "b_given_gold_a_T12": (-1.0 if op_rates["T12"] is None else float(op_rates["T12"])),
                "abs_flip_minus_clean_ce": (999.0 if abs_gap is None else float(abs_gap)),
                "power_68_count": (-1 if p68_c is None else int(p68_c)),
                "null_68_count": (-1 if n68_c is None else int(n68_c)),
            }
        )

    ad0r_3seed_gate = evaluate_a_d0r_3seed_gate(d0r_gate_eval_rows)
    q12_binom_cal = exact_binomial_gate_calibration()
    q12_bb_cal = exact_shared_root_betabinomial_calibration(0.97, 0.25)

    first_seed_vecs = next(iter(b_cond_by_seed.values()))
    b_vec_len = len(first_seed_vecs["T1"])
    if mock:
        min_b_req = min(2, b_vec_len) if b_vec_len > 0 else 2
        d0r_denominators_ok = True
    else:
        # Fixed denominator lock (Dot #60): NEVER lower min_b_req for shrunk root counts!
        min_b_req = 15
        d0r_denominators_ok = (
            len(d0r_gate_records) == len(Q3_AD0R_SEEDS)
            and all(int(r["b2_n_roots"]) == Q3_AD0R_EXPECTED_N_ROOTS for r in d0r_gate_records)
            and all(
                len(b_cond_by_seed[f"seed_{s}"][op]) == Q3_AD0R_EXPECTED_N_ROOTS
                for s in Q3_AD0R_SEEDS
                for op in ("T1", "T2", "T12")
            )
        )
    q12_b_cond = evaluate_multiseed_b_condition(
        b_cond_by_seed, min_per_seed_per_intervention=min_b_req
    )
    q12_b_cond_passed = bool(q12_b_cond.get("all_seeds_x_interventions_pass", False))

    all_d0r_seeds_ok = all(
        (r["seed_status"] == "PASS")
        and (r["power_68_count"] == 0)
        and (r["null_68_count"] == 0)
        and bool(r["cache_intact_all"])
        and bool(r["bypass_passed"])
        and (int(r["nonfinite_grad_count"]) == 0)
        for r in d0r_gate_records
    )
    pre_as2_ok = bool(
        ad0r_3seed_gate["passed"] and q12_b_cond_passed and all_d0r_seeds_ok and d0r_denominators_ok
    )

    # Gate-before-spend: NEVER call cmd_run_a_s2_v2 if ANY pre-A-S2 condition fails in live mode!
    if (not mock) and (not pre_as2_ok):
        receipt_blocked_d0r = {
            "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
            "spec_id": WAVEB_GLUE_SPEC_ID,
            "stage": "q3",
            "is_mock": False,
            "backend_tuple": bt.to_dict(),
            "backend_tuple_sha256": bt.digest_sha256(),
            "backend_lock_check": lock_info,
            "a_s1_v2_receipt_summary": {
                "raw_status": s1_receipt["status"],
                "checkpoint_relpath": "a_s1/checkpoints/a_s1_final.pt",
                "checkpoint_lora_sha256": s1_ckpt_sha,
                "strict_6_intersection": as1_strict,
            },
            "a_d0r_3seed": {
                "seeds": list(Q3_AD0R_SEEDS),
                "seed_records": d0r_gate_records,
                "seed_lora_sha256s": d0r_seed_shas,
                "gate": ad0r_3seed_gate,
                "q12_binomial_calibration": q12_binom_cal,
                "q12_shared_root_betabinomial_q97_rho25": q12_bb_cal,
                "q12_b_condition_audit": q12_b_cond,
                "b_condition_passed": q12_b_cond_passed,
                "all_d0r_seeds_ok": all_d0r_seeds_ok,
                "pre_as2_gate_passed": False,
                "b_given_gold_a_binary_by_view_4view_by_seed": raw_b_item_by_seed,
                "b_given_gold_a_root_binary_by_view_4view_by_seed": raw_b_root_by_seed,
                "raw_root_seed_view_records": raw_root_seed_view_records,
                "never_claim_48_independent_confirmation_roots": True,
            },
            "a_s2_launched": False,
            "downstream_ticket_issued": False,
            "verdict": "BLOCKED_AD0R_GATE_BEFORE_AS2",
            "passed": False,
            "wall_seconds": round(time.monotonic() - t0, 3),
        }
        write_finite_json_lf(q3_dir / "q3_receipt.json", receipt_blocked_d0r)
        raise RuntimeError(
            "Q3 blocked before A-S2 launch: A-D0R 3-seed/B-condition/control/integrity gate failed"
        )

    # 3. WSD-512 A-S2 strictly from A-S1 (ZERO A-D0R -> A-S2 leak!)
    verified_s1 = guard_no_d0r_to_s2_leak(s1_ckpt_path, expect_mock=mock)
    s2_dir = q3_dir / "a_s2"
    s2_receipt = _call_with_supported_kwargs(
        cmd_run_a_s2_v2,
        out_dir=s2_dir,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        source_ckpt=s1_ckpt_path,
        ckpt_every=(2 if mock else 32),
        micro_batch_size=micro_bs,
        use_prefix_cache=use_prefix_cache,
    )
    if str(s2_receipt["source_a_s1_lora_sha256"]) != str(verified_s1["lora_sha256"]):
        raise RuntimeError("A-S2 source_a_s1_lora_sha256 mismatch!")
    if s2_receipt.get("d0r_weights_migrated") is not False:
        raise RuntimeError("A-D0R weight migration flag violation in A-S2 receipt!")
    if str(s2_receipt["source_a_s1_lora_sha256"]) in set(d0r_seed_shas):
        raise RuntimeError("A-D0R -> A-S2 weight leak detected via matching SHA-256!")

    # Verify Q14 lagged training-only EMA W_10^addr contract (all 7 Dot #58 fields locked)
    ema_q14 = LaggedTrainingOnlyW10EMA()
    ema_state = ema_q14.state_dict()

    # Read REAL measured fields directly from s2_receipt (NO CF64->T12 alias, NO hardcoded 0 controls!)
    val_ev = s2_receipt.get("a_s2_val64_eval")
    nd_ev = s2_receipt.get("b2_nondeg64_eval")
    t12_ev = s2_receipt.get("t12_independent_eval")
    p68_ev = s2_receipt.get("power_68_eval")
    n68_ev = s2_receipt.get("null_68_eval")
    s2_gate_rec = _extract_a_s2_gate_dict(s2_receipt)

    missing_as2_fields: list[str] = []
    if not (isinstance(val_ev, Mapping) and "B2" in val_ev and "CF64" in val_ev):
        missing_as2_fields.append("a_s2_val64_eval")
    if not (isinstance(nd_ev, Mapping) and "strict_roots_both_queries" in nd_ev and "n_roots" in nd_ev):
        missing_as2_fields.append("b2_nondeg64_eval")
    if not (
        isinstance(t12_ev, Mapping)
        and "strict_exact" in t12_ev
        and "n_items" in t12_ev
        and int(t12_ev["n_items"]) > 0
        and bool(t12_ev.get("independent_of_cf64_evaluator", False))
    ):
        missing_as2_fields.append("t12_independent_eval")
    if not (isinstance(p68_ev, Mapping) and "power_68_count" in p68_ev and p68_ev["power_68_count"] is not None):
        missing_as2_fields.append("power_68_eval")
    if not (isinstance(n68_ev, Mapping) and "null_68_count" in n68_ev and n68_ev["null_68_count"] is not None):
        missing_as2_fields.append("null_68_eval")
    if not (isinstance(s2_gate_rec, Mapping) and "passed" in s2_gate_rec):
        missing_as2_fields.append("a_s2_gate")

    as2_fields_present = len(missing_as2_fields) == 0

    if isinstance(val_ev, Mapping) and isinstance(nd_ev, Mapping):
        branch_sel = select_wsd_branch_blind(
            [
                {
                    "eval_split": "a_s2_val64",
                    "s_end": 410 if not mock else 2,
                    "total_steps": S22A_V2_WSD_TOTAL_STEPS if not mock else 4,
                    S22A_V2_OFFICIAL_ROOT_GATE_METRIC: int(val_ev["B2"]["comp_strict_roots"]),
                    "B2_NONDEG64_strict_roots": int(nd_ev["strict_roots_both_queries"]),
                    "val_mean_ce": 0.0,
                }
            ]
        )
    else:
        branch_sel = {"selection_mode": "UNAVAILABLE_MISSING_EVAL", "n_candidates": 0}

    if as2_fields_present:
        assert isinstance(val_ev, Mapping) and isinstance(nd_ev, Mapping)
        assert isinstance(t12_ev, Mapping) and isinstance(p68_ev, Mapping) and isinstance(n68_ev, Mapping)
        assert isinstance(s2_gate_rec, Mapping)
        b2_n_obs = int(val_ev["B2"]["n_roots"])
        cf64_n_obs = int(val_ev["CF64"]["n_roots"])
        nd_n_obs = int(nd_ev["n_roots"])
        t12_n_obs = int(t12_ev["n_items"])
        as2_ctrl_den_ok = True
        for cblk in (p68_ev, n68_ev):
            pe = cblk.get("panel_eval")
            if isinstance(pe, Mapping):
                b2_pe = pe.get("B2")
                if not isinstance(b2_pe, Mapping) or int(b2_pe.get("n_roots", -1)) != Q3_AS2_EXPECTED_CTRL_N:
                    as2_ctrl_den_ok = False
        as2_denominators_ok = True if mock else (
            b2_n_obs == Q3_AS2_EXPECTED_B2_N
            and cf64_n_obs == Q3_AS2_EXPECTED_CF64_N
            and nd_n_obs == Q3_AS2_EXPECTED_NONDEG64_N
            and t12_n_obs == Q3_AS2_EXPECTED_T12_N
            and as2_ctrl_den_ok
        )
        as2_gate = evaluate_a_s2_gate_v2(
            b2_comp_strict=int(val_ev["B2"]["comp_strict_roots"]),
            cf64_strict=int(val_ev["CF64"]["strict_roots"]),
            nondeg64_strict=int(nd_ev["strict_roots_both_queries"]),
            t12_strict=int(t12_ev["strict_exact"]),
            power_68_count=int(p68_ev["power_68_count"]),
            null_68_count=int(n68_ev["null_68_count"]),
            b2_n=b2_n_obs,
            t12_n=t12_n_obs,
            nondeg64_n=nd_n_obs,
        )
        s2_gate_rec_passed = bool(s2_gate_rec["passed"])
        ctrl_intact_ok = bool(
            p68_ev.get("cache_intact_all", True)
            and p68_ev.get("ctrl_twin_identical_all", True)
            and n68_ev.get("cache_intact_all", True)
            and n68_ev.get("ctrl_twin_identical_all", True)
            and t12_ev.get("cache_intact_all", True)
        )
    else:
        as2_denominators_ok = False
        as2_gate = {
            "passed": False,
            "status": "FAIL_MISSING_AS2_MEASURED_FIELDS",
            "missing_fields": missing_as2_fields,
        }
        s2_gate_rec_passed = False
        ctrl_intact_ok = False

    integrity_ok = bool(
        verified_s1["stage"] == "a_s1"
        and (s2_receipt.get("d0r_weights_migrated") is False)
        and s2_receipt["deceptive_text_bypass"]["passed"]
        and (bool(val_ev.get("cache_intact_all", False)) if isinstance(val_ev, Mapping) else False)
        and (bool(nd_ev.get("cache_intact_all", False)) if isinstance(nd_ev, Mapping) else False)
        and (ctrl_intact_ok if as2_fields_present else (not mock))
    )
    if mock:
        integrity_ok = bool(
            verified_s1["stage"] == "a_s1"
            and (s2_receipt.get("d0r_weights_migrated") is False)
            and s2_receipt["deceptive_text_bypass"]["passed"]
            and (bool(val_ev.get("cache_intact_all", False)) if isinstance(val_ev, Mapping) else False)
            and (bool(nd_ev.get("cache_intact_all", False)) if isinstance(nd_ev, Mapping) else False)
            and (ctrl_intact_ok if as2_fields_present else False)
        )
    live_gate_passed = bool(
        as1_strict["passed"]
        and pre_as2_ok
        and as2_fields_present
        and as2_denominators_ok
        and as2_gate["passed"]
        and s2_gate_rec_passed
        and integrity_ok
    )
    if not integrity_ok:
        verdict = "FAIL_INTEGRITY"
        ticket_issued = False
    elif not as2_fields_present and not mock:
        verdict = "FAIL_MISSING_AS2_MEASURED_FIELDS"
        ticket_issued = False
    elif mock:
        verdict = "PASS_MOCK_DIAGNOSTIC"
        ticket_issued = False
    elif live_gate_passed:
        verdict = "PASS"
        ticket_issued = True
    else:
        verdict = "FAIL_Q3_GATE"
        ticket_issued = False

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q3",
        "is_mock": bool(mock),
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "backend_lock_check": lock_info,
        "execution_mode_locked": exec_mode,
        "micro_batch_size_used": micro_bs,
        "use_prefix_cache": use_prefix_cache,
        "a_s1_v2_receipt_summary": {
            "raw_status": s1_receipt["status"],
            "checkpoint_relpath": "a_s1/checkpoints/a_s1_final.pt",
            "checkpoint_lora_sha256": s1_ckpt_sha,
            "strict_6_intersection": as1_strict,
        },
        "downstream_ticket_issued": ticket_issued,
        "mock_diagnostic_continue_without_ticket": bool(mock and not ticket_issued),
        "a_s2_launched": True,
        "a_d0r_3seed": {
            "seeds": list(Q3_AD0R_SEEDS),
            "seed_records": d0r_gate_records,
            "seed_lora_sha256s": d0r_seed_shas,
            "gate": ad0r_3seed_gate,
            "q12_binomial_calibration": q12_binom_cal,
            "q12_shared_root_betabinomial_q97_rho25": q12_bb_cal,
            "q12_b_condition_audit": q12_b_cond,
            "b_condition_passed": q12_b_cond_passed,
            "all_d0r_seeds_ok": all_d0r_seeds_ok,
            "pre_as2_gate_passed": pre_as2_ok,
            "b_given_gold_a_binary_by_view_4view_by_seed": raw_b_item_by_seed,
            "b_given_gold_a_root_binary_by_view_4view_by_seed": raw_b_root_by_seed,
            "raw_root_seed_view_records": raw_root_seed_view_records,
            "never_claim_48_independent_confirmation_roots": True,
        },
        "a_s2_wsd512": {
            "source_stage_verified": "a_s1",
            "source_a_s1_lora_sha256": s1_ckpt_sha,
            "d0r_weights_migrated": False,
            "zero_d0r_to_s2_leak_verified": True,
            "checkpoint_relpath": "a_s2/checkpoints/a_s2_final.pt",
            "checkpoint_lora_sha256": str(s2_receipt["checkpoint_lora_sha256"]),
            "selection_mode": branch_sel.get("selection_mode"),
            "wsd_blind_branch_selection": branch_sel,
            "t12_independent_eval": t12_ev,
            "power_68_eval": p68_ev,
            "null_68_eval": n68_ev,
            "a_exact": s2_receipt.get("a_exact"),
            "u_gt_v_n": s2_receipt.get("u_gt_v_n"),
            "u_gt_v_err_a": s2_receipt.get("u_gt_v_err_a"),
            "a_s2_gate_receipt_passed": s2_gate_rec_passed,
            "a_s2_gate": as2_gate,
            "missing_as2_fields": missing_as2_fields,
            "q14_lagged_ema_w10_state": ema_state,
        },
        "integrity_passed": integrity_ok,
        "live_gate_passed": live_gate_passed,
        "verdict": verdict,
        "passed": bool(verdict in ("PASS", "PASS_MOCK_DIAGNOSTIC")),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(q3_dir / "q3_receipt.json", receipt)
    if not receipt["passed"]:
        raise RuntimeError(f"Q3 failed closed with verdict={verdict}")
    return receipt


# ---------------------------------------------------------------------------
# Stage Q4: 3-Arm Signed Decimal Codecs + Dot #58 Dual T_ORACLE Gate (No alpha63!)
# ---------------------------------------------------------------------------

def _blocked_q4_arm_entry(
    *,
    cname: str,
    expected_tokens: int,
    canon_ref_sha: str | None,
    n_or: int,
    reason: str,
    a_s1_blocked: bool,
    a_s2_blocked: bool,
    a_s1_strict: Mapping[str, Any] | None,
    a_s2_gate: Mapping[str, Any] | None,
    snr_ood_verdict: str,
    wall_seconds: float = 0.0,
    suffix_spec_id: str | None = None,
) -> dict[str, Any]:
    eff_suffix = suffix_spec_id or (
        S22V2_SUFFIX_V1_SPEC_ID
        if (cname == "base352" or _format_s22a_user_suffix_canon_v1 is None)
        else S22V2_SUFFIX_CANON_SPEC_ID
    )
    return {
        "codec_name": cname,
        "expected_signal_tokens": expected_tokens,
        "arm_ckpt_relpath": None,
        "suffix_spec_id": eff_suffix,
        "canon_v1_wired": bool(eff_suffix == S22V2_SUFFIX_CANON_SPEC_ID),
        "wall_seconds": round(float(wall_seconds), 3),
        "qualified": False,
        "a_s1_blocked": bool(a_s1_blocked),
        "a_s2_blocked": bool(a_s2_blocked),
        "block_reason": reason,
        "a_s1_strict_gate": dict(a_s1_strict) if a_s1_strict is not None else None,
        "a_s2_gate": dict(a_s2_gate) if a_s2_gate is not None else None,
        "layer1_physical_oracle_table": {
            "canonical_table_sha256": canon_ref_sha,
            "snr_grid_db": list(Q4_TORACLE_SNR_GRID_DB),
            "n_roots_per_snr": int(n_or),
        },
        "layer2_serializer_and_rulehost": {
            "roundtrip_verified": True,
            "rule_host_hits_by_snr": None,
        },
        "layer3_frozen_host_free_run": {
            "t_oracle_hits_by_snr": None,
            "dual_t_oracle_gate": {"passed": False, "reason": reason},
            "a_exact": None,
            "u_gt_v_n": None,
            "u_gt_v_err_a": None,
        },
        "t_oracle_hits_by_snr": None,
        "rule_host_hits_by_snr": None,
        "dual_t_oracle_gate": {"passed": False, "reason": reason},
        "a_exact": None,
        "u_gt_v_n": None,
        "u_gt_v_err_a": None,
        "snr_ood_verdict": snr_ood_verdict,
    }


def _extract_field_metrics_from_s2_receipt(
    s2_rec: Mapping[str, Any] | None,
) -> tuple[float | None, int | None, float | None]:
    """Extract genuine field-level `a_exact`, `u_gt_v_n`, and `u_gt_v_err_a` from `a_s2_v2_receipt.json`."""
    if not isinstance(s2_rec, Mapping):
        return None, None, None
    raw_a = s2_rec.get("a_exact")
    a_val = float(raw_a) if _is_finite_number(raw_a) else None
    raw_n = s2_rec.get("u_gt_v_n")
    u_n = int(raw_n) if (not isinstance(raw_n, bool) and raw_n is not None) else None
    if u_n is None or u_n <= 0:
        return a_val, u_n, None
    raw_err = s2_rec.get("u_gt_v_err_a")
    u_err = float(raw_err) if _is_finite_number(raw_err) else None
    return a_val, u_n, u_err


def run_stage_q4(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
    codecs: Sequence[str] = Q4_ALLOWED_CODECS_3ARM,
    a_s2_ckpt: Path | None = None,
) -> dict[str, Any]:
    """Execute Q4: 3-arm signed decimal codec matrix + Dot #58 dual `T_ORACLE` gate."""
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q4_dir = out_dir / "q4"
    q4_dir.mkdir(parents=True, exist_ok=True)

    # Hard policy ban: NEVER allow alpha63 into Q4 / 1B-T / blind64
    validated_codecs = validate_q4_codec_allowlist(codecs, target="1B-T")
    bt = lock_backend_tuple(device)
    # Consume verified Q1 AND Q3 receipts BEFORE any arm training/eval!
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q4", mock=mock)
    _verify_q3_receipt_for_q4(out_dir, bt.digest_sha256(), mock=mock)

    tok, tok_meta_raw = try_load_local_qwen35_tokenizer()
    if tok is None:
        tok = MockQwen35CodecTokenizer()
        is_real_tok = False
        tok_meta = {
            "available": False,
            "is_real_qwen_tokenizer": False,
            "tokenizer_json_sha256": None,
            "fallback_mock": True,
        }
    else:
        is_real_tok = bool(tok_meta_raw.get("is_real_qwen_tokenizer", False))
        tok_meta = {
            "available": bool(tok_meta_raw.get("available", True)),
            "is_real_qwen_tokenizer": is_real_tok,
            "repo_id": tok_meta_raw.get("repo_id"),
            "revision": tok_meta_raw.get("revision"),
            "tokenizer_json_sha256": tok_meta_raw.get("tokenizer_json_sha256"),
            "vocab_size": tok_meta_raw.get("vocab_size"),
            "fallback_mock": False,
        }
    # Capture tokenizer binding metadata BEFORE any MockQwen35CodecTokenizer interning side-effects!
    tok_bindings_by_codec: dict[str, dict[str, Any]] = {
        cname: _extract_tokenizer_binding_metadata(tok, tok_meta_raw, cname)
        for cname in validated_codecs
    }
    first_tok_bind = tok_bindings_by_codec[validated_codecs[0]]
    tok_meta["vocab_size"] = first_tok_bind["tokenizer_vocab_size"]
    tok_meta["eos_token_id"] = first_tok_bind["tokenizer_eos_token_id"]

    # 1. Verify merge safety, canonical pre-render digest invariance, and SNR-shift OOD drift
    syn_10db = generate_synthetic_snr_states(10.0, n_states=8, seed=2204)
    canon_ref_sha: str | None = None
    merge_audits: dict[str, Any] = {}
    hook_checks: dict[str, Any] = {}

    for cname in validated_codecs:
        spec = get_signed_codec(cname, target="1B-T", allow_disqualified_negctrl=False)
        for st in syn_10db:
            assert_roundtrip(spec, st)
        merge_audits[cname] = audit_codec_merges(spec, tok, sample_states=syn_10db)
        hook = PromptBlindCodecRenderHook(cname, target="1B-T", allow_disqualified_negctrl=False)
        r0 = hook.render_sealed_table
        rendered = render_signal_table(
            cname, syn_10db[0], target="1B-T", allow_disqualified_negctrl=False, newline_wrapped=True
        )
        if canon_ref_sha is None:
            canon_ref_sha = rendered.canonical_table_sha256
        elif rendered.canonical_table_sha256 != canon_ref_sha:
            raise RuntimeError(f"Canonical pre-render SHA mismatch for codec={cname}")
        hook_checks[cname] = {
            "expected_signal_tokens": spec.expected_signal_tokens,
            "canonical_table_sha256": rendered.canonical_table_sha256,
            "rendered_table_sha256": rendered.rendered_table_sha256,
            "requires_newline_wrap": bool(spec.requires_newline_wrap),
            "hash_verified": bool(rendered.verify_hashes()),
            "hook_codec_name": r0.__self__.codec_name,  # type: ignore[attr-defined]
        }

    # Include negative-control SNR-shift audit for alpha63 strictly in diagnostic_audit mode
    snr_audit_primary = audit_snr_shift_token_coverage(
        codec_names=validated_codecs,
        snr_grid_db=Q4_TORACLE_SNR_GRID_DB,
        n_train_states=(32 if mock else 128),
        n_eval_states=(16 if mock else 64),
        tokenizer=tok,
    )
    snr_audit_alpha63_negctrl = audit_snr_shift_token_coverage(
        codec_names=(S22V2_NEGCTRL_CODEC,),
        snr_grid_db=Q4_TORACLE_SNR_GRID_DB,
        n_train_states=(32 if mock else 128),
        n_eval_states=(16 if mock else 64),
        tokenizer=tok,
    )

    alias_v1_audit = audit_alias_bpe_consistency(tok, suffix_spec_id=S22V2_SUFFIX_V1_SPEC_ID)
    alias_canon_audit = audit_alias_bpe_consistency(tok, suffix_spec_id=S22V2_SUFFIX_CANON_SPEC_ID)

    # 2. Run dual T_ORACLE (0, 5, 10, 20 dB) across all 3 signed-decimal arms with verified hosts
    exec_mode = str(lock_info["execution_mode_locked"])
    q4_eval_mode = _map_q1_mode_to_hol_mode(exec_mode)
    micro_bs = int(lock_info["execution_mode_params"]["micro_batch_size"])
    use_prefix_cache = bool(lock_info["execution_mode_params"]["use_prefix_cache"])
    n_or = 4 if mock else 64
    base_ckpt_use = a_s2_ckpt
    if base_ckpt_use is None:
        cand = out_dir / "q3" / "a_s2" / "checkpoints" / "a_s2_final.pt"
        if cand.is_file():
            base_ckpt_use = cand
    q3_s2_rec_path = out_dir / "q3" / "a_s2" / "a_s2_v2_receipt.json"
    q3_s2_rec = read_json(q3_s2_rec_path) if q3_s2_rec_path.is_file() else None

    fe = PromptBlindPhysicalFrontend1BTV2()
    q4_calib_panels: tuple[Any, ...] = ("B2_NONDEG64",)
    panels_by_snr = {
        snr: build_shared_panels_for_cell_v2(
            0.0,
            snr,
            base_split=STAGE22_1B_V2_Q4_CALIB_SPLIT,
            n_roots=n_or,
            panels=q4_calib_panels,
            verify_oracle=True,
        )["B2_NONDEG64"]
        for snr in Q4_TORACLE_SNR_GRID_DB
    }
    q4_calib_root_ids = sorted(
        {str(r.root_id_core).strip() for r in panels_by_snr[Q4_TORACLE_SNR_GRID_DB[0]]}
    )

    arm_metrics: dict[str, Any] = {}
    arm_ckpts_rel: dict[str, str | None] = {}
    arm_ckpt_paths: dict[str, Path | None] = {}
    arm_lineage: dict[str, dict[str, str | None]] = {}

    for cname in validated_codecs:
        arm_t0 = time.monotonic()
        arm_suffix_spec_id = (
            S22V2_SUFFIX_V1_SPEC_ID
            if (cname == "base352" or _format_s22a_user_suffix_canon_v1 is None)
            else S22V2_SUFFIX_CANON_SPEC_ID
        )
        spec = get_signed_codec(cname, target="1B-T", allow_disqualified_negctrl=False)
        ood_verdict = str(snr_audit_primary["codecs"][cname]["disqualification_verdict"])
        arm_ckpt_path: Path | None = None
        arm_s1_sha: str | None = None
        arm_s2_sha: str | None = None
        arm_s2_rec: Mapping[str, Any] | None = None

        if mock:
            # Never bind Q3's base352 checkpoint/SHA to non-base352 mock arms (Dot #60 codec binding!)
            arm_s2_rec = q3_s2_rec
            if cname == "base352":
                arm_ckpt_path = base_ckpt_use
                if isinstance(q3_s2_rec, Mapping):
                    arm_s1_sha = q3_s2_rec.get("source_a_s1_lora_sha256")
                    arm_s2_sha = q3_s2_rec.get("checkpoint_lora_sha256")
            else:
                arm_ckpt_path = None
                arm_s1_sha = None
                arm_s2_sha = None
        else:
            # Live mode: NEVER bypass A-S1 / A-S2 qualification merely because a .pt exists on disk!
            if cname == "base352" and base_ckpt_use is not None:
                arm_s2_dir = base_ckpt_use.parent.parent
                cand_s1_dir = arm_s2_dir.parent / "a_s1"
                arm_s1_dir = cand_s1_dir if cand_s1_dir.is_dir() else (out_dir / "q3" / "a_s1")
                arm_s1_ckpt = arm_s1_dir / "checkpoints" / "a_s1_final.pt"
                arm_s2_ckpt_p = base_ckpt_use
            else:
                arm_dir = q4_dir / "arms" / cname
                arm_s1_dir = arm_dir / "a_s1"
                arm_s2_dir = arm_dir / "a_s2"
                arm_s1_ckpt = arm_s1_dir / "checkpoints" / "a_s1_final.pt"
                arm_s2_ckpt_p = arm_s2_dir / "checkpoints" / "a_s2_final.pt"

            s1_rec_path = arm_s1_dir / "a_s1_v2_receipt.json"
            s2_rec_path = arm_s2_dir / "a_s2_v2_receipt.json"

            # Train A-S1 only for non-base352 arms that lack both receipt and ckpt
            if cname != "base352" and (not s1_rec_path.is_file() or not arm_s1_ckpt.is_file()):
                _call_with_supported_kwargs(
                    cmd_run_a_s1_v2,
                    out_dir=arm_s1_dir,
                    device=device,
                    dtype_str=dtype_str,
                    mock=False,
                    ckpt_every=32,
                    codec_name=cname,
                    micro_batch_size=micro_bs,
                    use_prefix_cache=use_prefix_cache,
                    suffix_spec_id=arm_suffix_spec_id,
                )

            if not s1_rec_path.is_file() or not arm_s1_ckpt.is_file():
                arm_metrics[cname] = _blocked_q4_arm_entry(
                    cname=cname,
                    expected_tokens=spec.expected_signal_tokens,
                    canon_ref_sha=canon_ref_sha,
                    n_or=n_or,
                    reason="MISSING_A_S1_RECEIPT_OR_CHECKPOINT",
                    a_s1_blocked=True,
                    a_s2_blocked=True,
                    a_s1_strict=None,
                    a_s2_gate=None,
                    snr_ood_verdict=ood_verdict,
                    wall_seconds=time.monotonic() - arm_t0,
                    suffix_spec_id=arm_suffix_spec_id,
                )
                arm_ckpts_rel[cname] = None
                arm_ckpt_paths[cname] = None
                arm_lineage[cname] = {"a_s1_lora_sha256": None, "a_s2_lora_sha256": None}
                continue

            s1_arm_rec = read_json(s1_rec_path)
            s1_arm_strict = evaluate_as1_strict_6_intersection(s1_arm_rec["val_audit"])
            s1_ckpt_meta = load_verified_v2_checkpoint(
                arm_s1_ckpt, expected_stage="a_s1", expect_mock=False, forbid_stage="a_d0r"
            )
            s1_lineage_ok = bool(
                s1_arm_rec.get("is_mock") is False
                and str(s1_arm_rec.get("codec_name", "")) == cname
                and str(s1_ckpt_meta["lora_sha256"]) == str(s1_arm_rec.get("checkpoint_lora_sha256", ""))
            )
            if (not s1_arm_strict["downstream_ticket_issued"]) or (not s1_lineage_ok):
                arm_metrics[cname] = _blocked_q4_arm_entry(
                    cname=cname,
                    expected_tokens=spec.expected_signal_tokens,
                    canon_ref_sha=canon_ref_sha,
                    n_or=n_or,
                    reason=(
                        "BLOCKED_AS1_FORMAT_INIT_ONLY"
                        if not s1_arm_strict["downstream_ticket_issued"]
                        else "BLOCKED_AS1_LINEAGE_OR_CODEC_MISMATCH"
                    ),
                    a_s1_blocked=True,
                    a_s2_blocked=True,
                    a_s1_strict=s1_arm_strict,
                    a_s2_gate=None,
                    snr_ood_verdict=ood_verdict,
                    wall_seconds=time.monotonic() - arm_t0,
                    suffix_spec_id=arm_suffix_spec_id,
                )
                arm_ckpts_rel[cname] = None
                arm_ckpt_paths[cname] = None
                arm_lineage[cname] = {"a_s1_lora_sha256": None, "a_s2_lora_sha256": None}
                continue

            verified_arm_s1 = guard_no_d0r_to_s2_leak(arm_s1_ckpt, expect_mock=False)
            arm_s1_sha = str(verified_arm_s1["lora_sha256"])

            # Train A-S2 only for non-base352 arms lacking both receipt and ckpt
            if cname != "base352" and (not s2_rec_path.is_file() or not arm_s2_ckpt_p.is_file()):
                _call_with_supported_kwargs(
                    cmd_run_a_s2_v2,
                    out_dir=arm_s2_dir,
                    device=device,
                    dtype_str=dtype_str,
                    mock=False,
                    source_ckpt=arm_s1_ckpt,
                    ckpt_every=32,
                    codec_name=cname,
                    micro_batch_size=micro_bs,
                    use_prefix_cache=use_prefix_cache,
                    suffix_spec_id=arm_suffix_spec_id,
                )

            if not s2_rec_path.is_file() or not arm_s2_ckpt_p.is_file():
                arm_metrics[cname] = _blocked_q4_arm_entry(
                    cname=cname,
                    expected_tokens=spec.expected_signal_tokens,
                    canon_ref_sha=canon_ref_sha,
                    n_or=n_or,
                    reason="MISSING_A_S2_RECEIPT_OR_CHECKPOINT",
                    a_s1_blocked=False,
                    a_s2_blocked=True,
                    a_s1_strict=s1_arm_strict,
                    a_s2_gate=None,
                    snr_ood_verdict=ood_verdict,
                    wall_seconds=time.monotonic() - arm_t0,
                    suffix_spec_id=arm_suffix_spec_id,
                )
                arm_ckpts_rel[cname] = None
                arm_ckpt_paths[cname] = None
                arm_lineage[cname] = {"a_s1_lora_sha256": arm_s1_sha, "a_s2_lora_sha256": None}
                continue

            s2_arm_rec = read_json(s2_rec_path)
            s2_gate_d = _extract_a_s2_gate_dict(s2_arm_rec)
            s2_ckpt_meta = load_verified_v2_checkpoint(
                arm_s2_ckpt_p,
                expected_stage="a_s2",
                expect_mock=False,
                forbid_stage="a_d0r",
                expected_codec_name=cname,
            )
            s2_lineage_ok = bool(
                s2_arm_rec.get("is_mock") is False
                and str(s2_arm_rec.get("codec_name", "")) == cname
                and str(s2_ckpt_meta.get("codec_name", "")) == cname
                and s2_arm_rec.get("d0r_weights_migrated") is False
                and str(s2_arm_rec.get("source_a_s1_lora_sha256", "")) == arm_s1_sha
                and str(s2_ckpt_meta["lora_sha256"]) == str(s2_arm_rec.get("checkpoint_lora_sha256", ""))
                and str(s2_ckpt_meta.get("source_checkpoint_sha256", "")) == arm_s1_sha
            )
            s2_gate_ok = isinstance(s2_gate_d, Mapping) and (s2_gate_d.get("passed") is True)
            if (not s2_lineage_ok) or (not s2_gate_ok):
                arm_metrics[cname] = _blocked_q4_arm_entry(
                    cname=cname,
                    expected_tokens=spec.expected_signal_tokens,
                    canon_ref_sha=canon_ref_sha,
                    n_or=n_or,
                    reason=(
                        "BLOCKED_AS2_LINEAGE_OR_CODEC_MISMATCH"
                        if not s2_lineage_ok
                        else "BLOCKED_AS2_GATE_FAILED"
                    ),
                    a_s1_blocked=False,
                    a_s2_blocked=True,
                    a_s1_strict=s1_arm_strict,
                    a_s2_gate=s2_gate_d,
                    snr_ood_verdict=ood_verdict,
                    wall_seconds=time.monotonic() - arm_t0,
                    suffix_spec_id=arm_suffix_spec_id,
                )
                arm_ckpts_rel[cname] = None
                arm_ckpt_paths[cname] = None
                arm_lineage[cname] = {"a_s1_lora_sha256": arm_s1_sha, "a_s2_lora_sha256": None}
                continue

            arm_s2_sha = str(s2_ckpt_meta["lora_sha256"])
            arm_s2_rec = s2_arm_rec
            arm_ckpt_path = arm_s2_ckpt_p

        arm_ckpt_paths[cname] = arm_ckpt_path
        if arm_ckpt_path is not None:
            try:
                arm_ckpts_rel[cname] = arm_ckpt_path.resolve().relative_to(out_dir.resolve()).as_posix()
            except ValueError:
                arm_ckpts_rel[cname] = arm_ckpt_path.name
        else:
            arm_ckpts_rel[cname] = None
        arm_lineage[cname] = {"a_s1_lora_sha256": arm_s1_sha, "a_s2_lora_sha256": arm_s2_sha}

        bundle = None if mock else _load_frozen_host_for_eval(
            ckpt_path=arm_ckpt_path, device=device, dtype_str=dtype_str, mock=False
        )[0]
        hits_by_snr: dict[str, int] = {}
        rule_hits_by_snr: dict[str, int] = {}
        canon_v1_queries_rendered = 0
        try:
            for snr in Q4_TORACLE_SNR_GRID_DB:
                roots = panels_by_snr[snr]
                r_ok_cnt = 0
                rule_ok_cnt = 0
                for root in roots:
                    meta = PermittedPhysicalMetadataV2(
                        frontend_name="T_ORACLE",
                        mode="full",
                        allow_diagnostic_oracle=True,
                        oracle_diagnostics=OracleDiagnosticMetadata(starts=root.starts, omegas=root.omegas),
                        pilot_template=root.pilot_template,
                        codec_name=cname,
                    )
                    sealed = fe.extract_and_seal(root.pages_i16["CLEAN"], meta, codec_renderer=spec.encode_state)
                    q_raw = root.queries_by_page["CLEAN"][0]
                    q, q_suffix_spec = _render_q4_query_for_codec(q_raw, root.aliases, cname)
                    if q_suffix_spec == S22V2_SUFFIX_CANON_SPEC_ID:
                        canon_v1_queries_rendered += 1
                    _, rh_ok, _ = solve_sealed_table_rule_host(sealed.state, q, root.aliases)
                    rule_ok_cnt += int(rh_ok)
                    if mock:
                        # Fast deterministic mock scoring: physical oracle fidelity recorded separately
                        r_ok_cnt += int(rh_ok)
                    elif q4_eval_mode == "SERIAL_NO_CACHE":
                        # Live Q1 serial-no-cache lock: MUST NOT invoke cached prefill or batched fork!
                        from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import (
                            _serial_no_cache_generate_s20_strict,
                        )

                        assert bundle is not None
                        res_s = _serial_no_cache_generate_s20_strict(
                            bundle,
                            sealed,
                            q,
                            gate_mode="prefix_latched",
                        )
                        r_ok_cnt += int(bool(res_s["strict_correct"]))
                    else:
                        # Live batched/cached host decode through exact sealed table bytes (no monkeypatching)
                        from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import (
                            _prefill_sealed_v2,
                            batched_fork_and_generate_s20_strict,
                        )
                        from research.stage22_phys_1b_v2.frontend_1bt_v2 import attach_late_query_v2

                        assert bundle is not None
                        parent = _prefill_sealed_v2(bundle, sealed, gate_mode="prefix_latched")
                        env = attach_late_query_v2(sealed, q.user_suffix)
                        _, _, s_ids = render_s20_chat_segments(
                            bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
                        )
                        res_l = batched_fork_and_generate_s20_strict(
                            bundle.model,
                            bundle.tokenizer,
                            parent,
                            queries=(q,),
                            suffix_ids_list=(s_ids,),
                            device=bundle.device,
                            dtype=bundle.dtype,
                            verify_parent_immutable=True,
                        )
                        r_ok_cnt += int(bool(res_l[0]["strict_correct"]))
                hits_by_snr[f"{snr:g}dB"] = r_ok_cnt
                rule_hits_by_snr[f"{snr:g}dB"] = rule_ok_cnt
        finally:
            if bundle is not None:
                del bundle
                gc.collect()
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()

        dual_gate = evaluate_dual_t_oracle_gate(
            hits_0db=hits_by_snr["0dB"],
            hits_5db=hits_by_snr["5dB"],
            hits_10db=hits_by_snr["10dB"],
            n_roots=n_or,
        )
        # Genuine field-level A_exact and u>v ERR_A from the arm's a_s2_v2_receipt.json (NEVER 10dB strict!)
        a_exact_val, u_gt_v_n_val, u_gt_v_err_a_val = _extract_field_metrics_from_s2_receipt(arm_s2_rec)
        arm_wall_s = round(time.monotonic() - arm_t0, 3)
        arm_metrics[cname] = {
            "codec_name": cname,
            "expected_signal_tokens": spec.expected_signal_tokens,
            "arm_ckpt_relpath": arm_ckpts_rel[cname],
            "suffix_spec_id": arm_suffix_spec_id,
            "canon_v1_wired": bool(canon_v1_queries_rendered > 0),
            "canon_v1_queries_rendered": int(canon_v1_queries_rendered),
            "wall_seconds": arm_wall_s,
            "qualified": True,
            "a_s1_blocked": False,
            "a_s2_blocked": False,
            "a_s1_lora_sha256": arm_s1_sha,
            "a_s2_lora_sha256": arm_s2_sha,
            "layer1_physical_oracle_table": {
                "canonical_table_sha256": canon_ref_sha,
                "snr_grid_db": list(Q4_TORACLE_SNR_GRID_DB),
                "n_roots_per_snr": int(n_or),
            },
            "layer2_serializer_and_rulehost": {
                "roundtrip_verified": True,
                "rule_host_hits_by_snr": rule_hits_by_snr,
            },
            "layer3_frozen_host_free_run": {
                "t_oracle_hits_by_snr": hits_by_snr,
                "dual_t_oracle_gate": dual_gate,
                "a_exact": a_exact_val,
                "u_gt_v_n": u_gt_v_n_val,
                "u_gt_v_err_a": u_gt_v_err_a_val,
                "execution_mode_executed": q4_eval_mode,
                "used_cached_batched_path": (q4_eval_mode == "BATCHED_CACHED"),
                "used_serial_no_cache_path": (q4_eval_mode == "SERIAL_NO_CACHE"),
                "q1_execution_mode_honored": True,
            },
            "t_oracle_hits_by_snr": hits_by_snr,
            "rule_host_hits_by_snr": rule_hits_by_snr,
            "dual_t_oracle_gate": dual_gate,
            "a_exact": a_exact_val,
            "u_gt_v_n": u_gt_v_n_val,
            "u_gt_v_err_a": u_gt_v_err_a_val,
            "snr_ood_verdict": ood_verdict,
        }

    selection = select_q4_winning_codec(arm_metrics, require_matched_base352_parity=True)
    win_codec = selection["winner"]
    compact_qual_mode = str(selection.get("compact_qualification_mode", "UNKNOWN"))
    parity_guard_res = selection.get("compact_parity_guard", {})
    parity_guard_verified = bool(
        win_codec == "base352"
        or (
            isinstance(parity_guard_res, Mapping)
            and bool(parity_guard_res.get("evaluated"))
            and (bool(mock) or bool(parity_guard_res.get("matched_root_count_64")))
        )
    )
    winning_ckpt_relpath = arm_ckpts_rel.get(win_codec) if win_codec is not None else None
    win_ckpt_path = arm_ckpt_paths.get(win_codec) if win_codec is not None else None
    champion_lora_rel_path: str | None = winning_ckpt_relpath
    if win_ckpt_path is not None and win_ckpt_path.is_file():
        lora_only_dst = q4_dir / "champion" / "a_s2_lora_only.pt"
        if _export_champion_lora_only(win_ckpt_path, lora_only_dst):
            champion_lora_rel_path = lora_only_dst.resolve().relative_to(out_dir.resolve()).as_posix()
    win_lin = arm_lineage.get(win_codec, {}) if win_codec is not None else {}
    win_dual_passed = (
        bool(arm_metrics[win_codec]["dual_t_oracle_gate"]["passed"])
        if win_codec is not None and win_codec in arm_metrics
        else False
    )
    alpha63_tag = snr_audit_alpha63_negctrl["codecs"][S22V2_NEGCTRL_CODEC]["disqualification_verdict"]
    passed_ood = all(
        snr_audit_primary["codecs"][c]["disqualification_verdict"] == "PASS_ZERO_OOD_DRIFT"
        for c in validated_codecs
    )
    all_passed = bool(
        passed_ood
        and alpha63_tag == S22V2_DISQUALIFICATION_TAG_ALPHA63
        and win_codec is not None
        and win_codec not in Q4_BANNED_CODEC_ALIASES
        and win_dual_passed
    )

    win_tok_bind = (
        tok_bindings_by_codec[win_codec]
        if win_codec is not None and win_codec in tok_bindings_by_codec
        else first_tok_bind
    )
    win_suffix_spec_id = (
        arm_metrics[win_codec]["suffix_spec_id"]
        if win_codec is not None and win_codec in arm_metrics
        else None
    )
    champion_ticket = {
        "winning_codec": win_codec,
        "winning_ckpt_relpath": winning_ckpt_relpath,
        "champion_lora_rel_path": champion_lora_rel_path,
        "suffix_spec_id": win_suffix_spec_id,
        "a_s1_lora_sha256": win_lin.get("a_s1_lora_sha256"),
        "a_s2_lora_sha256": win_lin.get("a_s2_lora_sha256"),
        "tokenizer_json_sha256": win_tok_bind["tokenizer_json_sha256"],
        "tokenizer_vocab_size": win_tok_bind["tokenizer_vocab_size"],
        "tokenizer_eos_token_id": win_tok_bind["tokenizer_eos_token_id"],
        "codec_splice_sha256": win_tok_bind["codec_splice_sha256"],
        "q4_calibration_split": STAGE22_1B_V2_Q4_CALIB_SPLIT,
        "q4_calibration_n_roots": int(n_or),
        "q4_calibration_panels": list(q4_calib_panels),
        "q4_calibration_root_ids": q4_calib_root_ids,
        "backend_tuple_sha256": bt.digest_sha256(),
        "dual_t_oracle_passed": bool(win_dual_passed),
        "compact_qualification_mode": compact_qual_mode,
        "parity_guard_verified": bool(parity_guard_verified),
        "is_mock": bool(mock),
        "downstream_ticket_issued": bool(all_passed and parity_guard_verified and (not mock)),
    }

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q4",
        "is_mock": bool(mock),
        "is_real_qwen_tokenizer": is_real_tok,
        "tokenizer_meta": tok_meta,
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "backend_lock_check": lock_info,
        "execution_mode_locked": exec_mode,
        "micro_batch_size_used": micro_bs,
        "use_prefix_cache": use_prefix_cache,
        "q4_t_oracle_execution_mode_executed": q4_eval_mode,
        "q4_t_oracle_used_cached_batched_path": (q4_eval_mode == "BATCHED_CACHED"),
        "q4_t_oracle_used_serial_no_cache_path": (q4_eval_mode == "SERIAL_NO_CACHE"),
        "q1_execution_mode_honored": True,
        "validated_codecs": list(validated_codecs),
        "banned_alpha63_verified_disqualified": bool(alpha63_tag == S22V2_DISQUALIFICATION_TAG_ALPHA63),
        "canonical_table_sha256_invariant": canon_ref_sha,
        "hook_checks": hook_checks,
        "merge_audits": merge_audits,
        "snr_shift_audit_primary": snr_audit_primary,
        "snr_shift_audit_alpha63_negctrl": snr_audit_alpha63_negctrl,
        "alias_bpe_audit_v1": alias_v1_audit,
        "alias_bpe_audit_canon_v1": alias_canon_audit,
        "arm_metrics": arm_metrics,
        "arm_wall_seconds": {c: arm_metrics[c]["wall_seconds"] for c in validated_codecs},
        "suffix_spec_id_by_codec": {c: arm_metrics[c]["suffix_spec_id"] for c in validated_codecs},
        "arm_ckpts_relpath": arm_ckpts_rel,
        "winning_codec": win_codec,
        "winning_ckpt_relpath": winning_ckpt_relpath,
        "champion_lora_rel_path": champion_lora_rel_path,
        "champion_selection_ticket": champion_ticket,
        "selection_decision": selection,
        "downstream_ticket_issued": bool(champion_ticket["downstream_ticket_issued"]),
        "verdict": "PASS" if (all_passed and not mock) else ("PASS_MOCK_DIAGNOSTIC" if all_passed else "FAIL_Q4_GATE"),
        "passed": all_passed,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(q4_dir / "q4_receipt.json", receipt)
    if not all_passed:
        raise RuntimeError(f"Q4 failed closed: {receipt['verdict']}")
    return receipt


# ---------------------------------------------------------------------------
# Stage Q5: Strong-Host 1B-T pub128 + 1B-T-HOL A-D + Q12 +0.20/-0.05 + Row 0
# ---------------------------------------------------------------------------

def _build_row0_rulehost_table(eval_res: Mapping[str, Any]) -> list[dict[str, Any]]:
    """Build explicit Row-0-first results table placing `solve_sealed_table_rule_host` first."""
    rows: list[dict[str, Any]] = []
    for cond in ("clean", "degraded"):
        panels = eval_res.get(cond, {}).get("panels", {})
        for pname in sorted(panels.keys()):
            fe_map = panels[pname]["frontends"]
            # Row 0: RuleHost ceiling comparator
            rh_ref = fe_map.get("T_EM2") or next(iter(fe_map.values()))
            rows.append(
                {
                    "row_index": 0,
                    "condition": cond,
                    "panel": pname,
                    "arm": "solve_sealed_table_rule_host",
                    "role": "ROW0_CLOSED_DSL_CEILING_COMPARATOR",
                    "root_strict_acc": float(rh_ref["rule_host_row0_strict_acc"]),
                    "mean_ms": float(rh_ref["rule_host_row0_mean_ms"]),
                    "n_roots": int(rh_ref["n_roots"]),
                }
            )
            for idx, (fn, fm) in enumerate(fe_map.items(), start=1):
                rows.append(
                    {
                        "row_index": idx,
                        "condition": cond,
                        "panel": pname,
                        "arm": fn,
                        "role": "DEPLOYABLE" if fm.get("is_deployable") else "DIAGNOSTIC_OR_ORACLE",
                        "root_strict_acc": float(fm["root_strict_acc"]),
                        "coupling_loss_rule_minus_llm": float(fm["coupling_loss_rule_minus_llm"]),
                        "n_roots": int(fm["n_roots"]),
                    }
                )
    return rows


def _canonical_phys_root_key(root_id_core: str) -> str:
    s = str(root_id_core).strip()
    for suffix in ("|B2_JUMP", "|B2_COMP"):
        if s.endswith(suffix):
            return s[: -len(suffix)]
    return s


def _audit_q5_independent_controls(
    eval_res: Mapping[str, Any],
    *,
    expected_conditions: Sequence[str] = ("clean", "degraded"),
    expected_panels: Sequence[str] = (),
    expected_frontends: Sequence[str] = (),
    expected_control_modes: Sequence[str] = Q5_EXPECTED_CONTROL_MODES,
    expected_min_roots_per_cell: int = 1,
) -> dict[str, Any]:
    """Strictly audit raw physical-root negative-control ledger (Dot #60 Item #4a).

    ZERO placeholder root IDs (`indep_root_...`) are ever synthesized from aggregate counts.
    Requires genuine `root_events` covering every expected `(condition, panel, mode, arm)` cell
    with `>= expected_min_roots_per_cell` independent roots per cell.
    """
    indep_summary = eval_res.get("independent_control_event_summary")
    overall_u = (
        indep_summary.get("overall_unique_root_union", {})
        if isinstance(indep_summary, Mapping)
        else {}
    )
    sum_n = overall_u.get("n_independent_roots")
    sum_k = overall_u.get("k_any_false_admission_or_leak_events")
    sum_n_i = int(sum_n) if (not isinstance(sum_n, bool) and sum_n is not None) else 0
    sum_k_i = int(sum_k) if (not isinstance(sum_k, bool) and sum_k is not None) else -1

    exp_conds = tuple(str(c) for c in expected_conditions)
    exp_panels = tuple(str(p) for p in expected_panels)
    exp_modes = tuple(str(m) for m in expected_control_modes)
    exp_arms = tuple(str(fn) for fn in expected_frontends if str(fn) in DEPLOYABLE_FRONTENDS_V2)
    min_n = max(1, int(expected_min_roots_per_cell))

    raw_root_events: dict[str, bool] = {}
    missing_cells: list[str] = []
    shrunk_cells: list[dict[str, Any]] = []
    placeholder_ids_detected = False

    def _is_placeholder_id(rid: str) -> bool:
        s = rid.strip()
        return (not s) or s.startswith("indep_root_")

    # Check every pre-registered expected cell when panels & arms are supplied
    if exp_panels and exp_arms:
        for cond in exp_conds:
            ctrl_dict = eval_res.get(cond, {}).get("controls", {})
            if not isinstance(ctrl_dict, Mapping):
                missing_cells.append(f"{cond}|*|*|*")
                continue
            for panel in exp_panels:
                p_val = ctrl_dict.get(panel)
                controls_by_mode = p_val.get("controls", {}) if isinstance(p_val, Mapping) else None
                if not isinstance(controls_by_mode, Mapping):
                    missing_cells.append(f"{cond}|{panel}|*|*")
                    continue
                for cm in exp_modes:
                    cm_val = controls_by_mode.get(cm)
                    if not isinstance(cm_val, Mapping):
                        missing_cells.append(f"{cond}|{panel}|{cm}|*")
                        continue
                    for fn in exp_arms:
                        fn_val = cm_val.get(fn)
                        if not isinstance(fn_val, Mapping):
                            missing_cells.append(f"{cond}|{panel}|{cm}|{fn}")
                            continue
                        revs = fn_val.get("root_events")
                        if not isinstance(revs, Mapping) or len(revs) == 0:
                            missing_cells.append(f"{cond}|{panel}|{cm}|{fn}:empty_root_events")
                            continue
                        n_cell = len(revs)
                        n_chk = fn_val.get("n_roots_checked")
                        if n_cell < min_n or (
                            n_chk is not None
                            and (isinstance(n_chk, bool) or int(n_chk) < min_n or int(n_chk) != n_cell)
                        ):
                            shrunk_cells.append(
                                {
                                    "cell": f"{cond}|{panel}|{cm}|{fn}",
                                    "n_root_events": n_cell,
                                    "n_roots_checked": n_chk,
                                    "expected_min_roots": min_n,
                                }
                            )

    # Aggregate ALL genuine raw root_events across conditions/panels/modes/arms
    for cond in exp_conds:
        ctrl_dict = eval_res.get(cond, {}).get("controls", {})
        if not isinstance(ctrl_dict, Mapping):
            continue
        for _panel, p_val in ctrl_dict.items():
            if not isinstance(p_val, Mapping):
                continue
            controls_by_mode = p_val.get("controls", {})
            if not isinstance(controls_by_mode, Mapping):
                continue
            for _cm, cm_val in controls_by_mode.items():
                if not isinstance(cm_val, Mapping):
                    continue
                for _fn, fn_val in cm_val.items():
                    if not isinstance(fn_val, Mapping):
                        continue
                    revs = fn_val.get("root_events", {})
                    if not isinstance(revs, Mapping):
                        continue
                    for rid_core, ev in revs.items():
                        raw_rid = str(rid_core)
                        if _is_placeholder_id(raw_rid):
                            placeholder_ids_detected = True
                        phys_key = _canonical_phys_root_key(raw_rid)
                        if _is_placeholder_id(phys_key):
                            placeholder_ids_detected = True
                        ev_flag = bool(ev.get("any_event", False)) if isinstance(ev, Mapping) else bool(ev)
                        raw_root_events[phys_key] = raw_root_events.get(phys_key, False) or ev_flag

    if not raw_root_events:
        # Refuse to fabricate placeholder root IDs from aggregate summary counts!
        cp_diag = (
            clopper_pearson_bounds(sum_k_i, sum_n_i, alpha=0.05)
            if (sum_n_i > 0 and 0 <= sum_k_i <= sum_n_i)
            else None
        )
        return {
            "source": "missing_raw_root_events_rejected",
            "n_independent_roots": 0,
            "k_any_false_admission_or_leak_events": (sum_k_i if sum_k_i >= 0 else None),
            "clopper_pearson_1s95": cp_diag,
            "evaluate_independent_control_events": None,
            "summary_vs_raw_mismatch": bool(sum_n_i > 0),
            "placeholder_ids_detected": False,
            "missing_cells": missing_cells or ["raw_root_events_absent"],
            "shrunk_cells": shrunk_cells,
            "expected_min_roots_per_cell": min_n,
            "expected_control_modes": list(exp_modes),
            "expected_control_arms": list(exp_arms),
            "formal_control_gate_eligible": False,
            "control_audit_verdict": "DIAGNOSTIC_ONLY_INCOMPLETE_CONTROLS",
            "controls_ok": False,
        }

    indep_audit = evaluate_independent_control_events(raw_root_events, alpha=0.05)
    raw_n = int(indep_audit["n_independent_roots"])
    raw_k = int(indep_audit["k_events"])
    n_eff = max(raw_n, sum_n_i) if sum_n_i > 0 else raw_n
    k_eff = max(raw_k, sum_k_i if sum_k_i >= 0 else 0)
    summary_mismatch = bool(
        (sum_k_i >= 0 and sum_k_i != raw_k)
        or (sum_n_i > 0 and sum_n_i != raw_n)
    )
    coverage_ok = bool(
        len(missing_cells) == 0
        and len(shrunk_cells) == 0
        and raw_n >= min_n
        and (not placeholder_ids_detected)
        and (not summary_mismatch)
    )
    cp_eff = clopper_pearson_bounds(k_eff, n_eff, alpha=0.05)
    controls_ok = bool(
        coverage_ok
        and (k_eff == 0)
        and bool(indep_audit["controls_passed"])
        and bool(eval_res.get("controls_passed", False))
    )
    if not coverage_ok:
        audit_verdict = "DIAGNOSTIC_ONLY_INCOMPLETE_CONTROLS"
    elif k_eff > 0 or not bool(eval_res.get("controls_passed", False)):
        audit_verdict = "FAIL_OBSERVED_CONTROL_EVENTS"
    else:
        audit_verdict = "PASS_COMPLETE_RAW_LEDGER"
    return {
        "source": "raw_root_events_and_summary",
        "n_independent_roots": int(n_eff),
        "k_any_false_admission_or_leak_events": int(k_eff),
        "clopper_pearson_1s95": cp_eff,
        "evaluate_independent_control_events": indep_audit,
        "summary_vs_raw_mismatch": summary_mismatch,
        "placeholder_ids_detected": placeholder_ids_detected,
        "missing_cells": missing_cells,
        "shrunk_cells": shrunk_cells,
        "expected_min_roots_per_cell": min_n,
        "expected_control_modes": list(exp_modes),
        "expected_control_arms": list(exp_arms),
        "formal_control_gate_eligible": bool(coverage_ok),
        "control_audit_verdict": audit_verdict,
        "controls_ok": controls_ok,
    }


def _collect_ticket_root_overlap(
    q4_ticket_root_ids: Sequence[str],
    q5_split: str,
    *,
    n_roots: int,
    eval_panels: Sequence[str],
) -> tuple[int, list[str]]:
    """Intersect ticket-recorded Q4 physical root IDs against materialized Q5 confirm root IDs."""
    t_set = {str(r).strip().lower() for r in q4_ticket_root_ids if str(r).strip()}
    if not t_set:
        return 0, []
    q5_built = build_shared_panels_for_cell_v2(
        0.0,
        10.0,
        base_split=q5_split,
        n_roots=n_roots,
        panels=tuple(eval_panels),  # type: ignore[arg-type]
        verify_oracle=False,
    )
    q5_ids: set[str] = set()
    for pname in eval_panels:
        for root in q5_built[pname]:  # type: ignore[index]
            q5_ids.add(str(root.root_id_core).strip().lower())
            q5_ids.add(_canonical_phys_root_key(root.root_id_core).strip().lower())
            q5_ids.add(str(root.root_id).strip().lower())
    overlap = sorted(t_set & q5_ids)
    return len(overlap), overlap[:10]


def run_stage_q5(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
    n_roots: int | None = None,
    ctrl_n: int | None = None,
    winning_codec: str | None = None,
    a_s2_ckpt: Path | None = None,
    base_split: str | None = None,
    allow_exploratory_root_overlap: bool = False,
    runtime_tokenizer: Any | None = None,
    runtime_tokenizer_meta: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Execute Q5: frozen strong-host 1B-T pub128 + real 1B-T-HOL A-D + Q12 +0.20/-0.05 + Row 0."""
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q5_dir = out_dir / "q5"
    q5_dir.mkdir(parents=True, exist_ok=True)

    # Consume verified Q1 AND Q4 champion tickets (incl. codec + runtime tokenizer binding) BEFORE paid calls!
    bt = lock_backend_tuple(device)
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q5", mock=mock)
    exec_mode = str(lock_info["execution_mode_locked"])
    use_prefix_cache = bool(lock_info["execution_mode_params"]["use_prefix_cache"])
    hol_exec_mode = _map_q1_mode_to_hol_mode(exec_mode)
    use_batched = bool(
        exec_mode == "BATCHED_CACHED"
        and lock_info["execution_mode_params"]["use_batched_decode"]
    )
    codec_use, ckpt_use, ckpt_meta, q4_ticket, rt_tok_binding = _verify_q4_champion_for_q5(
        out_dir,
        bt_sha=bt.digest_sha256(),
        winning_codec=winning_codec,
        a_s2_ckpt=a_s2_ckpt,
        mock=mock,
        load_checkpoint=True,
        verify_runtime_tokenizer=True,
        runtime_tokenizer=runtime_tokenizer,
        runtime_tokenizer_meta=runtime_tokenizer_meta,
    )
    ckpt_sha = str(ckpt_meta["lora_sha256"]) if ckpt_meta is not None else None
    ckpt_name = ckpt_use.name if ckpt_use is not None else None
    champion_lora_rel_path: str | None = None
    raw_q4_lora_rel = q4_ticket.get("champion_lora_rel_path") or q4_ticket.get("winning_ckpt_relpath")
    if isinstance(raw_q4_lora_rel, str) and raw_q4_lora_rel.strip():
        champion_lora_rel_path = raw_q4_lora_rel.strip()
    elif ckpt_use is not None:
        try:
            champion_lora_rel_path = ckpt_use.resolve().relative_to(out_dir.resolve()).as_posix()
        except ValueError:
            champion_lora_rel_path = ckpt_use.name
    hook = PromptBlindCodecRenderHook(codec_use, target="1B-T", allow_disqualified_negctrl=False)

    eff_n = int(n_roots) if n_roots is not None else (4 if mock else Q5_PREREGISTERED_LIVE_N_ROOTS)
    eff_ctrl_n = int(ctrl_n) if ctrl_n is not None else (4 if mock else Q5_PREREGISTERED_LIVE_CTRL_N)
    eval_panels: tuple[Any, ...] = ("B2_NONDEG64", "B2_COMP") if mock else Q5_PREREGISTERED_LIVE_PANELS
    eval_frontends: tuple[Any, ...] = Q5_PREREGISTERED_LIVE_FRONTENDS

    # Dot #60 Item #2b: Strict Q4-calibration vs Q5-public-confirm disjoint physical-root audit BEFORE paid calls!
    q5_split = STAGE22_1B_V2_Q5_CONFIRM_SPLIT if base_split is None else str(base_split).strip()
    q4_calib_split = str(q4_ticket.get("q4_calibration_split") or "").strip()
    if not q4_calib_split:
        raise RuntimeError("Q5 blocked: champion_selection_ticket missing q4_calibration_split")
    q4_n_or = int(q4_ticket.get("q4_calibration_n_roots") or (4 if mock else 64))
    q4_panels = tuple(str(p) for p in (q4_ticket.get("q4_calibration_panels") or ("B2_NONDEG64",)))
    disjoint_audit = verify_disjoint_physical_root_splits(
        q4_calib_split,
        q5_split,
        n_roots_a=q4_n_or,
        n_roots_b=eff_n,
        panels_a=q4_panels,
        panels_b=eval_panels,
    )
    if disjoint_audit.get("blind_split_violation") is True:
        raise RuntimeError(
            f"Q5 hard-blocked: reserved blind split violation detected in split audit "
            f"(q4={q4_calib_split!r}, q5={q5_split!r})"
        )
    q4_ticket_rids = q4_ticket.get("q4_calibration_root_ids") or []
    t_ov_cnt, t_ov_examples = _collect_ticket_root_overlap(
        q4_ticket_rids,
        q5_split,
        n_roots=eff_n,
        eval_panels=eval_panels,
    )
    disjoint_audit["ticket_root_id_overlap_count"] = int(t_ov_cnt)
    disjoint_audit["ticket_root_id_overlap_examples"] = t_ov_examples
    disjoint_audit["q4_calibration_panels"] = list(q4_panels)
    disjoint_audit["q5_confirm_panels"] = list(eval_panels)
    disjoint_audit["disjoint_verified"] = bool(
        disjoint_audit.get("disjoint_verified") is True and t_ov_cnt == 0
    )
    roots_disjoint_ok = bool(disjoint_audit["disjoint_verified"])
    if not roots_disjoint_ok:
        if not allow_exploratory_root_overlap:
            raise RuntimeError(
                f"Q5 blocked before paid eval: Q4 calibration split ({q4_calib_split!r}) and "
                f"Q5 confirm split ({q5_split!r}) overlap "
                f"(disjoint_audit={disjoint_audit})"
            )
        q5_scientific_scope = "EXPLORATORY_ONLY_ROOT_OVERLAP"
    else:
        q5_scientific_scope = "PUBLIC_CONFIRM_DISJOINT_ROOTS"

    # Record Q0 provenance honestly from q0_receipt.json (or propagated q1_receipt.json fallback)
    q0_scientific_ticket_issued: bool | None = None
    q0_advancement_mode: str | None = None
    q0_opt_in_diagnostic_only: bool | None = None
    q0_path = out_dir / "q0" / "q0_receipt.json"
    q1_path = out_dir / "q1" / "q1_receipt.json"
    if q0_path.is_file():
        q0_pers = read_json(q0_path)
        q0_sci = bool(
            q0_pers.get("full_q0_qualification_proven") is True
            and q0_pers.get("downstream_ticket_issued") is True
            and q0_pers.get("is_diagnostic_only") is False
            and q0_pers.get("authorized_to_advance") is True
            and q0_pers.get("is_mock") is False
        )
        q0_scientific_ticket_issued = q0_sci
        if q0_sci:
            q0_advancement_mode = "FULL_Q0_ARCHIVED_CKPT_QUALIFIED"
        elif mock:
            q0_advancement_mode = "MOCK_MODE"
        else:
            q0_advancement_mode = Q0_DIAGNOSTIC_OPT_IN_MODE
        q0_opt_in_diagnostic_only = bool(q0_advancement_mode == Q0_DIAGNOSTIC_OPT_IN_MODE)
    elif q1_path.is_file():
        q1_pers = read_json(q1_path)
        if isinstance(q1_pers.get("q0_scientific_ticket_issued"), bool):
            q0_scientific_ticket_issued = q1_pers["q0_scientific_ticket_issued"]
        if isinstance(q1_pers.get("q0_advancement_mode"), str) and q1_pers["q0_advancement_mode"]:
            q0_advancement_mode = q1_pers["q0_advancement_mode"]
        if isinstance(q1_pers.get("q0_opt_in_diagnostic_only"), bool):
            q0_opt_in_diagnostic_only = q1_pers["q0_opt_in_diagnostic_only"]

    # Dot #61 Item #3: bind actual runtime loaded bundle.tokenizer in BOTH primary AND HOL!
    if not mock:
        expected_tok_binding: dict[str, Any] = {
            "tokenizer_json_sha256": q4_ticket.get("tokenizer_json_sha256"),
            "tokenizer_vocab_size": q4_ticket.get("tokenizer_vocab_size"),
            "tokenizer_eos_token_id": q4_ticket.get("tokenizer_eos_token_id"),
            "codec_splice_sha256": q4_ticket.get("codec_splice_sha256"),
            "require_runtime_tokenizer_file_sha256": True,
        }
    else:
        # Mock CPU host bundles always construct S20MockTokenizer (vocab=256, eos=6).
        mock_tok_meta = _extract_tokenizer_binding_metadata(S20MockTokenizer(), {}, codec_use)
        expected_tok_binding = {
            "tokenizer_json_sha256": None,
            "tokenizer_vocab_size": mock_tok_meta["tokenizer_vocab_size"],
            "tokenizer_eos_token_id": mock_tok_meta["tokenizer_eos_token_id"],
            "codec_splice_sha256": mock_tok_meta["codec_splice_sha256"],
            "require_runtime_tokenizer_file_sha256": False,
        }

    # 1. Run hardened W03 eval_1bt_frozen_host_v2 (monkeypatch-free via hook.spec.encode_state!)
    eval_res = _call_with_supported_kwargs(
        run_frozen_host_paired_eval_v2,
        lora_ckpt=(None if mock else ckpt_use),
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        n_roots=eff_n,
        ctrl_n=eff_ctrl_n,
        panels=eval_panels,
        frontends=eval_frontends,
        base_split=q5_split,
        clean_g=Q5_CLEAN_G_RAD,
        clean_snr=Q5_CLEAN_SNR_DB,
        degraded_g=Q5_DEGRADED_G_RAD,
        degraded_snr=Q5_DEGRADED_SNR_DB,
        split_tier="pub128",
        include_controls=True,
        verify_parent_immutable=True,
        use_batched_decode=use_batched,
        use_prefix_cache=use_prefix_cache,
        execution_mode_locked=hol_exec_mode,
        codec_name=codec_use,
        codec_renderer=hook.spec.encode_state,
        expected_tokenizer_binding=expected_tok_binding,
        jsonl_stream=q5_dir / "per_root_predictions.jsonl",
        resume=False,
    )

    # Dot #61 Item #2: assert primary + controls honored Q1's locked execution mode!
    primary_exec_actual = eval_res.get("execution_mode_executed")
    primary_mode_ok = bool(
        eval_res.get("q1_execution_mode_honored") is True
        and (primary_exec_actual is None or str(primary_exec_actual) == hol_exec_mode)
        and (
            hol_exec_mode != "SERIAL_NO_CACHE"
            or (
                eval_res.get("used_cached_batched_path") is False
                and eval_res.get("used_serial_no_cache_path") is True
            )
        )
    )
    if not primary_mode_ok:
        raise RuntimeError(
            f"Q5 blocked: primary evaluator failed to honor Q1 execution_mode_locked={hol_exec_mode!r} "
            f"(executed={primary_exec_actual!r}, honored={eval_res.get('q1_execution_mode_honored')!r}, "
            f"used_cached_batched={eval_res.get('used_cached_batched_path')!r}, "
            f"used_serial_no_cache={eval_res.get('used_serial_no_cache_path')!r})"
        )

    # 2. Row 0 RuleHost ceiling table
    row0_table = _build_row0_rulehost_table(eval_res)

    # 3. 1B-T-HOL double-dissociation suite (frontend fixtures + REAL frozen-host eval honoring Q1 mode!)
    hol_suite_raw = build_1bt_hol_suite(
        n_roots_abc=(8 if mock else 64),
        n_roots_d=(4 if mock else 32),
    )
    hol_frontend_fixtures = {
        **hol_suite_raw,
        "is_host_evidence": False,
        "evidence_scope": "FRONTEND_SYNTHETIC_FIXTURE_ONLY",
        "subpanel_c_is_host_evidence": False,
        "subpanel_d_witness_hc_is_host_evidence": False,
    }
    hol_bundle = _load_frozen_host_for_eval(
        ckpt_path=(None if mock else ckpt_use),
        device=device,
        dtype_str=dtype_str,
        mock=mock,
    )[0]
    try:
        # Dot #61 Item #3: verify HOL loaded bundle.tokenizer immediately BEFORE calling HOL evaluator!
        verify_runtime_bundle_tokenizer_binding(
            hol_bundle.tokenizer,
            expected_binding=expected_tok_binding,
            codec_name=codec_use,
            codec_renderer=hook.spec.encode_state,
            require_file_sha256=(not mock),
        )
        hol_frozen_host_eval = _call_with_supported_kwargs(
            evaluate_1bt_hol_on_frozen_host_v2,
            hol_bundle,
            hol_suite_raw,
            codec_name=codec_use,
            codec_renderer=hook.spec.encode_state,
            gate_mode="prefix_latched",
            max_roots_per_subpanel=(2 if mock else None),
            verify_parent_immutable=True,
            execution_mode_locked=hol_exec_mode,
            expected_tokenizer_binding=expected_tok_binding,
        )
    finally:
        del hol_bundle
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

    hol_host_evaluated = (
        isinstance(hol_frozen_host_eval, Mapping)
        and (hol_frozen_host_eval.get("host_evaluated") is True)
    )
    hol_vectors_present = False
    q12_hol_adj: dict[str, Any] | None = None
    hol_host_integrity_ok = False
    hol_q1_mode_honored = False
    hol_full_suite_ok = False
    hol_full_coverage_ok = False
    holm_all_rejected = False
    hol_a_rids: list[str] = []
    hol_b_rids: list[str] = []
    if hol_host_evaluated:
        assert isinstance(hol_frozen_host_eval, Mapping)
        hol_exec_actual = hol_frozen_host_eval.get("execution_mode_executed")
        hol_q1_mode_honored = bool(
            hol_frozen_host_eval.get("q1_execution_mode_honored") is True
            and (hol_exec_actual is None or str(hol_exec_actual) == hol_exec_mode)
            and (
                hol_exec_mode != "SERIAL_NO_CACHE"
                or hol_frozen_host_eval.get("used_cached_batched_path") is False
            )
        )
        hol_full_suite_ok = bool(hol_frozen_host_eval.get("full_suite_passed") is True)
        hol_full_coverage_ok = bool(hol_frozen_host_eval.get("full_coverage_verified") is True)
        c_rids_map = hol_frozen_host_eval.get("common_physical_root_ids")
        if isinstance(c_rids_map, Mapping):
            hol_a_rids = [str(x) for x in (c_rids_map.get("subpanel_a") or ())]
            hol_b_rids = [str(x) for x in (c_rids_map.get("subpanel_b") or ())]

        rbv = hol_frozen_host_eval.get("root_binary_vectors", {})
        sub_a_v = rbv.get("subpanel_a", {}) if isinstance(rbv, Mapping) else {}
        sub_b_v = rbv.get("subpanel_b", {}) if isinstance(rbv, Mapping) else {}
        has_vecs = all(
            isinstance(sub_a_v.get(k), (list, tuple)) and len(sub_a_v[k]) > 0
            for k in ("em2_host_ok", "b0_host_ok", "edge_host_ok")
        ) and all(
            isinstance(sub_b_v.get(k), (list, tuple)) and len(sub_b_v[k]) > 0
            for k in ("em2_host_ok", "b0_host_ok")
        )
        hol_vectors_present = has_vecs
        hol_host_integrity_ok = bool(
            hol_frozen_host_eval.get("integrity_passed", False)
            and hol_frozen_host_eval.get("all_seals_verified", False)
            and hol_frozen_host_eval.get("all_parent_caches_intact", False)
            and hol_frozen_host_eval.get("nyquist_rejection_passed", False)
        )
        if has_vecs:
            spec_a_b0: Any = (
                {
                    "arm_a_ok": sub_a_v["em2_host_ok"],
                    "arm_b_ok": sub_a_v["b0_host_ok"],
                    "root_ids_a": hol_a_rids,
                    "root_ids_b": hol_a_rids,
                }
                if len(hol_a_rids) == len(sub_a_v["em2_host_ok"])
                else (sub_a_v["em2_host_ok"], sub_a_v["b0_host_ok"])
            )
            spec_a_edge: Any = (
                {
                    "arm_a_ok": sub_a_v["em2_host_ok"],
                    "arm_b_ok": sub_a_v["edge_host_ok"],
                    "root_ids_a": hol_a_rids,
                    "root_ids_b": hol_a_rids,
                }
                if len(hol_a_rids) == len(sub_a_v["em2_host_ok"])
                else (sub_a_v["em2_host_ok"], sub_a_v["edge_host_ok"])
            )
            spec_b_b0: Any = (
                {
                    "arm_a_ok": sub_b_v["em2_host_ok"],
                    "arm_b_ok": sub_b_v["b0_host_ok"],
                    "root_ids_a": hol_b_rids,
                    "root_ids_b": hol_b_rids,
                }
                if len(hol_b_rids) == len(sub_b_v["em2_host_ok"])
                else (sub_b_v["em2_host_ok"], sub_b_v["b0_host_ok"])
            )
            q12_hol_adj = evaluate_hol_paired_root_family(
                {
                    "hol_subpanel_a_em2_vs_b0": spec_a_b0,
                    "hol_subpanel_a_em2_vs_edge": spec_a_edge,
                    "hol_subpanel_b_em2_vs_b0": spec_b_b0,
                },
                method="holm",
                alpha_fwer=0.05,
                paired_test="exact_mcnemar_zero_diff",
                margin=0.0,
                alternative="greater",
            )
            adj_blk = q12_hol_adj.get("adjustment") if isinstance(q12_hol_adj, Mapping) else None
            holm_all_rejected = bool(
                (q12_hol_adj.get("all_rejected") is True)
                if (isinstance(q12_hol_adj, Mapping) and "all_rejected" in q12_hol_adj)
                else (isinstance(adj_blk, Mapping) and adj_blk.get("all_rejected") is True)
            )

    e1_hol_mechanism_passed = bool(
        hol_full_suite_ok and hol_full_coverage_ok and holm_all_rejected and hol_q1_mode_honored
    )
    hol_preregistered_ticket = {
        "contrasts": {
            "hol_subpanel_a_em2_vs_b0": {
                "subpanel": "subpanel_a",
                "arm_a": "T_EM2",
                "arm_b": "T_B0_PHYS",
                "direction": "greater",
                "common_physical_root_ids": hol_a_rids,
            },
            "hol_subpanel_a_em2_vs_edge": {
                "subpanel": "subpanel_a",
                "arm_a": "T_EM2",
                "arm_b": "T_EDGE",
                "direction": "greater",
                "common_physical_root_ids": hol_a_rids,
            },
            "hol_subpanel_b_em2_vs_b0": {
                "subpanel": "subpanel_b",
                "arm_a": "T_EM2",
                "arm_b": "T_B0_PHYS",
                "direction": "greater",
                "common_physical_root_ids": hol_b_rids,
            },
        },
        "direction": "greater",
        "alpha_fwer": 0.05,
        "method": "holm",
        "execution_mode_locked": hol_exec_mode,
        "q1_execution_mode_honored": hol_q1_mode_honored,
        "common_physical_root_ids": {
            "subpanel_a": hol_a_rids,
            "subpanel_b": hol_b_rids,
        },
        "full_coverage_verified": hol_full_coverage_ok,
        "full_suite_passed": hol_full_suite_ok,
        "holm_all_rejected": holm_all_rejected,
        "e1_hol_mechanism_passed": e1_hol_mechanism_passed,
        "frontend_fixture_subpanels_excluded_as_host_evidence": ["subpanel_c", "subpanel_d_witness_hc"],
    }

    # 4. Q12 certified BnB exact unconditional non-zero margin inference (+0.20 / -0.05)
    deg_vec_em2 = eval_res["degraded"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_EM2"]
    deg_vec_b0 = eval_res["degraded"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_B0_PHYS"]
    cln_vec_em2 = eval_res["clean"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_EM2"]
    cln_vec_b0 = eval_res["clean"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_B0_PHYS"]

    bt_tuple = tuple(sorted((k, str(v)) for k, v in bt.to_dict().items()))
    non_primary_arms = [
        {"name": fn, "role": "mechanism" if fn in ("T_EDGE", "T_SINGER", "T_RAW_F") else "diagnostic", "co_primary": False}
        for fn in eval_frontends
        if fn not in ("T_EM2", "T_B0_PHYS")
    ]
    q12_k2 = evaluate_primary_k2_family(
        degraded_em2_ok=deg_vec_em2,
        degraded_b0_ok=deg_vec_b0,
        clean_em2_ok=cln_vec_em2,
        clean_b0_ok=cln_vec_b0,
        degraded_label="B2_NONDEG64_g4_5dB_EM2_minus_B0",
        clean_label="B2_NONDEG64_g0_10dB_NI_EM2_minus_B0",
        delta_min_degraded=Q5_DELTA_MIN_DEGRADED,
        delta_ni_clean=Q5_DELTA_NI_PUB128,
        split_role="public_confirm",
        alpha_fwer=0.05,
        backend_tuple_em2=bt_tuple,
        backend_tuple_b0=bt_tuple,
        non_primary_arms=non_primary_arms,
        primary_test_method="exact_unconditional",
        n_boot=(500 if mock else 10_000),
        n_perm=(500 if mock else 10_000),
    )
    bnb_cert_ok, bnb_cert_audit = _verify_q5_directed_rounding_cert(q12_k2)

    # Dot #61 Item #4: freeze pre-registered live Choice A pub128 support!
    formal_pub128_support_verified = bool(
        eff_n == Q5_PREREGISTERED_LIVE_N_ROOTS
        and eff_ctrl_n == Q5_PREREGISTERED_LIVE_CTRL_N
        and tuple(eval_panels) == tuple(Q5_PREREGISTERED_LIVE_PANELS)
        and tuple(eval_frontends) == tuple(Q5_PREREGISTERED_LIVE_FRONTENDS)
        and eval_res.get("n_roots_per_panel") == Q5_PREREGISTERED_LIVE_N_ROOTS
        and eval_res.get("ctrl_n_requested") == Q5_PREREGISTERED_LIVE_CTRL_N
        and (
            eval_res.get("panels") is None
            or tuple(eval_res.get("panels", ())) == tuple(Q5_PREREGISTERED_LIVE_PANELS)
        )
        and (
            eval_res.get("frontends") is None
            or tuple(eval_res.get("frontends", ())) == tuple(Q5_PREREGISTERED_LIVE_FRONTENDS)
        )
    )

    # 5. Complete raw physical-root independent negative-control ledger (NO placeholder IDs!)
    # In live mode, ALWAYS validate against frozen pre-registered pub128 support (NEVER caller-reduced args!).
    ctrl_audit = _audit_q5_independent_controls(
        eval_res,
        expected_conditions=("clean", "degraded"),
        expected_panels=(eval_panels if mock else Q5_PREREGISTERED_LIVE_PANELS),
        expected_frontends=(eval_frontends if mock else Q5_PREREGISTERED_LIVE_FRONTENDS),
        expected_control_modes=Q5_EXPECTED_CONTROL_MODES,
        expected_min_roots_per_cell=(eff_ctrl_n if mock else Q5_PREREGISTERED_LIVE_CTRL_N),
    )
    ctrl_cp = ctrl_audit["clopper_pearson_1s95"]
    controls_real_ok = bool(ctrl_audit["controls_ok"] and ctrl_audit["formal_control_gate_eligible"])
    hol_ok_all = bool(
        hol_host_evaluated
        and hol_vectors_present
        and hol_suite_raw["passed"]
        and hol_host_integrity_ok
        and hol_q1_mode_honored
        and (mock or (hol_full_suite_ok and hol_full_coverage_ok and e1_hol_mechanism_passed))
    )
    iut_obj = q12_k2["decision_frameworks"]["iut_simultaneous"]
    iut_all_components_pass = bool(
        iut_obj.get("all_components_pass") is True
        and iut_obj.get("composite_all_components_pass") is True
        and iut_obj.get("composite_exclusion_verified") is True
    )

    # Confirm blind64 remains untouched & sealed; reduced support or exploratory overlap NEVER qualifies E1!
    e1_ready = bool(
        eval_res["passed"]
        and primary_mode_ok
        and hol_ok_all
        and controls_real_ok
        and bnb_cert_ok
        and roots_disjoint_ok
        and formal_pub128_support_verified
        and iut_all_components_pass
        and not mock
    )
    is_diagnostic_only = bool(mock or (not formal_pub128_support_verified))
    if not (hol_host_evaluated and hol_vectors_present):
        verdict = "FAIL_MISSING_HOL_HOST_EVAL"
    elif not (primary_mode_ok and hol_q1_mode_honored):
        verdict = "FAIL_HOL_EXEC_MODE_MISMATCH"
    elif not eval_res["integrity_passed"] or not hol_suite_raw["passed"] or not hol_host_integrity_ok:
        verdict = "FAIL_INTEGRITY_OR_HOL"
    elif not controls_real_ok:
        verdict = "FAIL_CONTROLS"
    elif not bnb_cert_ok:
        verdict = "FAIL_Q5_UNCONDITIONAL_CERT"
    elif (not mock) and (not (hol_full_suite_ok and hol_full_coverage_ok and e1_hol_mechanism_passed)):
        verdict = "FAIL_HOL_MECHANISM_GATE"
    elif mock:
        verdict = "PASS_MOCK_DIAGNOSTIC" if roots_disjoint_ok else "EXPLORATORY_ONLY_ROOT_OVERLAP"
    elif not roots_disjoint_ok:
        verdict = "EXPLORATORY_ONLY_ROOT_OVERLAP"
    elif not formal_pub128_support_verified:
        verdict = "DIAGNOSTIC_ONLY_REDUCED_SUPPORT"
    elif e1_ready:
        verdict = "PASS"
    else:
        verdict = "FAIL_Q5_GATE"

    downstream_ticket_issued = bool(e1_ready and roots_disjoint_ok and formal_pub128_support_verified and not mock)
    authorized_to_advance = bool(downstream_ticket_issued)
    k_obs = ctrl_audit["k_any_false_admission_or_leak_events"]
    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q5",
        "is_mock": bool(mock),
        "is_diagnostic_only": is_diagnostic_only,
        "authorized_to_advance": authorized_to_advance,
        "formal_pub128_support_verified": formal_pub128_support_verified,
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "backend_lock_check": lock_info,
        "execution_mode_locked": exec_mode,
        "use_prefix_cache": use_prefix_cache,
        "q1_execution_mode_honored_all_branches": bool(primary_mode_ok and hol_q1_mode_honored),
        "primary_execution_mode_executed": eval_res.get("execution_mode_executed"),
        "primary_runtime_tokenizer_binding_audit": eval_res.get("runtime_tokenizer_binding_audit"),
        "primary_tokenizer_sha256_binding_source": (
            eval_res.get("runtime_tokenizer_binding_audit", {}).get("tokenizer_json_sha256_source")
            if isinstance(eval_res.get("runtime_tokenizer_binding_audit"), Mapping)
            else None
        ),
        "hol_tokenizer_sha256_binding_source": (
            hol_frozen_host_eval.get("runtime_tokenizer_binding_audit", {}).get("tokenizer_json_sha256_source")
            if isinstance(hol_frozen_host_eval, Mapping)
            and isinstance(hol_frozen_host_eval.get("runtime_tokenizer_binding_audit"), Mapping)
            else None
        ),
        "hol_runtime_tokenizer_binding_audit": (
            hol_frozen_host_eval.get("runtime_tokenizer_binding_audit")
            if isinstance(hol_frozen_host_eval, Mapping)
            else None
        ),
        "q0_scientific_ticket_issued": q0_scientific_ticket_issued,
        "q0_advancement_mode": q0_advancement_mode,
        "q0_opt_in_diagnostic_only": q0_opt_in_diagnostic_only,
        "q4_champion_selection_ticket": q4_ticket,
        "runtime_tokenizer_binding": rt_tok_binding,
        "q4_q5_root_disjoint_audit": disjoint_audit,
        "q5_scientific_scope": q5_scientific_scope,
        "codec_name": codec_use,
        "strong_host_ckpt_name": ckpt_name,
        "strong_host_lora_sha256": ckpt_sha,
        "champion_lora_rel_path": champion_lora_rel_path,
        "blind64_status": Q5_BLIND64_STATUS,
        "blind64_auto_unseal_allowed": False,
        "q12_nonzero_margin_iut_verdict": {
            "method": "exact_unconditional_directed_rounding_iut",
            "margins_tested": {
                "degraded_superiority": Q5_DELTA_MIN_DEGRADED,
                "clean_non_inferiority": Q5_DELTA_NI_PUB128,
            },
            "iut_all_components_pass": iut_all_components_pass,
            "directed_rounding_cert_ok": bool(bnb_cert_ok),
            "certificate_scope_note": (
                "Directed-rounding Decimal certificate attests the numerical outer bound for the "
                "specified rejection region and nuisance interval only; it does not alone establish "
                "rejection-region construction, one-sided validity, independent physical roots, or "
                "production Python correctness via Lean."
            ),
        },
        "public_evaluator_gate_verdict": {
            "evaluator": "eval_1bt_frozen_host_v2",
            "verdict": eval_res["verdict"],
            "passed": bool(eval_res["passed"]),
            "formal_pub128_support_verified": formal_pub128_support_verified,
            "preregistered_support": {
                "n_roots": int(Q5_PREREGISTERED_LIVE_N_ROOTS),
                "ctrl_n": int(Q5_PREREGISTERED_LIVE_CTRL_N),
                "panels": list(Q5_PREREGISTERED_LIVE_PANELS),
                "frontends": list(Q5_PREREGISTERED_LIVE_FRONTENDS),
            },
            "actual_support": {
                "n_roots": int(eff_n),
                "ctrl_n": int(eff_ctrl_n),
                "panels": list(eval_panels),
                "frontends": list(eval_frontends),
            },
        },
        "hol_zero_margin_mechanism_verdict": {
            "test_family": "exact_mcnemar_zero_diff_holm",
            "margin": 0.0,
            "separate_from_q12_nonzero_iut": True,
            "full_suite_passed": bool(hol_full_suite_ok),
            "full_coverage_verified": bool(hol_full_coverage_ok),
            "holm_all_rejected": bool(holm_all_rejected),
            "e1_hol_mechanism_passed": bool(e1_hol_mechanism_passed),
            "frontend_fixtures_quarantined_non_host": True,
        },
        "eval_1bt_pub128_summary": {
            "base_split": eval_res["base_split"],
            "n_roots_per_panel": eval_res["n_roots_per_panel"],
            "ctrl_n_requested": eval_res["ctrl_n_requested"],
            "formal_pub128_support_verified": formal_pub128_support_verified,
            "controls_passed": controls_real_ok,
            "eval_res_controls_passed_raw": bool(eval_res.get("controls_passed", False)),
            "integrity_passed": eval_res["integrity_passed"],
            "c3_triangle_cut_audit": eval_res["c3_triangle_cut_audit"],
            "holm_k2_summary": eval_res["holm_k2_summary"],
            "verdict": eval_res["verdict"],
            "passed": eval_res["passed"],
        },
        "eval_1bt_pub128_full": eval_res,
        "results_table_with_row0_rulehost": row0_table,
        "hol_frontend_synthetic_fixtures": hol_frontend_fixtures,
        "hol_frozen_host_eval": hol_frozen_host_eval,
        "hol_preregistered_ticket": hol_preregistered_ticket,
        "q12_nonzero_margin_k2_inference": q12_k2,
        "q12_bnb_global_supremum_certified": bnb_cert_ok,
        "q12_outward_rounding_cert_audit": bnb_cert_audit,
        "q12_hol_mechanism_family": q12_hol_adj,
        "independent_control_event_audit": ctrl_audit,
        "control_event_clopper_pearson_1s95": ctrl_cp,
        "control_zero_event_clopper_pearson_1s95": (
            ctrl_cp if (k_obs == 0 and ctrl_audit["formal_control_gate_eligible"]) else None
        ),
        "e1_signoff_ready": e1_ready,
        "downstream_ticket_issued": downstream_ticket_issued,
        "verdict": verdict,
        "passed": bool(verdict in ("PASS", "PASS_MOCK_DIAGNOSTIC")),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(q5_dir / "q5_receipt.json", receipt)
    if not receipt["passed"]:
        raise RuntimeError(f"Q5 failed closed with verdict={verdict}")
    return receipt


# ---------------------------------------------------------------------------
# Unified Q0-Q5 Orchestrator & CLI
# ---------------------------------------------------------------------------

def run_waveb_pipeline(
    *,
    stage: str = "all",
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    q0_ckpt: Path | None = None,
    attempt_build_causal_conv1d: bool = False,
    q2_steps: int | None = None,
    q4_codecs: Sequence[str] = Q4_ALLOWED_CODECS_3ARM,
    q5_n_roots: int | None = None,
    q5_ctrl_n: int | None = None,
    simulate_q1_parity_failure: bool = False,
    allow_diagnostic_q0_no_ckpt: bool = False,
    allow_q0_sign_probe_only: bool = False,
    allow_exploratory_root_overlap: bool = False,
) -> dict[str, Any]:
    """Execute one stage or the full fail-closed Q0 -> Q5 Wave-B pipeline."""
    _assert_mock_cpu_only(mock=mock, device=device)
    st = str(stage).strip().lower()
    if st not in WAVEB_CLI_STAGE_CHOICES:
        raise ValueError(f"Unsupported stage={stage!r}; expected one of {WAVEB_CLI_STAGE_CHOICES}")

    eff_allow_diag_q0 = bool(allow_diagnostic_q0_no_ckpt or allow_q0_sign_probe_only)

    # In mock CPU mode, coerce default bfloat16 CLI flag safely to float32 unless caller passed float32
    eff_dtype = "float32" if (mock and device == "cpu" and dtype_str == "bfloat16") else dtype_str
    run_stages = WAVEB_STAGES if st == "all" else (st,)
    out_dir.mkdir(parents=True, exist_ok=True)

    guard = GpuStopSafetyGuard(
        receipt_path=out_dir / "gpu_stop_safety_receipt.json",
        max_cu_budget=25.0,
        install_signal_handlers=False,
    )
    t0 = time.monotonic()
    stage_results: dict[str, Any] = {}
    q0_scientific_ticket_issued: bool | None = None
    q0_advancement_mode: str | None = None
    try:
        for sid in run_stages:
            if sid == "q1":
                if not mock:
                    q0_rec_path = out_dir / "q0" / "q0_receipt.json"
                    if not q0_rec_path.is_file():
                        raise RuntimeError("Q1 live mode blocked: missing q0/q0_receipt.json")
                    q0_scientific_ticket_issued, q0_advancement_mode = _verify_q0_advancement_gate(
                        out_dir,
                        mock=False,
                        allow_diagnostic_q0_no_ckpt=eff_allow_diag_q0,
                    )
                elif (out_dir / "q0" / "q0_receipt.json").is_file():
                    q0_scientific_ticket_issued, q0_advancement_mode = _verify_q0_advancement_gate(
                        out_dir,
                        mock=True,
                        allow_diagnostic_q0_no_ckpt=eff_allow_diag_q0,
                    )
                else:
                    q0_scientific_ticket_issued, q0_advancement_mode = False, "MOCK_MODE"
            elif sid in ("q2", "q3", "q4", "q5"):
                bt_cur = lock_backend_tuple(device)
                _check_backend_lock(out_dir, bt_cur.to_dict(), stage_id=sid, mock=mock)
                if sid == "q4":
                    _verify_q3_receipt_for_q4(out_dir, bt_cur.digest_sha256(), mock=mock)
                elif sid == "q5":
                    _verify_q4_champion_for_q5(
                        out_dir,
                        bt_sha=bt_cur.digest_sha256(),
                        winning_codec=None,
                        a_s2_ckpt=None,
                        mock=mock,
                        load_checkpoint=False,
                        verify_runtime_tokenizer=False,
                    )

            if sid == "q0":
                stage_results["q0"] = run_stage_q0(
                    out_dir=out_dir, device=device, dtype_str=eff_dtype, mock=mock, q0_ckpt=q0_ckpt
                )
            elif sid == "q1":
                stage_results["q1"] = run_stage_q1(
                    out_dir=out_dir,
                    device=device,
                    dtype_str=eff_dtype,
                    mock=mock,
                    attempt_build_causal_conv1d=attempt_build_causal_conv1d,
                    simulate_q1_parity_failure=simulate_q1_parity_failure,
                    allow_diagnostic_q0_no_ckpt=eff_allow_diag_q0,
                )
            elif sid == "q2":
                stage_results["q2"] = run_stage_q2(
                    out_dir=out_dir, device=device, dtype_str=eff_dtype, mock=mock, q2_steps=q2_steps
                )
            elif sid == "q3":
                stage_results["q3"] = run_stage_q3(
                    out_dir=out_dir, device=device, dtype_str=eff_dtype, mock=mock
                )
            elif sid == "q4":
                stage_results["q4"] = run_stage_q4(
                    out_dir=out_dir, device=device, dtype_str=eff_dtype, mock=mock, codecs=q4_codecs
                )
            elif sid == "q5":
                stage_results["q5"] = run_stage_q5(
                    out_dir=out_dir,
                    device=device,
                    dtype_str=eff_dtype,
                    mock=mock,
                    n_roots=q5_n_roots,
                    ctrl_n=q5_ctrl_n,
                    allow_exploratory_root_overlap=allow_exploratory_root_overlap,
                )

            rec_path = out_dir / sid / f"{sid}_receipt.json"
            if not rec_path.is_file():
                raise RuntimeError(f"Stage {sid} exited without writing persisted receipt {rec_path.name}")
            persisted = read_json(rec_path)
            if persisted.get("passed") is not True or stage_results[sid].get("passed") is not True:
                raise RuntimeError(
                    f"Stage {sid} failed closed via persisted receipt check "
                    f"(verdict={persisted.get('verdict')!r})"
                )
            if sid == "q0" and len(run_stages) > 1:
                q0_scientific_ticket_issued, q0_advancement_mode = _verify_q0_advancement_gate(
                    persisted,
                    mock=mock,
                    allow_diagnostic_q0_no_ckpt=eff_allow_diag_q0,
                )
    except Exception as exc:
        guard.trigger_stop(f"STAGE_FAILURE:{st}", {"error": f"{type(exc).__name__}: {exc}"})
        raise

    summary = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage_requested": st,
        "stages_executed": list(run_stages),
        "is_mock": bool(mock),
        "device": device,
        "dtype": eff_dtype,
        "blind64_status": Q5_BLIND64_STATUS,
        "q0_scientific_ticket_issued": q0_scientific_ticket_issued,
        "q0_advancement_mode": q0_advancement_mode,
        "wired_packages": {
            "stage22_host_1a_v2": S22A_V2_SPEC_ID,
            "stage22_codecs_v2": "EMFF-S22-CODECS-V2",
            "stage22_phys_1b_v2": STAGE22_1B_V2_SPEC_ID,
            "stage22_l4_engine": S22_L4_ENGINE_SPEC_ID,
            "stage22_stats_v2": STATS_V2_SPEC_ID,
            "stage22_parity_strict": PARITY_STRICT_SPEC_ID,
        },
        "stage_verdicts": {k: v["verdict"] for k, v in stage_results.items()},
        "all_passed": all(bool(v["passed"]) for v in stage_results.values()),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(out_dir / "waveb_q0_q5_summary.json", summary)
    return {"summary": summary, "stages": stage_results}


def _build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="EM-FloatFormer Stage 22 Unified Colab L4 Wave-B Q0-Q5 Pipeline"
    )
    parser.add_argument(
        "--stage",
        type=str,
        choices=WAVEB_CLI_STAGE_CHOICES,
        default="all",
        help="Execution stage: q0|q1|q2|q3|q4|q5|all",
    )
    parser.add_argument("--mock", action="store_true", help="Run fast single-thread CPU mock pipeline")
    parser.add_argument("--device", type=str, default="cpu", help="Target torch device (e.g. cpu, cuda)")
    parser.add_argument(
        "--dtype",
        type=str,
        choices=("float32", "bfloat16"),
        default="bfloat16",
        help="Compute dtype (cuda defaults to bfloat16; mock CPU coerces to float32)",
    )
    parser.add_argument("--out-dir", type=Path, required=True, help="Output directory for stage receipts")
    parser.add_argument("--q0-ckpt", type=Path, default=None, help="Optional archived A-D0R checkpoint for Q0 replay")
    parser.add_argument(
        "--attempt-build-causal-conv1d",
        action="store_true",
        help="Allow Q1 5-minute SM 8.9 causal-conv1d wheel build on CUDA",
    )
    parser.add_argument("--q2-steps", type=int, default=None, help="Override Q2 base352 anchor step count")
    parser.add_argument(
        "--q4-codecs",
        type=str,
        default=",".join(Q4_ALLOWED_CODECS_3ARM),
        help="Comma-separated signed-decimal codecs for Q4 (alpha63 is hard-banned)",
    )
    parser.add_argument("--q5-n-roots", type=int, default=None, help="Override Q5 roots per panel")
    parser.add_argument("--q5-ctrl-n", type=int, default=None, help="Override Q5 negative-control count")
    parser.add_argument(
        "--allow-diagnostic-q0-no-ckpt",
        action="store_true",
        help="Explicit opt-in permitting DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT Q0 to advance without a scientific Q0 ticket",
    )
    parser.add_argument(
        "--allow-q0-sign-probe-only",
        action="store_true",
        help="Alias for --allow-diagnostic-q0-no-ckpt matching colab_waveb_driver.py",
    )
    parser.add_argument(
        "--allow-exploratory-root-overlap",
        action="store_true",
        help="Explicit exploratory opt-in permitting overlapping Q4/Q5 splits (forces e1_signoff_ready=False)",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_arg_parser()
    args = parser.parse_args(argv)
    if args.mock:
        torch.set_num_threads(1)
    q4_codecs = tuple(c.strip() for c in str(args.q4_codecs).split(",") if c.strip())
    res = run_waveb_pipeline(
        stage=args.stage,
        out_dir=args.out_dir,
        device=args.device,
        dtype_str=args.dtype,
        mock=bool(args.mock),
        q0_ckpt=args.q0_ckpt,
        attempt_build_causal_conv1d=bool(args.attempt_build_causal_conv1d),
        q2_steps=args.q2_steps,
        q4_codecs=q4_codecs,
        q5_n_roots=args.q5_n_roots,
        q5_ctrl_n=args.q5_ctrl_n,
        allow_diagnostic_q0_no_ckpt=bool(args.allow_diagnostic_q0_no_ckpt),
        allow_q0_sign_probe_only=bool(args.allow_q0_sign_probe_only),
        allow_exploratory_root_overlap=bool(args.allow_exploratory_root_overlap),
    )
    print(json.dumps(res["summary"], indent=2, sort_keys=True, allow_nan=False), flush=True)
    return 0 if res["summary"]["all_passed"] else 1


__all__ = [
    "check_ruling_h6_flag_mapping",
    "evaluate_as1_strict_6_intersection",
    "evaluate_dual_t_oracle_gate",
    "guard_no_d0r_to_s2_leak",
    "main",
    "run_stage_q0",
    "run_stage_q1",
    "run_stage_q2",
    "run_stage_q3",
    "run_stage_q4",
    "run_stage_q5",
    "run_waveb_pipeline",
    "select_q4_winning_codec",
    "validate_q4_codec_allowlist",
]

if __name__ == "__main__":
    raise SystemExit(main())
