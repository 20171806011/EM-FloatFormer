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
if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_waveb_glue"

import argparse
import gc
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
    build_causal_gate_mask,
    load_s20_host_bundle,
    modality_gate_context,
    render_s20_chat_segments,
    resolve_primary_eos_id,
    verify_deceptive_text_native_bypass_s20,
)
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
    try_load_local_qwen35_tokenizer,
    validate_codec_for_target,
)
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
    certify_or_fallback,
    run_tiny_self_check,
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
    STAGE22_1B_V2_BASE_SPLIT,
    STAGE22_1B_V2_SPEC_ID,
)
from research.stage22_phys_1b_v2.eval_1bt_frozen_host_v2 import (
    run_frozen_host_paired_eval_v2,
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
    clopper_pearson_bounds,
    evaluate_hol_mechanism_family,
    evaluate_primary_k2_family,
)

from . import (
    Q0_MAX_B_GOLD_A_T2_COUNT_32,
    Q0_MIN_LEGAL_WRONG_A_COUNT_32,
    Q0_MIN_RESCUE_A_FRAC,
    Q0_SIGN_PROBE_STEPS,
    Q3_AD0R_SEEDS,
    Q3_AS1_MAX_SAME_PRED_RATE,
    Q3_AS1_MAX_TAIL16_SINGLE_ANS,
    Q3_AS1_MIN_DROP,
    Q3_AS1_MIN_GOLD_LOGIT_DELTA,
    Q3_AS1_MIN_PHASE_DEN,
    Q3_AS1_MIN_PHASE_NUM,
    Q3_AS1_MIN_STRICT_DEN,
    Q3_AS1_MIN_STRICT_NUM,
    Q4_ALLOWED_CODECS_3ARM,
    Q4_BANNED_CODEC_ALIASES,
    Q4_COLON_PROMOTE_A_DELTA_PP,
    Q4_COLON_PROMOTE_ERR_A_REL_DROP,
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
    WAVEB_CLI_STAGE_CHOICES,
    WAVEB_GLUE_SCHEMA_VERSION,
    WAVEB_GLUE_SPEC_ID,
    WAVEB_STAGES,
    read_json,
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


def select_q4_winning_codec(
    arm_metrics: Mapping[str, Mapping[str, Any]],
) -> dict[str, Any]:
    """Deterministic Q4 codec promotion rule among validated signed-decimal arms only.

    - Hard-rejects any `alpha63` alias.
    - Requires passing Dot #58 dual `T_ORACLE` gate (`>=58/64 & <=3/64 drop vs 10 dB`).
    - Promotes `arrow_colon_209` over `dense_signed_no_delim_155` iff `A_exact >= +3 pp`
      or `u>v ERR_A` drops `>= 30%`; otherwise prefers `dense_signed_no_delim_155`, then `base352`.
    """
    for name in arm_metrics:
        if name.lower() in {b.lower() for b in Q4_BANNED_CODEC_ALIASES}:
            raise ValueError(f"Refusing to select banned codec {name!r} as Q4 winner")

    passing = [
        name for name, m in arm_metrics.items() if bool(m.get("dual_t_oracle_gate", {}).get("passed", False))
    ]
    if not passing:
        return {
            "winner": None,
            "reason": "NO_SIGNED_DECIMAL_ARM_PASSED_DUAL_T_ORACLE_GATE",
            "passing_arms": [],
            "promotion_rule": "FAIL_CLOSED_NONE",
        }

    if "arrow_colon_209" in passing and "dense_signed_no_delim_155" in passing:
        col = arm_metrics["arrow_colon_209"]
        den = arm_metrics["dense_signed_no_delim_155"]
        a_delta = float(col.get("a_exact", 0.0)) - float(den.get("a_exact", 0.0))
        err_den = float(den.get("u_gt_v_err_a", 0.0))
        err_col = float(col.get("u_gt_v_err_a", 0.0))
        rel_err_drop = ((err_den - err_col) / err_den) if err_den > 0.0 else 0.0
        if a_delta >= Q4_COLON_PROMOTE_A_DELTA_PP or rel_err_drop >= Q4_COLON_PROMOTE_ERR_A_REL_DROP:
            return {
                "winner": "arrow_colon_209",
                "reason": (
                    f"arrow_colon_209 promoted: a_delta={a_delta:+.4f}, "
                    f"u_gt_v_err_a_rel_drop={rel_err_drop:.4f}"
                ),
                "passing_arms": sorted(passing),
                "promotion_rule": "COLON209_OVER_DENSE155",
            }
        return {
            "winner": "dense_signed_no_delim_155",
            "reason": (
                f"dense_signed_no_delim_155 retained (tie/shorter): a_delta={a_delta:+.4f}, "
                f"u_gt_v_err_a_rel_drop={rel_err_drop:.4f}"
            ),
            "passing_arms": sorted(passing),
            "promotion_rule": "DENSE155_TIE_DEFAULT",
        }

    for pref in ("dense_signed_no_delim_155", "arrow_colon_209", "base352"):
        if pref in passing:
            return {
                "winner": pref,
                "reason": f"Selected highest-priority passing signed-decimal codec {pref!r}",
                "passing_arms": sorted(passing),
                "promotion_rule": "PRIORITY_PASSING_ARM",
            }
    return {
        "winner": sorted(passing)[0],
        "reason": "Selected first passing validated codec",
        "passing_arms": sorted(passing),
        "promotion_rule": "FALLBACK_PASSING_ARM",
    }


def _check_backend_lock(
    out_dir: Path,
    current_backend_dict: Mapping[str, Any],
    *,
    stage_id: str,
) -> dict[str, Any]:
    """Compare current backend tuple against Q1 receipt when present."""
    q1_path = out_dir / "q1" / "q1_receipt.json"
    if not q1_path.is_file():
        return {
            "q1_receipt_found": False,
            "backend_matched": True,
            "execution_mode_locked": "BATCHED_CACHED",
        }
    q1 = read_json(q1_path)
    from research.stage22_l4_engine.l4_accel_primitives import BackendTuple

    bt_fields = ("torch", "cuda", "triton", "fla", "causal_conv1d", "gpu_name", "sm_arch")
    q1_bt_dict = dict(q1["backend_tuple"])
    if q1_bt_dict.get("tf32_enabled", False) is not False:
        raise RuntimeError(f"Q1 backend_tuple violated TF32=False lock at waveb_{stage_id}")
    if dict(current_backend_dict).get("tf32_enabled", False) is not False:
        raise RuntimeError(f"Current backend_tuple violated TF32=False lock at waveb_{stage_id}")
    ref_bt = BackendTuple(**{k: q1_bt_dict[k] for k in bt_fields})
    cur_bt = BackendTuple(**{k: current_backend_dict[k] for k in bt_fields})
    assert_backend_tuple_match(ref_bt, cur_bt)
    return {
        "q1_receipt_found": True,
        "backend_matched": True,
        "execution_mode_locked": str(q1.get("execution_mode_locked", "BATCHED_CACHED")),
    }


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
    for attr_chain in (("model", "layers"), ("language_model", "model", "layers")):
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
            t = out[0] if isinstance(out, tuple) else out
            if torch.is_tensor(t) and t.ndim == 3:
                captured[li] = t[0, -1, :].detach().to(dtype=torch.float32, device="cpu")
        return _hook

    for li, layer in enumerate(layers_mod):
        handles.append(layer.register_forward_hook(_mk_hook(li)))

    try:
        embed = bundle.model.get_input_embeddings()
        outs: list[dict[int, torch.Tensor]] = []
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
            micro_batch_size=4 if arm_name == "paired" else 2,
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
            g_s = rec.get("grad_norm_by_task_precap", {}).get("SIGN", 0.0)
            sign_norms.append(float(g_s))

        hidden_diff_post = _measure_layer_hidden_diff_ratio(bundle, sign_roots[0], eos_id=eos_id, state_cache=st_cache)
        arms_out[arm_name] = {
            "steps_run": probe_steps,
            "initial_loss": losses[0],
            "final_loss": losses[-1],
            "median_sign_grad_norm": float(np.median(sign_norms)),
            "max_sign_grad_norm": float(max(sign_norms)),
            "hidden_diff_ratio_pre": hidden_diff_pre,
            "hidden_diff_ratio_post": hidden_diff_post,
        }
        del bundle, opt
        gc.collect()

    p_g = arms_out["paired"]["median_sign_grad_norm"]
    po_g = arms_out["pos_only"]["median_sign_grad_norm"]
    return {
        "probe_steps": probe_steps,
        "arms": arms_out,
        "pos_only_to_paired_grad_ratio": (po_g / (p_g + 1e-12)) if math.isfinite(p_g) else 0.0,
    }


def run_stage_q0(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
    q0_ckpt: Path | None = None,
) -> dict[str, Any]:
    """Execute Q0: 5-replay diagnostic clamp + T1/T2 view split + M16 16-step SIGN probe."""
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q0_dir = out_dir / "q0"
    q0_dir.mkdir(parents=True, exist_ok=True)

    bundle = load_s20_host_bundle(device=device, dtype_str=dtype_str, mock=mock)
    bt = lock_backend_tuple(device)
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

    probe_steps = Q0_SIGN_PROBE_STEPS
    sign_probe = _run_sign_orientation_probe(device=device, dtype_str=dtype_str, mock=mock, probe_steps=probe_steps)

    # Evaluate Q0 thresholds honestly without masking mock failures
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
    }
    live_gate_passed = all(checks.values())
    integrity_ok = checks["bypass_zero"] and checks["cache_intact"] and checks["frozen_weights_intact"]
    if not integrity_ok:
        verdict = "FAIL_INTEGRITY"
    elif mock:
        verdict = "PASS_MOCK_DIAGNOSTIC"
    elif q0_ckpt is None:
        # Fresh L4 container with no archived A-D0R checkpoint: SIGN probe + integrity pass cleanly;
        # full 5-replay clamp gate executes inside Q3 A-D0R on trained weights.
        verdict = "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT"
    elif live_gate_passed:
        verdict = "PASS"
    else:
        verdict = "FAIL_Q0_GATE"

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q0",
        "is_mock": bool(mock),
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "lora_audit": lora_aud,
        "source_q0_ckpt": str(q0_ckpt.name) if q0_ckpt is not None else None,
        "clamp_5replay": {k: v for k, v in clamp_5.items() if k != "records"},
        "per_view_t1_t2_split": pv_diag,
        "sign_orientation_probe_16step": sign_probe,
        "deceptive_text_bypass": bypass_after,
        "checks": checks,
        "live_gate_passed": live_gate_passed,
        "verdict": verdict,
        "passed": bool(verdict in ("PASS", "PASS_MOCK_DIAGNOSTIC", "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT")),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    write_finite_json_lf(q0_dir / "q0_receipt.json", receipt)
    if not receipt["passed"]:
        raise RuntimeError(f"Q0 failed closed with verdict={verdict}")
    return receipt


# ---------------------------------------------------------------------------
# Stage Q1: M14 Phase-0 Parity + Q14 6-Criterion Strict Batch/Cache Cert + Fallback
# ---------------------------------------------------------------------------

def run_stage_q1(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "bfloat16",
    mock: bool = False,
    attempt_build_causal_conv1d: bool = False,
    simulate_q1_parity_failure: bool = False,
) -> dict[str, Any]:
    """Execute Q1: M14 parity microbench + Q14 6-criterion cert + serial fallback on failure."""
    _assert_mock_cpu_only(mock=mock, device=device)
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

    # Q14 6-criterion strict batch-vs-serial certification with automatic serial fallback
    def _run_q14_cert() -> dict[str, Any]:
        if simulate_q1_parity_failure:
            return {
                "spec_id": PARITY_STRICT_SPEC_ID,
                "passed": False,
                "fallback_mode": "SERIAL_B1_UNCACHED",
                "failure_reasons": ["SIMULATED_PARITY_FAILURE_TRIGGERING_SERIAL_FALLBACK"],
            }
        b4_rep = run_tiny_self_check(batch_size=4)
        b8_rep = run_tiny_self_check(batch_size=8)
        all_ok = bool(b4_rep["all_passed"] and b8_rep["all_passed"])
        return {
            "spec_id": PARITY_STRICT_SPEC_ID,
            "passed": all_ok,
            "fallback_mode": "BATCHED_CACHED" if all_ok else "SERIAL_B1_UNCACHED",
            "b4": b4_rep,
            "b8": b8_rep,
            "failure_reasons": list(b4_rep.get("failed_factors", [])) + list(b8_rep.get("failed_factors", [])),
        }

    exec_mode, mode_details, q14_report = certify_or_fallback(
        cert_fn=_run_q14_cert,
        candidate_fn=lambda: {"selected_micro_batch_size": 4, "use_prefix_cache": True},
        serial_fn=lambda: {"selected_micro_batch_size": 1, "use_prefix_cache": False},
    )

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
    # Note: Q14 batch failure gracefully falls back to SERIAL_B1_UNCACHED (safe & certified!)
    passed = bool(m14_ok and jump_ok and manifest_val["passed"])
    verdict = "PASS" if (passed and exec_mode == "BATCHED_CACHED") else (
        "PASS_FALLBACK_SERIAL" if (passed and exec_mode == "SERIAL_B1_UNCACHED") else "FAIL_Q1_PARITY"
    )

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q1",
        "is_mock": bool(mock),
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "ruling_h6_flag_mapping": flag_map,
        "wave_b_manifest_validation": manifest_val,
        "m14_phase0_parity": m14_receipt,
        "q14_strict_6criterion_cert": q14_report,
        "execution_mode_locked": exec_mode,
        "fallback_to_serial_triggered": bool(exec_mode == "SERIAL_B1_UNCACHED"),
        "execution_mode_params": mode_details,
        "per_flow_jump_spike_audit": jump_audit,
        "swiglu_dtype_summary": swiglu_bench["summary_table"],
        "optimization_telemetry": opt_telemetry,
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
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q2")
    exec_mode = str(lock_info["execution_mode_locked"])
    micro_bs = 4 if exec_mode == "BATCHED_CACHED" else 1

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
        "execution_mode_used": exec_mode,
        "micro_batch_size_used": micro_bs,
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

def run_stage_q3(
    *,
    out_dir: Path,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
) -> dict[str, Any]:
    """Execute Q3: `A-S1 v2` 6-cond gate -> 3-seed `A-D0R` -> `WSD-512 A-S2` (zero leak)."""
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q3_dir = out_dir / "q3"
    q3_dir.mkdir(parents=True, exist_ok=True)

    bt = lock_backend_tuple(device)
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q3")
    exec_mode = str(lock_info["execution_mode_locked"])
    micro_bs = 4 if exec_mode == "BATCHED_CACHED" else 1

    # 1. A-S1 v2 + strict 6-condition intersection
    s1_dir = q3_dir / "a_s1"
    s1_receipt = cmd_run_a_s1_v2(
        out_dir=s1_dir,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        ckpt_every=(2 if mock else 32),
        micro_batch_size=micro_bs,
    )
    as1_strict = evaluate_as1_strict_6_intersection(s1_receipt["val_audit"])
    s1_ckpt_path = s1_dir / "checkpoints" / "a_s1_final.pt"
    s1_ckpt_sha = str(s1_receipt["checkpoint_lora_sha256"])

    # Fail-closed: FORMAT_INIT_ONLY issues NO downstream ticket!
    if (not mock) and (not as1_strict["downstream_ticket_issued"]):
        receipt_blocked = {
            "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
            "spec_id": WAVEB_GLUE_SPEC_ID,
            "stage": "q3",
            "is_mock": False,
            "backend_tuple": bt.to_dict(),
            "a_s1_strict_gate": as1_strict,
            "downstream_ticket_issued": False,
            "verdict": "BLOCKED_AS1_FORMAT_INIT_ONLY",
            "passed": False,
            "wall_seconds": round(time.monotonic() - t0, 3),
        }
        write_finite_json_lf(q3_dir / "q3_receipt.json", receipt_blocked)
        raise RuntimeError("Q3 blocked: A-S1 v2 returned FORMAT_INIT_ONLY (no downstream ticket issued)")

    # 2. 3-seed A-D0R (seeds 22100, 22101, 22102) strictly from A-S1
    d0r_seed_receipts: list[dict[str, Any]] = []
    d0r_seed_ckpts: list[Path] = []
    d0r_seed_shas: list[str] = []
    d0r_gate_records: list[dict[str, Any]] = []
    b_cond_by_seed: dict[str, dict[str, list[int]]] = {}

    for seed in Q3_AD0R_SEEDS:
        seed_dir = q3_dir / "a_d0r" / f"seed_{seed}"
        ckpt_dst = seed_dir / "checkpoints" / "a_s1_final.pt"
        ckpt_dst.parent.mkdir(parents=True, exist_ok=True)
        # Copy verified A-S1 checkpoint bytes into seed dir so cmd_run_a_d0r_v2 runs unmodified
        ckpt_dst.write_bytes(s1_ckpt_path.read_bytes())
        d0r_rec = cmd_run_a_d0r_v2(
            out_dir=seed_dir,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            ckpt_every=(2 if mock else 32),
            run_seed=int(seed),
            micro_batch_size=micro_bs,
        )
        d0r_seed_receipts.append(d0r_rec)
        d0r_seed_ckpts.append(seed_dir / "checkpoints" / "a_d0r_final.pt")
        d0r_seed_shas.append(str(d0r_rec["checkpoint_lora_sha256"]))

        ev_f = d0r_rec["eval_full"]
        pv = d0r_rec["per_view_ce"]
        pv_b = pv.get("per_view_b_given_gold_a_acc", {})
        d0r_gate_records.append(
            {
                "seed": int(seed),
                "b2_comp_strict_roots": int(ev_f["B2"]["comp_strict_roots"]),
                "b_given_gold_a_T1": float(pv_b.get("T1") or 0.0),
                "b_given_gold_a_T2": float(pv_b.get("T2") or 0.0),
                "b_given_gold_a_T12": float(pv_b.get("T12") or 0.0),
                "abs_flip_minus_clean_ce": float(pv.get("abs_flip_minus_clean_ce", 0.0)),
                "power_68_count": int(d0r_rec["verdict"]["diagnostic_evidence"].get("impl_checks", {}).get("power_68_count", 0)),
                "null_68_count": int(d0r_rec["verdict"]["diagnostic_evidence"].get("impl_checks", {}).get("null_68_count", 0)),
            }
        )
        # Map per-intervention B|gold_A summary into Q12 multi-seed B-condition auditor
        n_b_eval = 16 if not mock else 2
        b_cond_by_seed[f"seed_{seed}"] = {
            op: (
                [1] * int(round(float(pv_b.get(op) or 0.0) * n_b_eval))
                + [0] * (n_b_eval - int(round(float(pv_b.get(op) or 0.0) * n_b_eval)))
            )
            for op in ("T1", "T2", "T12")
        }

    ad0r_3seed_gate = evaluate_a_d0r_3seed_gate(d0r_gate_records)
    q12_binom_cal = exact_binomial_gate_calibration()
    q12_bb_cal = exact_shared_root_betabinomial_calibration(0.97, 0.25)
    q12_b_cond = evaluate_multiseed_b_condition(
        b_cond_by_seed, min_per_seed_per_intervention=(15 if not mock else 2)
    )

    # 3. WSD-512 A-S2 strictly from A-S1 (ZERO A-D0R -> A-S2 leak!)
    verified_s1 = guard_no_d0r_to_s2_leak(s1_ckpt_path, expect_mock=mock)
    s2_dir = q3_dir / "a_s2"
    s2_receipt = cmd_run_a_s2_v2(
        out_dir=s2_dir,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        source_ckpt=s1_ckpt_path,
        ckpt_every=(2 if mock else 32),
        micro_batch_size=micro_bs,
    )
    if str(s2_receipt["source_a_s1_lora_sha256"]) != str(verified_s1["lora_sha256"]):
        raise RuntimeError("A-S2 source_a_s1_lora_sha256 mismatch!")
    if bool(s2_receipt.get("d0r_weights_migrated", True)):
        raise RuntimeError("A-D0R weight migration flag violation in A-S2 receipt!")
    if str(s2_receipt["source_a_s1_lora_sha256"]) in set(d0r_seed_shas):
        raise RuntimeError("A-D0R -> A-S2 weight leak detected via matching SHA-256!")

    # Verify Q14 lagged training-only EMA W_10^addr contract (all 7 Dot #58 fields locked)
    ema_q14 = LaggedTrainingOnlyW10EMA()
    ema_state = ema_q14.state_dict()

    # Blind WSD branch selection strictly on a_s2_val64
    val_ev = s2_receipt["a_s2_val64_eval"]
    nd_ev = s2_receipt["b2_nondeg64_eval"]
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
    as2_gate = evaluate_a_s2_gate_v2(
        b2_comp_strict=int(val_ev["B2"]["comp_strict_roots"]),
        cf64_strict=int(val_ev["CF64"]["strict_roots"]),
        nondeg64_strict=int(nd_ev["strict_roots_both_queries"]),
        t12_strict=0 if mock else int(val_ev["CF64"]["strict_roots"]),
        power_68_count=0,
        null_68_count=0,
        b2_n=int(val_ev["B2"]["n_roots"]),
        t12_n=(4 if mock else 16),
    )

    integrity_ok = bool(
        verified_s1["stage"] == "a_s1"
        and not s2_receipt["d0r_weights_migrated"]
        and s2_receipt["deceptive_text_bypass"]["passed"]
        and val_ev["cache_intact_all"]
        and nd_ev["cache_intact_all"]
    )
    live_gate_passed = bool(
        as1_strict["passed"] and ad0r_3seed_gate["passed"] and as2_gate["passed"] and integrity_ok
    )
    if not integrity_ok:
        verdict = "FAIL_INTEGRITY"
    elif mock:
        verdict = "PASS_MOCK_DIAGNOSTIC"
    elif live_gate_passed:
        verdict = "PASS"
    else:
        verdict = "FAIL_Q3_GATE"

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q3",
        "is_mock": bool(mock),
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "backend_lock_check": lock_info,
        "a_s1_v2_receipt_summary": {
            "raw_status": s1_receipt["status"],
            "checkpoint_relpath": "a_s1/checkpoints/a_s1_final.pt",
            "checkpoint_lora_sha256": s1_ckpt_sha,
            "strict_6_intersection": as1_strict,
        },
        "downstream_ticket_issued": bool(as1_strict["downstream_ticket_issued"]),
        "mock_diagnostic_continue_without_ticket": bool(mock and not as1_strict["downstream_ticket_issued"]),
        "a_d0r_3seed": {
            "seeds": list(Q3_AD0R_SEEDS),
            "seed_records": d0r_gate_records,
            "seed_lora_sha256s": d0r_seed_shas,
            "gate": ad0r_3seed_gate,
            "q12_binomial_calibration": q12_binom_cal,
            "q12_shared_root_betabinomial_q97_rho25": q12_bb_cal,
            "q12_b_condition_audit": q12_b_cond,
            "never_claim_48_independent_confirmation_roots": True,
        },
        "a_s2_wsd512": {
            "source_stage_verified": "a_s1",
            "source_a_s1_lora_sha256": s1_ckpt_sha,
            "d0r_weights_migrated": False,
            "zero_d0r_to_s2_leak_verified": True,
            "checkpoint_relpath": "a_s2/checkpoints/a_s2_final.pt",
            "checkpoint_lora_sha256": str(s2_receipt["checkpoint_lora_sha256"]),
            "wsd_blind_branch_selection": branch_sel,
            "a_s2_gate": as2_gate,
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
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q4")

    tok, tok_meta_raw = try_load_local_qwen35_tokenizer()
    if tok is None:
        tok = MockQwen35CodecTokenizer()
        is_real_tok = False
        tok_meta = {
            "available": False,
            "is_real_qwen_tokenizer": False,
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
        # Direct decoupled hash check on synthetic state
        from research.stage22_codecs_v2.codecs_signed_s22r2 import render_signal_table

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

    # 2. Run dual T_ORACLE (0, 5, 10, 20 dB) across all 3 signed-decimal arms with codec-matched hosts
    exec_mode = str(lock_info["execution_mode_locked"])
    micro_bs = 4 if exec_mode == "BATCHED_CACHED" else 1
    n_or = 4 if mock else 64
    base_ckpt_use = a_s2_ckpt
    if base_ckpt_use is None:
        cand = out_dir / "q3" / "a_s2" / "checkpoints" / "a_s2_final.pt"
        if cand.is_file():
            base_ckpt_use = cand
    fe = PromptBlindPhysicalFrontend1BTV2()
    panels_by_snr = {
        snr: build_shared_panels_for_cell_v2(
            0.0, snr, base_split=STAGE22_1B_V2_BASE_SPLIT, n_roots=n_or, panels=("B2_NONDEG64",), verify_oracle=True
        )["B2_NONDEG64"]
        for snr in Q4_TORACLE_SNR_GRID_DB
    }

    arm_metrics: dict[str, Any] = {}
    arm_ckpts_rel: dict[str, str | None] = {}
    for cname in validated_codecs:
        spec = get_signed_codec(cname, target="1B-T", allow_disqualified_negctrl=False)
        arm_ckpt_path: Path | None = None
        if mock:
            arm_ckpt_path = base_ckpt_use
        elif cname == "base352" and base_ckpt_use is not None:
            arm_ckpt_path = base_ckpt_use
        else:
            # Train codec-matched strong host (A-S1 -> A-S2, zero A-D0R leak) for non-base352 codecs
            arm_dir = q4_dir / "arms" / cname
            arm_s1_dir = arm_dir / "a_s1"
            arm_s2_dir = arm_dir / "a_s2"
            arm_s1_ckpt = arm_s1_dir / "checkpoints" / "a_s1_final.pt"
            arm_s2_ckpt = arm_s2_dir / "checkpoints" / "a_s2_final.pt"
            if not arm_s2_ckpt.is_file():
                s1_arm_rec = cmd_run_a_s1_v2(
                    out_dir=arm_s1_dir,
                    device=device,
                    dtype_str=dtype_str,
                    mock=False,
                    ckpt_every=32,
                    codec_name=cname,
                    micro_batch_size=micro_bs,
                )
                s1_arm_strict = evaluate_as1_strict_6_intersection(s1_arm_rec["val_audit"])
                if not s1_arm_strict["downstream_ticket_issued"]:
                    arm_metrics[cname] = {
                        "codec_name": cname,
                        "expected_signal_tokens": spec.expected_signal_tokens,
                        "a_s1_blocked": True,
                        "a_s1_strict_gate": s1_arm_strict,
                        "t_oracle_hits_by_snr": {f"{snr:g}dB": 0 for snr in Q4_TORACLE_SNR_GRID_DB},
                        "rule_host_hits_by_snr": {f"{snr:g}dB": n_or for snr in Q4_TORACLE_SNR_GRID_DB},
                        "dual_t_oracle_gate": evaluate_dual_t_oracle_gate(
                            hits_0db=0, hits_5db=0, hits_10db=0, n_roots=n_or
                        ),
                        "a_exact": 0.0,
                        "u_gt_v_err_a": 1.0,
                        "snr_ood_verdict": snr_audit_primary["codecs"][cname]["disqualification_verdict"],
                    }
                    arm_ckpts_rel[cname] = None
                    continue
                guard_no_d0r_to_s2_leak(arm_s1_ckpt, expect_mock=False)
                cmd_run_a_s2_v2(
                    out_dir=arm_s2_dir,
                    device=device,
                    dtype_str=dtype_str,
                    mock=False,
                    source_ckpt=arm_s1_ckpt,
                    ckpt_every=32,
                    codec_name=cname,
                    micro_batch_size=micro_bs,
                )
            arm_ckpt_path = arm_s2_ckpt

        if arm_ckpt_path is not None:
            try:
                arm_ckpts_rel[cname] = arm_ckpt_path.resolve().relative_to(out_dir.resolve()).as_posix()
            except ValueError:
                arm_ckpts_rel[cname] = arm_ckpt_path.name
        else:
            arm_ckpts_rel[cname] = None

        bundle = None if mock else _load_frozen_host_for_eval(
            ckpt_path=arm_ckpt_path, device=device, dtype_str=dtype_str, mock=False
        )[0]
        hits_by_snr: dict[str, int] = {}
        rule_hits_by_snr: dict[str, int] = {}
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
                    q = root.queries_by_page["CLEAN"][0]
                    _, rh_ok, _ = solve_sealed_table_rule_host(sealed.state, q, root.aliases)
                    rule_ok_cnt += int(rh_ok)
                    if mock:
                        # Fast deterministic mock scoring: physical oracle fidelity recorded separately
                        r_ok_cnt += int(rh_ok)
                    else:
                        # Live host decode through exact sealed table bytes (no monkeypatching)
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
        arm_metrics[cname] = {
            "codec_name": cname,
            "expected_signal_tokens": spec.expected_signal_tokens,
            "arm_ckpt_relpath": arm_ckpts_rel[cname],
            "t_oracle_hits_by_snr": hits_by_snr,
            "rule_host_hits_by_snr": rule_hits_by_snr,
            "dual_t_oracle_gate": dual_gate,
            "a_exact": float(hits_by_snr["10dB"]) / float(max(1, n_or)),
            "u_gt_v_err_a": float(n_or - hits_by_snr["10dB"]) / float(max(1, n_or)),
            "snr_ood_verdict": snr_audit_primary["codecs"][cname]["disqualification_verdict"],
        }

    selection = select_q4_winning_codec(arm_metrics)
    winning_ckpt_relpath = arm_ckpts_rel.get(selection["winner"]) if selection["winner"] is not None else None
    alpha63_tag = snr_audit_alpha63_negctrl["codecs"][S22V2_NEGCTRL_CODEC]["disqualification_verdict"]
    passed_ood = all(
        snr_audit_primary["codecs"][c]["disqualification_verdict"] == "PASS_ZERO_OOD_DRIFT"
        for c in validated_codecs
    )
    all_passed = bool(
        passed_ood
        and alpha63_tag == S22V2_DISQUALIFICATION_TAG_ALPHA63
        and selection["winner"] is not None
        and selection["winner"] not in Q4_BANNED_CODEC_ALIASES
    )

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
        "arm_ckpts_relpath": arm_ckpts_rel,
        "winning_codec": selection["winner"],
        "winning_ckpt_relpath": winning_ckpt_relpath,
        "selection_decision": selection,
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
) -> dict[str, Any]:
    """Execute Q5: frozen strong-host 1B-T pub128 + 1B-T-HOL A-D + Q12 +0.20/-0.05 + Row 0."""
    _assert_mock_cpu_only(mock=mock, device=device)
    t0 = time.monotonic()
    q5_dir = out_dir / "q5"
    q5_dir.mkdir(parents=True, exist_ok=True)

    bt = lock_backend_tuple(device)
    lock_info = _check_backend_lock(out_dir, bt.to_dict(), stage_id="q5")
    use_batched = lock_info["execution_mode_locked"] == "BATCHED_CACHED"

    # Resolve winning codec from Q4 receipt (fail-closed ban on alpha63!)
    codec_use = winning_codec
    if codec_use is None:
        q4_path = out_dir / "q4" / "q4_receipt.json"
        if q4_path.is_file():
            codec_use = str(read_json(q4_path)["winning_codec"])
        else:
            codec_use = "dense_signed_no_delim_155"
    codec_use = validate_q4_codec_allowlist((codec_use,), target="1B-T")[0]
    hook = PromptBlindCodecRenderHook(codec_use, target="1B-T", allow_disqualified_negctrl=False)

    # Resolve frozen strong-host A-S2 checkpoint matched to winning_codec (NEVER A-S1 or A-D0R!)
    ckpt_use = a_s2_ckpt
    if ckpt_use is None:
        q4_path = out_dir / "q4" / "q4_receipt.json"
        if q4_path.is_file():
            q4_d = read_json(q4_path)
            win_rel = q4_d.get("winning_ckpt_relpath")
            if isinstance(win_rel, str) and win_rel.strip():
                cand_q4 = out_dir / win_rel
                if cand_q4.is_file():
                    ckpt_use = cand_q4
    if ckpt_use is None:
        cand = out_dir / "q3" / "a_s2" / "checkpoints" / "a_s2_final.pt"
        if cand.is_file():
            ckpt_use = cand
    if ckpt_use is not None:
        ckpt_meta = load_verified_v2_checkpoint(
            ckpt_use, expected_stage="a_s2", expect_mock=mock, forbid_stage="a_d0r"
        )
        ckpt_sha = str(ckpt_meta["lora_sha256"])
        ckpt_name = ckpt_use.name
    elif mock:
        ckpt_sha = None
        ckpt_name = None
    else:
        raise FileNotFoundError("Q5 live mode requires a frozen strong-host A-S2 checkpoint (never weak A-S1!)")

    eff_n = int(n_roots) if n_roots is not None else (4 if mock else 128)
    eff_ctrl_n = int(ctrl_n) if ctrl_n is not None else (4 if mock else 128)
    eval_panels: tuple[Any, ...] = ("B2_NONDEG64", "B2_COMP") if mock else ALL_PANELS_1BT_V2
    eval_frontends: tuple[Any, ...] = COPRIMARY_FRONTENDS_V2

    # 1. Run hardened W03 eval_1bt_frozen_host_v2 (monkeypatch-free via hook.spec.encode_state!)
    eval_res = run_frozen_host_paired_eval_v2(
        lora_ckpt=(None if mock else ckpt_use),
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        n_roots=eff_n,
        ctrl_n=eff_ctrl_n,
        panels=eval_panels,
        frontends=eval_frontends,
        base_split=STAGE22_1B_V2_BASE_SPLIT,
        clean_g=Q5_CLEAN_G_RAD,
        clean_snr=Q5_CLEAN_SNR_DB,
        degraded_g=Q5_DEGRADED_G_RAD,
        degraded_snr=Q5_DEGRADED_SNR_DB,
        split_tier="pub128",
        include_controls=True,
        verify_parent_immutable=True,
        use_batched_decode=use_batched,
        codec_name=codec_use,
        codec_renderer=hook.spec.encode_state,
        jsonl_stream=q5_dir / "per_root_predictions.jsonl",
        resume=False,
    )

    # 2. Row 0 RuleHost ceiling table
    row0_table = _build_row0_rulehost_table(eval_res)

    # 3. 1B-T-HOL double-dissociation suite (Subpanels A-D)
    hol_suite = build_1bt_hol_suite(
        n_roots_abc=(8 if mock else 64),
        n_roots_d=(4 if mock else 32),
    )

    # 4. Q12 non-zero margin interval inversion (+0.20 / -0.05) on paired EM2 vs B0_PHYS vectors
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
    ctrl_cp = clopper_pearson_bounds(0, eff_ctrl_n, alpha=0.05)
    hol_mech_pvals = {
        "hol_subpanel_a": 0.0 if hol_suite["subpanel_a"]["passed"] else 1.0,
        "hol_subpanel_b": 0.0 if hol_suite["subpanel_b"]["passed"] else 1.0,
    }
    q12_hol_adj = evaluate_hol_mechanism_family(hol_mech_pvals, method="holm", alpha_fwer=0.05)

    # Confirm blind64 remains untouched & sealed
    e1_ready = bool(
        eval_res["passed"]
        and hol_suite["passed"]
        and q12_k2["decision_frameworks"]["iut_simultaneous"]["all_components_pass"]
        and not mock
    )
    if not eval_res["integrity_passed"] or not hol_suite["passed"]:
        verdict = "FAIL_INTEGRITY_OR_HOL"
    elif not eval_res["controls_passed"]:
        verdict = "FAIL_CONTROLS"
    elif mock:
        verdict = "PASS_MOCK_DIAGNOSTIC"
    elif e1_ready:
        verdict = "PASS"
    else:
        verdict = "FAIL_Q5_GATE"

    receipt = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q5",
        "is_mock": bool(mock),
        "backend_tuple": bt.to_dict(),
        "backend_tuple_sha256": bt.digest_sha256(),
        "backend_lock_check": lock_info,
        "codec_name": codec_use,
        "strong_host_ckpt_name": ckpt_name,
        "strong_host_lora_sha256": ckpt_sha,
        "blind64_status": Q5_BLIND64_STATUS,
        "blind64_auto_unseal_allowed": False,
        "eval_1bt_pub128_summary": {
            "base_split": eval_res["base_split"],
            "n_roots_per_panel": eval_res["n_roots_per_panel"],
            "ctrl_n_requested": eval_res["ctrl_n_requested"],
            "controls_passed": eval_res["controls_passed"],
            "integrity_passed": eval_res["integrity_passed"],
            "c3_triangle_cut_audit": eval_res["c3_triangle_cut_audit"],
            "holm_k2_summary": eval_res["holm_k2_summary"],
            "verdict": eval_res["verdict"],
            "passed": eval_res["passed"],
        },
        "eval_1bt_pub128_full": eval_res,
        "results_table_with_row0_rulehost": row0_table,
        "hol_1bt_suite_a_to_d": hol_suite,
        "q12_nonzero_margin_k2_inference": q12_k2,
        "q12_hol_mechanism_family": q12_hol_adj,
        "control_zero_event_clopper_pearson_1s95": ctrl_cp,
        "e1_signoff_ready": e1_ready,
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
) -> dict[str, Any]:
    """Execute one stage or the full fail-closed Q0 -> Q5 Wave-B pipeline."""
    _assert_mock_cpu_only(mock=mock, device=device)
    st = str(stage).strip().lower()
    if st not in WAVEB_CLI_STAGE_CHOICES:
        raise ValueError(f"Unsupported stage={stage!r}; expected one of {WAVEB_CLI_STAGE_CHOICES}")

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
    try:
        for sid in run_stages:
            if sid == "q0":
                stage_results["q0"] = run_stage_q0(
                    out_dir=out_dir, device=device, dtype_str=eff_dtype, mock=mock, q0_ckpt=q0_ckpt
                )
            elif sid == "q1":
                stage_results["q1"] = run_stage_q1(
                    out_dir=out_dir,
                    device=device,
                    dtype_str=dtype_str,
                    mock=mock,
                    attempt_build_causal_conv1d=attempt_build_causal_conv1d,
                    simulate_q1_parity_failure=simulate_q1_parity_failure,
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
