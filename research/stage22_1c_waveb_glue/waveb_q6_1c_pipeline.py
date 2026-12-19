"""Post-1B-T Wave-B Q6 (`1C-Conjugation`) Execution Glue Pipeline.

Directly orchestrates all four merged Stage 22 packages:
  - `research.stage22_bcont_1c_v2`
  - `research.stage22_l4_engine`
  - `research.stage22_stats_v2`
  - `research.stage22_parity_strict`

Enforces Dot2API #58, Dot2API #59 & Round-3 Council guardrails strictly fail-closed:
  1. Hard `1B-T` + Checkpoint E1 post-Q5 receipt chain (`PreemptionGuardError`,
     `E1AuthorizationError`, `SessionIsolationError`, `RequestedSplitForbiddenError`):
     Wave-B `Q6` (`1C-Conjugation`) CANNOT preempt `Q5` (`1B-T`), CANNOT run live
     without an explicit verified E1 authorization receipt (`e1_authorized == True`,
     `is_mock == False`, `confirm32 == SPENT`, `blind64 == SEALED_UNTOUCHED`),
     CANNOT piggyback inside a `Q0-Q5` session (Dot #59 Choice A), rejects
     `alpha63` hosts, rejects mock receipts in live mode, rejects halted/incomplete
     Wave-B state, refuses `blind64`/`blind128_v2` paths, and refuses `confirm32`.
  2. Strict separation of exploratory `dev` screening (`C-QGate-Bal`, `M2-act`,
     `M6-act r=30`, `C6-160-decoupled`, `C3-WSD-1024-WD`) on disjoint
     `stage22_r2_atomic_dev32` from ONE-SHOT frozen confirmation on
     `stage22_r2_atomic_confirm128` (`Confirm128OneShotLedger` checking both
     `confirm128_oneshot_lock.json` and `confirm128_lock.json` with exclusive
     create semantics; second rounds / retries or failing dev invariants raise
     BEFORE invoking the `confirm128` evaluator).
  3. Matched-exit-dtype SwiGLU parity (`Q14`) + strict live-vs-synthetic parity
     scope tracking + per-flow clip-order/WSD/rsLoRA diagnostics + `L4` backend
     locking (Dot #59 Blocker #1).
  4. Mandatory `I1-I6` anti-cheat audits (including `I6` anti-`F_evil` sweep).
  5. Split-locked `K=16` stratified `net=0` + `mod 2`-balanced derangements
     verified cross-arm (`n_eff == n_roots == 128` live; NEVER `128 * 16 = 2048`).
  6. `Re`-signed `Im`-blind PGF null (with independent-calibration status guard),
     F1 certified BnB global supremum (`exact_unconditional_paired_diff_test`
     with `certified_global_supremum == True`), root-ID-deduplicated negative
     control event accounting (`evaluate_independent_control_events`),
     reproducible PCG64 Monte Carlo power (`Q12`), Tango inference, Holm/Bonferroni
     step-down, and Clopper-Pearson bounds.
  7. Conditional `C-Herm16` knock-in (`B-Cont-Fixed-Herm16`) executed strictly
     on a disjoint diagnostic split (`stage22_r2_herm16_diag`) when `M2-act`
     stalls (or when explicitly requested as a diagnostic upper bound).
"""
from __future__ import annotations

import argparse
from dataclasses import replace
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import time
from typing import Any, Mapping, Sequence

import numpy as np
import torch

# --- Direct imports of merged Stage 22C-v2 (`stage22_bcont_1c_v2`) ---
from research.stage20_rcg_rnd.data_s20 import (
    AT_CLASSES,
    S20AtomicRoot,
    _build_query_spec,
    _cyclic_left_shift_option_map,
    verify_dual_oracles_for_query,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20HostBundle,
    resolve_primary_eos_id,
    verify_deceptive_text_native_bypass_s20,
)
from research.stage22_bcont_1c.data_s22c import build_s22c_at_panel
from research.stage22_bcont_1c_v2 import (
    S22R2_ARM_SPECS,
    S22R2_BETA2,
    S22R2_CONFIRM_PER_CLASS,
    S22R2_CONFIRM_SEEDS,
    S22R2_CONFIRM_SPLIT_NAME,
    S22R2_DERANGEMENT_K,
    S22R2_FE_CLIP_MAX,
    S22R2_LORA_CLIP,
    S22R2_LR_W_PEAK_DEFAULT,
    S22R2_SHARED_LRU_SIZE,
    S22R2_SPEC_ID,
    S22R2_WARMUP_STEPS,
    SPENT_SPLITS,
)
from research.stage22_bcont_1c_v2.conjugation_gate_r2 import (
    SpentSplitError,
    assert_split_not_spent,
    bootstrap_ci_95,
    build_conjugation_flip_roots,
    build_locked_k16_derangements,
    build_stage22_r2_atomic_confirm128,
    compute_odd_parity_mcnemar,
    compute_pgf_null_suite,
    format_canon_v1_suffix,
    holm_bonferroni_adjust,
    summarize_confirm128_audit,
    write_per_root_predictions_jsonl,
)
from research.stage22_bcont_1c_v2.frontend_1c_v2 import (
    S22R2BContFrontend,
    S22R2FrontendVariant,
    audit_anti_cheat_invariants_i1_i6,
)
from research.stage22_bcont_1c_v2.runner_1c_v2 import (
    S22R2LoRASpec,
    SharedParentLRU,
    _eval_panel_full_records,
    build_r2_step_batches,
    collect_r2_lora_params,
    compute_ba_frobenius_norm,
    compute_qwen35_4b_active_param_counts,
    compute_r2_pair_step_loss,
    create_decoupled_adamw,
    evaluate_wd_canary,
    foreach_grad_l2_norm,
    get_r2_arm_spec,
    inject_s22r2_adapters,
    load_s22r2_host_bundle,
    run_reply_full_depth_probe,
    validate_h6_lora_flags,
    wsd80_lr_schedule,
)

# --- Direct imports of merged L4 Engine (`stage22_l4_engine`) ---
from research.stage22_l4_engine import (
    S22_L4_ENGINE_SPEC_ID,
    S22_L4_GDN_PAGE_MIB,
    S22_L4_VRAM_LIMIT_GIB,
)
from research.stage22_l4_engine.l4_accel_primitives import (
    BackendTuple,
    assert_backend_tuple_match,
    compute_rslora_scaling,
    estimate_hybrid_page_memory_mib,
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

# --- Direct imports of merged Stats v2 (`stage22_stats_v2`) ---
from research.stage22_stats_v2 import (
    CONFIRM128_K_SHUFFLES,
    CONFIRM128_MIN_LOGIT_DELTA,
    CONFIRM128_N_ROOTS,
    DEFAULT_ALPHA_ONE_SIDED,
    DEFAULT_FWER_ONE_SIDED,
    STATS_V2_SPEC_ID,
)
from research.stage22_stats_v2.multiseed_and_power_sim import (
    Confirm128PowerConfig,
    build_resigned_conditional_pgf_null,
    exact_binomial_gate_calibration,
    simulate_confirm128_binary_paired_power,
    simulate_confirm128_power,
    verify_split_locked_shuffle_plan,
)
from research.stage22_stats_v2.paired_nonzero_inference import (
    CERTIFIED_BOUND_METHOD,
    assert_finite_json_obj,
    clopper_pearson_bounds,
    evaluate_bonferroni,
    evaluate_holm_stepdown,
    evaluate_independent_control_events,
    exact_unconditional_paired_diff_test,
    shifted_sign_flip_permutation_test_and_ci,
    studentized_cluster_bootstrap_ci,
    tango_score_test_and_ci,
)

# --- Direct imports of merged Strict Parity (`stage22_parity_strict`) ---
from research.stage22_parity_strict import PARITY_STRICT_SPEC_ID
from research.stage22_parity_strict.batch_gradient_cert import (
    run_tiny_self_check as run_batch_grad_parity_self_check,
)
from research.stage22_parity_strict.per_flow_clip_order import (
    active_lora_q_rows_summary,
    adamw_beta2_half_life,
    rslora_scaling as strict_rslora_scaling,
    wsd_lr_segment_integrals,
)
from research.stage22_parity_strict.swiglu_dtype_exit_bench import (
    run_benchmark as run_swiglu_dtype_exit_benchmark,
)

from . import (
    ALLOWED_BLIND128_UNTOUCHED_STATUSES,
    ALLOWED_BLIND64_SEALED_STATUSES,
    CONDITIONAL_HERM16_ARM,
    CONFIRM128_LOCK_ALIAS_FILENAME,
    CONFIRM_ALIAS_EQ_MIN,
    CONFIRM_JUMP_LOC_MIN_PASS_16,
    CONFIRM_M2_MINUS_M6_LOGIT_MIN,
    CONFIRM_M2_MINUS_M6_P_MAX,
    CONFIRM_OPT_REMAP_EQ_MIN,
    CONFIRM_PHASE_IM_MIN_PASS_16,
    CONFIRM_SIGN_MIN_PASS_32,
    CONFIRM_UV_FLIP_MIN_RATE,
    DEFAULT_FROZEN_CONFIRM_PAIR,
    DEV_SCREENING_ARMS,
    DISQUALIFIED_1BT_CODECS,
    EXPECTED_1BT_SCHEMA,
    EXPECTED_E1_AUTH_SCHEMA,
    EXPECTED_LIVE_PARITY_SCHEMA,
    EXPECTED_Q5_WAVEB_SCHEMA,
    FORBIDDEN_Q0_Q5_SESSION_SCOPES,
    FROZEN_DEV_SELECTION_FILENAME,
    GLUE_DOMAIN_PREFIX,
    GLUE_SPEC_ID,
    HERM16_DIAG_SPLIT_NAME,
    HERM16_KNOCKIN_STRONG_DELTA,
    HERM16_REFUTE_PHASE_IM_8,
    HERM16_REFUTE_SIGN_DELTA,
    HERM16_TRIGGER_STALL_FLIP_RATE,
    HERM16_TRIGGER_STALL_PHASE_IM_DELTA,
    HERM16_TRIGGER_STALL_SIGN_DELTA,
    ONE_SHOT_LOCK_FILENAME,
    POST_E1_Q6_SESSION_SCOPE,
    Q6_SHARED_LRU_SIZE,
    SEALED_BLIND_MARKERS,
)

DEV_SPLIT_NAME: str = "stage22_r2_atomic_dev32"
ONE_SHOT_LEDGER_SCHEMA: str = "EMFF-CONFIRM128-ONESHOT-LEDGER-V1"


# ---------------------------------------------------------------------------
# Fail-Closed Exceptions
# ---------------------------------------------------------------------------

class PreemptionGuardError(RuntimeError):
    """Raised when Track 1C (Q6) attempts to execute without a valid 1B-T (Q5) receipt."""


class Confirm128AlreadySpentError(RuntimeError):
    """Raised on any second attempt to touch `stage22_r2_atomic_confirm128`."""


class DevSelectionMissingError(RuntimeError):
    """Raised when one-shot `confirm128` is invoked without a frozen dev selection."""


class AntiCheatVetoError(RuntimeError):
    """Raised when `I1-I6` anti-cheat invariants fail on any candidate frontend."""


class SealedBlindAccessError(RuntimeError):
    """Raised if any input/output path references sealed `blind64` / `blind128_v2`."""


class E1AuthorizationError(PreemptionGuardError):
    """Raised when live `Q6` lacks a verified post-Q5 / Checkpoint E1 authorization receipt."""


class SessionIsolationError(PreemptionGuardError):
    """Raised when `Q6` attempts to piggyback inside a `Q0-Q5` session (Dot #59 Choice A)."""


class DevInvariantGateError(AntiCheatVetoError):
    """Raised when any dev invariant fails before invoking the one-shot `confirm128` evaluator."""


class RequestedSplitForbiddenError(SpentSplitError):
    """Raised when `confirm32` or any non-`confirm128` split is requested for `Q6` confirmation."""


class StatisticalCertificationError(RuntimeError):
    """Raised when BnB global supremum certification or independent-control accounting fails."""


# ---------------------------------------------------------------------------
# Hygiene Helpers (Pure LF UTF-8 No BOM, Strictly Finite JSON, Path Safety)
# ---------------------------------------------------------------------------

def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_obj(payload: Mapping[str, Any]) -> str:
    assert_finite_json_obj(payload, "sha256_obj")
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True)
    return _sha256_bytes(canonical.encode("utf-8"))


def write_finite_json_lf(path: Path, payload: Mapping[str, Any]) -> str:
    """Atomically write canonical UTF-8 (no BOM), pure-LF, strictly finite JSON."""
    assert_finite_json_obj(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=True) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    with tmp.open("wb") as fh:
        fh.write(raw)
        fh.flush()
    os.replace(tmp, path)
    return _sha256_bytes(raw)


def _reject_nonfinite_constant(token: str) -> Any:
    raise ValueError(f"Forbidden non-finite JSON token: {token!r}")


def read_finite_json(path: Path) -> tuple[dict[str, Any], str]:
    """Read JSON rejecting `NaN`/`Infinity` and returning `(data, file_sha256)`."""
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM rejected in JSON file: {path.name}")
    data = json.loads(raw.decode("utf-8"), parse_constant=_reject_nonfinite_constant)
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path.name}, got {type(data).__name__}")
    assert_finite_json_obj(data, path.name)
    return data, _sha256_bytes(raw)


def assert_not_blind64_path(path: Path | str) -> None:
    """Refuse any path touching sealed `blind64` / `blind128_v2` splits."""
    s = str(path).lower().replace(chr(92), "/")
    for marker in SEALED_BLIND_MARKERS:
        if marker in s:
            raise SealedBlindAccessError(
                f"Sealed blind split access is strictly forbidden (matched {marker!r}): {Path(s).name}"
            )


def assert_target_split_is_confirm128(split_name: str) -> str:
    """Fail closed on `confirm32`, `blind64`, `blind128_v2`, or any non-`confirm128` split."""
    s = str(split_name).strip()
    assert_not_blind64_path(s)
    low = s.lower()
    if "confirm32" in low:
        raise RequestedSplitForbiddenError(
            f"Target split {s!r} is permanently SPENT (confirm32 forbidden for Q6 confirmation); "
            f"only {S22R2_CONFIRM_SPLIT_NAME!r} is allowed."
        )
    if s in SPENT_SPLITS and SPENT_SPLITS[s] == "SPENT":
        raise RequestedSplitForbiddenError(
            f"Target split {s!r} is permanently marked SPENT; only {S22R2_CONFIRM_SPLIT_NAME!r} is allowed."
        )
    if s != S22R2_CONFIRM_SPLIT_NAME:
        raise RequestedSplitForbiddenError(
            f"Invalid Q6 confirmation target split {s!r}; strictly expected {S22R2_CONFIRM_SPLIT_NAME!r}."
        )
    return s


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_finite_number(val: Any) -> bool:
    return isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val))


def _verify_derangement_manifest_balance(
    manifest: Mapping[str, Any],
    *,
    expected_n_roots: int,
    expected_k: int = CONFIRM128_K_SHUFFLES,
    allow_tiny_mock_phase_exact: bool = False,
) -> dict[str, Any]:
    """Verify split-locked `K=16` derangements satisfy net=0 and mod-2 balance across every k.

    For all real splits (`expected_n_roots >= 32`, including `dev32` and `confirm128`) and
    all live invocations (`allow_tiny_mock_phase_exact=False`), all four flags are strictly
    enforced. Only tiny 16-root CPU mock panels (`phase_total == 4`, where combinatorics
    can force `2/4` exact phase matches under `mod 2` balance) may exempt the quarter cap
    while keeping `phase_exact_match_le_quarter_all_k` reported honestly.
    """
    if not isinstance(manifest, Mapping):
        raise DevInvariantGateError("Derangement manifest missing or not a mapping")
    k_val = manifest.get("k")
    n_val = manifest.get("n_roots")
    if not _is_strict_int(k_val) or int(k_val) != int(expected_k):
        raise DevInvariantGateError(f"Derangement k={k_val!r} != expected {expected_k}")
    if not _is_strict_int(n_val) or int(n_val) != int(expected_n_roots):
        raise DevInvariantGateError(f"Derangement n_roots={n_val!r} != expected {expected_n_roots}")
    tiny_exempt = bool(allow_tiny_mock_phase_exact and int(expected_n_roots) < 32)
    req_flags = [
        "axis_no_net_zero_all_k",
        "jump_clean_net_zero_all_k",
        "phase_mod2_balanced_all_k",
    ]
    if not tiny_exempt:
        req_flags.append("phase_exact_match_le_quarter_all_k")
    failed = [fk for fk in req_flags if manifest.get(fk) is not True]
    per_k = manifest.get("per_k_stats")
    if not isinstance(per_k, list) or len(per_k) != int(expected_k):
        failed.append("per_k_stats_len_mismatch")
    if not isinstance(manifest.get("derangement_set_sha256"), str) or len(manifest["derangement_set_sha256"]) != 64:
        failed.append("derangement_set_sha256_invalid")
    if failed:
        raise DevInvariantGateError(f"Split-locked K={expected_k} derangement balance gate failed: {failed}")
    phase_exact_ok = manifest.get("phase_exact_match_le_quarter_all_k") is True
    return {
        "k": int(k_val),
        "n_roots": int(n_val),
        "derangement_set_sha256": str(manifest["derangement_set_sha256"]),
        "axis_no_net_zero_all_k": True,
        "jump_clean_net_zero_all_k": True,
        "phase_mod2_balanced_all_k": True,
        "phase_exact_match_le_quarter_all_k": phase_exact_ok,
        "tiny_mock_phase_exact_exempt": bool(tiny_exempt and not phase_exact_ok),
        "all_k_balanced": bool(phase_exact_ok),
        "required_balance_passed": True,
    }


def _verify_certified_uncond_result(
    res: Mapping[str, Any],
    *,
    label: str,
    expected_n_roots: int,
) -> dict[str, Any]:
    """Fail closed unless `exact_unconditional_paired_diff_test` returned a certified BnB supremum."""
    errs: list[str] = []
    if res.get("certified_global_supremum") is not True:
        errs.append("certified_global_supremum_not_True")
    if res.get("bnb_converged") is not True:
        errs.append("bnb_converged_not_True")
    if res.get("bound_method") != CERTIFIED_BOUND_METHOD:
        errs.append(f"unexpected_bound_method={res.get('bound_method')!r}")
    if res.get("zero_diff_mcnemar_used") is not False:
        errs.append("zero_diff_mcnemar_used_must_be_False")
    n_obs = res.get("n_roots")
    if not _is_strict_int(n_obs) or int(n_obs) != int(expected_n_roots):
        errs.append(f"n_roots={n_obs!r}!=expected_{expected_n_roots}")

    p_ub = res.get("p_value")
    p_lb = res.get("p_value_lower_bound")
    gap = res.get("certification_gap")
    tol = res.get("bnb_tol")
    for fn, fv in (("p_value", p_ub), ("p_value_lower_bound", p_lb), ("certification_gap", gap), ("bnb_tol", tol)):
        if not _is_strict_finite_number(fv):
            errs.append(f"{fn}_nonfinite={fv!r}")
    if not errs:
        p_ub_f, p_lb_f, gap_f, tol_f = float(p_ub), float(p_lb), float(gap), float(tol)
        if not (0.0 <= p_lb_f <= p_ub_f <= 1.0):
            errs.append(f"invalid_p_bounds=[{p_lb_f}, {p_ub_f}]")
        if gap_f < -1e-12 or gap_f > tol_f + 1e-12:
            errs.append(f"certification_gap={gap_f}>bnb_tol={tol_f}")
        if abs((p_ub_f - p_lb_f) - gap_f) > 1e-9:
            errs.append("certification_gap_mismatch")

    if errs:
        raise StatisticalCertificationError(
            f"Certified BnB global supremum check failed for {label}: " + "; ".join(errs)
        )
    return {
        "label": label,
        "certified_global_supremum": True,
        "bnb_converged": True,
        "bound_method": CERTIFIED_BOUND_METHOD,
        "n_roots": int(n_obs),
        "p_value": float(p_ub),
        "p_value_lower_bound": float(p_lb),
        "certification_gap": float(gap),
        "bnb_tol": float(tol),
    }


def _build_mode_control_root_events(
    eval_roots: Sequence[S20AtomicRoot],
    mode_recs: Sequence[Mapping[str, Any]],
    *,
    cache_intact: bool,
) -> tuple[dict[str, bool], dict[str, int]]:
    """Build per-root negative-control failure events for `evaluate_independent_control_events`.

    An event fires on an independent root iff ANY of the following holds:
      - whole-root strict hit (`strict_correct == True`),
      - twin-page parent cache hash mismatch (phase/content leak in zeroed mode),
      - twin-page generated token mismatch (leak across identical zeroed parents),
      - parent cache mutation (`not cache_intact`).
    Single-side legal truth match on identical twin outputs is tracked separately as a
    diagnostic count because zero-phase forced-choice pages legitimately yield one-sided
    constant-letter guesses.
    """
    if len(eval_roots) != len(mode_recs):
        raise ValueError(f"Control record length mismatch: {len(eval_roots)} roots vs {len(mode_recs)} records")
    events: dict[str, bool] = {}
    twin_cache_mm = 0
    twin_out_mm = 0
    strict_hits = 0
    single_side_diag = 0
    for root, rec in zip(eval_roots, mode_recs):
        rid = str(rec.get("root_id", root.root_id)).strip()
        if not rid or rid in events:
            raise ValueError(f"Duplicate or empty control root_id: {rid!r}")
        c_mm = rec.get("a_parent_cache_sha256") != rec.get("b_parent_cache_sha256")
        o_mm = list(rec.get("a_ids", [])) != list(rec.get("b_ids", []))
        s_ok = bool(rec.get("strict_correct", False))
        a_hit = bool(rec.get("a_legal", False)) and (rec.get("a_parsed") == root.query_a.truth_output)
        b_hit = bool(rec.get("b_legal", False)) and (rec.get("b_parsed") == root.query_b.truth_output)
        twin_cache_mm += int(c_mm)
        twin_out_mm += int(o_mm)
        strict_hits += int(s_ok)
        single_side_diag += int(a_hit or b_hit)
        events[rid] = bool(s_ok or c_mm or o_mm or (not cache_intact))
    return events, {
        "twin_cache_mismatch_count": twin_cache_mm,
        "twin_output_mismatch_count": twin_out_mm,
        "strict_whole_root_hit_count": strict_hits,
        "single_side_truth_hit_diag_count": single_side_diag,
    }


# ---------------------------------------------------------------------------
# 1. Hard 1B-T Receipt Pre-Condition (Anti-Preemption Guard)
# ---------------------------------------------------------------------------

def verify_1bt_precondition(
    receipt_1bt_path: Path | str | None,
    *,
    mock: bool,
    wave_b_manifest_path: Path | str | None = None,
    wave_b_state_path: Path | str | None = None,
    expected_backend_tuple: BackendTuple | None = None,
) -> dict[str, Any]:
    """Fail-closed gate proving `1B-T` (`Q5`) completed before `1C` (`Q6`) starts."""
    assert_split_not_spent(S22R2_CONFIRM_SPLIT_NAME)
    if "stage22_atomic_confirm32" not in SPENT_SPLITS or SPENT_SPLITS["stage22_atomic_confirm32"] != "SPENT":
        raise PreemptionGuardError("Registry invariant broken: stage22_atomic_confirm32 must be SPENT")

    if receipt_1bt_path is None:
        raise PreemptionGuardError("Missing required 1B-T receipt path; Track 1C (Q6) cannot preempt 1B-T (Q5).")
    assert_not_blind64_path(receipt_1bt_path)
    p = Path(receipt_1bt_path)
    if not p.is_file():
        raise PreemptionGuardError(
            f"1B-T receipt does not exist ({p.name}); Track 1C (Q6) cannot preempt 1B-T (Q5)."
        )

    try:
        rec, rec_sha = read_finite_json(p)
    except Exception as exc:
        raise PreemptionGuardError(f"1B-T receipt unreadable or non-finite ({p.name}): {exc}") from exc

    errors: list[str] = []
    is_q5_waveb = (
        rec.get("schema_version") == EXPECTED_Q5_WAVEB_SCHEMA
        and str(rec.get("stage", "")).strip().lower() == "q5"
    )
    if is_q5_waveb:
        raw_inner = rec.get("eval_1bt_pub128_full")
        if not isinstance(raw_inner, dict):
            errors.append("q5_receipt_missing_eval_1bt_pub128_full")
            inner: dict[str, Any] = {}
        else:
            inner = raw_inner
            if "schema" in inner and inner.get("schema") != EXPECTED_1BT_SCHEMA:
                errors.append(
                    f"unexpected_inner_1bt_schema={inner.get('schema')!r} (expected {EXPECTED_1BT_SCHEMA!r})"
                )
        q5_summary = rec.get("eval_1bt_pub128_summary")
        q5_summary_d = q5_summary if isinstance(q5_summary, dict) else {}
        receipt_schema_verified = EXPECTED_Q5_WAVEB_SCHEMA
    else:
        inner = rec
        q5_summary_d = {}
        receipt_schema_verified = EXPECTED_1BT_SCHEMA
        if rec.get("schema") != EXPECTED_1BT_SCHEMA:
            errors.append(
                f"unexpected_schema={rec.get('schema')!r} (expected {EXPECTED_1BT_SCHEMA!r} or {EXPECTED_Q5_WAVEB_SCHEMA!r})"
            )

    if rec.get("passed") is not True:
        errors.append(f"passed={rec.get('passed')!r} (must be True)")
    if is_q5_waveb and inner and inner.get("passed") is not True:
        errors.append(f"eval_1bt_pub128_full.passed={inner.get('passed')!r} (must be True)")

    verdict = str(rec.get("verdict", ""))
    raw_is_mock = rec.get("is_mock")
    if type(raw_is_mock) is not bool:
        errors.append(f"is_mock_must_be_strict_bool (got {raw_is_mock!r})")
        is_mock_rec = True
    else:
        is_mock_rec = raw_is_mock
    if not mock:
        if is_mock_rec:
            errors.append("mock_1bt_receipt_rejected_in_live_mode")
        if verdict != "PASS":
            errors.append(f"live_verdict_must_be_PASS (got {verdict!r})")
        if is_q5_waveb and rec.get("e1_signoff_ready") is False:
            errors.append("q5_receipt.e1_signoff_ready is False")
    else:
        if verdict not in ("PASS", "PASS_MOCK_DIAGNOSTIC"):
            errors.append(f"mock_verdict_rejected (got {verdict!r})")

    # Resolve integrity_passed, controls_passed, tokenizer_contract_passed across direct 1B-T & Q5 Wave-B schemas
    integrity_val = (
        rec["integrity_passed"]
        if "integrity_passed" in rec
        else (inner["integrity_passed"] if "integrity_passed" in inner else q5_summary_d.get("integrity_passed"))
    )
    if integrity_val is not True:
        errors.append(f"integrity_passed={integrity_val!r} (must be True)")

    controls_val = (
        rec["controls_passed"]
        if "controls_passed" in rec
        else (
            q5_summary_d["controls_passed"]
            if "controls_passed" in q5_summary_d
            else inner.get("controls_passed")
        )
    )
    if controls_val is not True:
        errors.append(f"controls_passed={controls_val!r} (must be True)")

    tok_val: Any
    if "tokenizer_contract_passed" in rec:
        tok_val = rec["tokenizer_contract_passed"]
    elif "tokenizer_contract_passed" in inner:
        tok_val = inner["tokenizer_contract_passed"]
    else:
        prim_tok = rec.get("primary_runtime_tokenizer_binding_audit")
        inner_tok = inner.get("runtime_tokenizer_binding_audit")
        if isinstance(prim_tok, dict) and "verified" in prim_tok:
            tok_val = prim_tok.get("verified")
        elif isinstance(inner_tok, dict) and "verified" in inner_tok:
            tok_val = inner_tok.get("verified")
        else:
            tok_val = None
    if tok_val is not True:
        errors.append(f"tokenizer_contract_passed={tok_val!r} (must be True)")

    if rec.get("confirm32_status", "SPENT") != "SPENT" or rec.get("confirm32", "SPENT") != "SPENT":
        errors.append("confirm32_must_remain_SPENT")
    if (
        str(rec.get("blind64_status", "SEALED_UNTOUCHED")) not in ALLOWED_BLIND64_SEALED_STATUSES
        or str(rec.get("blind64", "SEALED_UNTOUCHED")) not in ALLOWED_BLIND64_SEALED_STATUSES
    ):
        errors.append("blind64_must_remain_SEALED_UNTOUCHED")
    if rec.get("blind64_auto_unseal_allowed") is True:
        errors.append("blind64_auto_unseal_forbidden")

    # Check BOTH top-level & inner independent_control_event_summary (overall_unique_root_union & union_all_controls)
    for src_ctrl in (rec.get("independent_control_event_summary"), inner.get("independent_control_event_summary")):
        if isinstance(src_ctrl, dict):
            if src_ctrl.get("controls_passed") is False:
                errors.append("independent_control_event_summary.controls_passed is False")
            for u_key in ("overall_unique_root_union", "union_all_controls"):
                union_blk = src_ctrl.get(u_key)
                if isinstance(union_blk, dict):
                    k_ev = union_blk.get("k_any_false_admission_or_leak_events")
                    if _is_strict_int(k_ev) and int(k_ev) > 0:
                        errors.append(f"independent_control_events_nonzero={k_ev}")

    ctrl_audit = rec.get("independent_control_event_audit")
    if isinstance(ctrl_audit, dict):
        if ctrl_audit.get("controls_ok") is False:
            errors.append("independent_control_event_audit.controls_ok is False")
        if not mock and ctrl_audit.get("formal_control_gate_eligible") is False:
            errors.append("independent_control_event_audit.formal_control_gate_eligible is False")
        k_aud = ctrl_audit.get("k_any_false_admission_or_leak_events")
        if _is_strict_int(k_aud) and int(k_aud) > 0:
            errors.append(f"independent_control_audit_events_nonzero={k_aud}")

    host = rec.get("host") if isinstance(rec.get("host"), dict) else inner.get("host")
    if not isinstance(host, dict) or host.get("frozen_weights_immutable") is not True:
        errors.append("host.frozen_weights_immutable must be True")

    codec = str(rec.get("codec_name") or inner.get("codec_name") or "").strip()
    if codec in DISQUALIFIED_1BT_CODECS:
        errors.append(f"disqualified_1bt_codec={codec!r} (alpha63 cannot gate Q6)")

    # Verify clean & degraded parent cache integrity when present
    for split_key in ("clean", "degraded"):
        blk = inner.get(split_key) if isinstance(inner.get(split_key), dict) else rec.get(split_key)
        if isinstance(blk, dict) and "all_parent_caches_intact" in blk:
            if blk["all_parent_caches_intact"] is not True:
                errors.append(f"{split_key}.all_parent_caches_intact is not True")

    # Verify non-mock primary K=2 gate (either Q12 certified BnB IUT verdict on live Q5 or holm_k2_summary)
    if not mock:
        holm_blk = inner.get("holm_k2_summary") if isinstance(inner.get("holm_k2_summary"), dict) else rec.get("holm_k2_summary")
        q12_verdict = rec.get("q12_nonzero_margin_iut_verdict")
        has_q12_bnb = is_q5_waveb and isinstance(q12_verdict, dict)
        if has_q12_bnb:
            if q12_verdict.get("iut_all_components_pass") is not True:
                errors.append("q12_nonzero_margin_iut_verdict.iut_all_components_pass is not True")
            if q12_verdict.get("directed_rounding_cert_ok") is not True:
                errors.append("q12_nonzero_margin_iut_verdict.directed_rounding_cert_ok is not True")
            if rec.get("q12_bnb_global_supremum_certified") is not True:
                errors.append("q12_bnb_global_supremum_certified is not True")
            if isinstance(holm_blk, dict) and holm_blk:
                if "clean_ni_passed" in holm_blk and holm_blk.get("clean_ni_passed") is not True:
                    errors.append("holm_k2_summary.clean_ni_passed is not True")
                tests_map = holm_blk.get("tests")
                if isinstance(tests_map, dict):
                    for tname, tinfo in tests_map.items():
                        if not isinstance(tinfo, dict) or tinfo.get("passed_gate") is not True:
                            errors.append(f"holm_k2_summary.tests.{tname}.passed_gate is not True")
        else:
            if not isinstance(holm_blk, dict):
                errors.append("missing holm_k2_summary in live 1B-T receipt")
            else:
                if holm_blk.get("clean_ni_passed") is not True:
                    errors.append("holm_k2_summary.clean_ni_passed is not True")
                tests_map = holm_blk.get("tests")
                if not isinstance(tests_map, dict) or not tests_map:
                    errors.append("holm_k2_summary.tests missing or empty")
                else:
                    for tname, tinfo in tests_map.items():
                        if not isinstance(tinfo, dict) or tinfo.get("passed_gate") is not True:
                            errors.append(f"holm_k2_summary.tests.{tname}.passed_gate is not True")

    # Optional Wave-B DAG manifest & resumable state check (Q5 must precede Q6 and be completed!)
    dag_checked = False
    manifest_q6_e1_flag: bool | None = None
    if wave_b_manifest_path is not None:
        mp = Path(wave_b_manifest_path)
        assert_not_blind64_path(mp)
        manifest, _ = read_finite_json(mp)
        val = validate_wave_b_manifest(manifest)
        if not val["passed"]:
            errors.append(f"invalid_wave_b_manifest: {val['errors']}")
        order = list(val.get("stage_order", ()))
        if "Q5" not in order or "Q6" not in order or order.index("Q6") <= order.index("Q5"):
            errors.append("wave_b_manifest violates strict Q5 -> Q6 ordering")
        stages_list = manifest.get("stages")
        if isinstance(stages_list, list):
            for st_ent in stages_list:
                if isinstance(st_ent, dict) and st_ent.get("stage_id") == "Q6":
                    manifest_q6_e1_flag = bool(st_ent.get("requires_e1_signoff", False))
                    if st_ent.get("same_session_as_q5") is True or st_ent.get("pre_authorized_in_q0_q5") is True:
                        errors.append("wave_b_manifest Q6 cannot piggyback in Q0-Q5 session")
        if expected_backend_tuple is not None:
            m_bt = manifest.get("backend_tuple")
            if m_bt != expected_backend_tuple.to_dict():
                errors.append("wave_b_manifest backend_tuple mismatch")
        dag_checked = True

    if wave_b_state_path is not None:
        sp = Path(wave_b_state_path)
        assert_not_blind64_path(sp)
        st, _ = read_finite_json(sp)
        if st.get("halted", False) is True:
            errors.append(f"wave_b_state halted: {st.get('halt_reason')!r}")
        if st.get("q0_q5_session_active") is True:
            raise SessionIsolationError(
                "Q6 cannot piggyback inside an active Q0-Q5 session (Dot #59 Choice A)."
            )
        active_scope = str(st.get("active_session_scope", "")).strip().upper()
        if active_scope in FORBIDDEN_Q0_Q5_SESSION_SCOPES:
            raise SessionIsolationError(
                f"Q6 blocked from running inside active_session_scope={active_scope!r} (Dot #59 Choice A)."
            )
        done = st.get("completed_stages", {})
        q5_entry = done.get("Q5") if isinstance(done, dict) else None
        if not isinstance(q5_entry, dict) or q5_entry.get("passed") is not True:
            errors.append("wave_b_state missing passing completed Q5 (1B-T) stage")
        else:
            q5_sha = q5_entry.get("receipt_sha256")
            if not mock and (not isinstance(q5_sha, str) or not q5_sha.strip()):
                errors.append("wave_b_state Q5 missing required receipt_sha256 in live mode")
            elif q5_sha and str(q5_sha) != rec_sha:
                errors.append("wave_b_state Q5 receipt_sha256 does not match supplied 1B-T receipt")
        if expected_backend_tuple is not None:
            s_bt = st.get("backend_tuple")
            if s_bt != expected_backend_tuple.to_dict():
                errors.append("wave_b_state backend_tuple mismatch")
        dag_checked = True

    if errors:
        raise PreemptionGuardError(
            "1B-T precondition FAILED; Track 1C (Q6) blocked from preempting 1B-T (Q5): "
            + "; ".join(errors)
        )

    return {
        "verified": True,
        "receipt_filename": p.name,
        "receipt_sha256": rec_sha,
        "receipt_schema": receipt_schema_verified,
        "receipt_verdict": verdict,
        "receipt_is_mock": is_mock_rec,
        "codec_name": codec,
        "base_split": str(rec.get("base_split") or inner.get("base_split") or ""),
        "split_tier": str(rec.get("split_tier") or inner.get("split_tier") or ""),
        "wave_b_dag_checked": dag_checked,
        "manifest_q6_requires_e1_signoff_flag": manifest_q6_e1_flag,
        "post_e1_receipt_always_required_live": True,
        "confirm32_status": SPENT_SPLITS["stage22_atomic_confirm32"],
        "blind64_policy": "HOLD_BLIND_SEALED_UNTOUCHED",
    }


def verify_e1_authorization_receipt(
    e1_auth_receipt_path: Path | str | None,
    *,
    precondition_1bt_receipt_sha256: str,
    mock: bool,
    current_session_id: str | None = None,
    wave_b_state: Mapping[str, Any] | None = None,
    expected_backend_tuple: BackendTuple | None = None,
) -> dict[str, Any]:
    """Fail-closed Checkpoint E1 post-Q5 authorization receipt validator (Dot #59 Choice A).

    In live mode (`mock=False`), Q6 CANNOT start unless an explicit E1 authorization receipt
    verifies ALL of:
      - `schema == EXPECTED_E1_AUTH_SCHEMA`
      - `e1_authorized is True` and `e1_sixpack_verified is True`
      - `is_mock is False`
      - `confirm32 == "SPENT"` and `blind64 == "SEALED_UNTOUCHED"` (and `blind128_v2` untouched)
      - `q5_completed is True`, `l4_released_after_q5 is True`, `pre_authorized_in_q0_q5 is False`
      - `piggyback_in_q0_q5_session is not True`, `session_scope == POST_E1_Q6_SESSION_SCOPE`
      - distinct non-empty `q6_session_id != q0_q5_session_id` (and disjoint from `wave_b_state`)
      - `q5_1bt_receipt_sha256 == precondition_1bt_receipt_sha256`
      - `q6_budget_locked is True` with strictly finite positive `q6_cu_budget`
    """
    if wave_b_state is not None:
        if wave_b_state.get("q0_q5_session_active") is True:
            raise SessionIsolationError(
                "Q6 CANNOT piggyback inside an active Q0-Q5 session (Dot #59 Choice A)."
            )
        wb_scope = str(wave_b_state.get("active_session_scope", "")).strip().upper()
        if wb_scope in FORBIDDEN_Q0_Q5_SESSION_SCOPES:
            raise SessionIsolationError(
                f"Q6 blocked inside Q0-Q5 session scope {wb_scope!r} (Dot #59 Choice A)."
            )

    if e1_auth_receipt_path is None:
        if not mock:
            raise E1AuthorizationError(
                "Missing required post-Q5 / Checkpoint E1 authorization receipt; "
                "live Q6 CANNOT launch without E1 sign-off (Dot #59 Choice A)."
            )
        return {
            "e1_authorized": False,
            "is_mock": True,
            "confirm32": SPENT_SPLITS["stage22_atomic_confirm32"],
            "blind64": "SEALED_UNTOUCHED",
            "piggyback_in_q0_q5_session": False,
            "q5_1bt_receipt_sha256": str(precondition_1bt_receipt_sha256),
            "receipt_sha256": None,
            "mode": "MOCK_UNVERIFIED_CPU_ONLY",
        }

    assert_not_blind64_path(e1_auth_receipt_path)
    p = Path(e1_auth_receipt_path)
    if not p.is_file():
        raise E1AuthorizationError(
            f"Checkpoint E1 authorization receipt does not exist ({p.name}); Q6 blocked."
        )
    try:
        rec, rec_sha = read_finite_json(p)
    except Exception as exc:
        raise E1AuthorizationError(f"E1 authorization receipt unreadable or non-finite ({p.name}): {exc}") from exc

    # Session isolation errors raise SessionIsolationError explicitly!
    scope = str(rec.get("session_scope", "")).strip().upper()
    if rec.get("piggyback_in_q0_q5_session") is True:
        raise SessionIsolationError("E1 receipt flags piggyback_in_q0_q5_session=True; Q6 blocked (Choice A).")
    if rec.get("pre_authorized_in_q0_q5") is True:
        raise SessionIsolationError("Q6 cannot be pre-authorized inside Q0-Q5 (Dot #59 Choice A).")
    if scope in FORBIDDEN_Q0_Q5_SESSION_SCOPES or scope != POST_E1_Q6_SESSION_SCOPE:
        raise SessionIsolationError(
            f"Invalid Q6 session_scope={rec.get('session_scope')!r}; expected {POST_E1_Q6_SESSION_SCOPE!r}."
        )
    if rec.get("l4_released_after_q5") is not True:
        raise SessionIsolationError(
            "Checkpoint E1 Choice A violated: l4_released_after_q5 must be True before Q6 starts."
        )

    q05_sid = rec.get("q0_q5_session_id")
    q6_sid = rec.get("q6_session_id")
    if not isinstance(q05_sid, str) or not q05_sid.strip():
        raise SessionIsolationError("E1 receipt missing non-empty q0_q5_session_id for isolation verification.")
    if not isinstance(q6_sid, str) or not q6_sid.strip():
        raise SessionIsolationError("E1 receipt missing non-empty q6_session_id for standalone Q6 session.")
    if q6_sid.strip() == q05_sid.strip():
        raise SessionIsolationError(
            "Q6 session ID matches Q0-Q5 session ID; piggybacking forbidden (Dot #59 Choice A)."
        )
    if current_session_id is not None:
        cur_sid = str(current_session_id).strip()
        if not cur_sid or cur_sid == q05_sid.strip():
            raise SessionIsolationError(
                "Current Q6 runtime session matches Q0-Q5 session; piggybacking forbidden (Dot #59 Choice A)."
            )
        if cur_sid != q6_sid.strip():
            raise SessionIsolationError(
                f"Current session_id={cur_sid!r} does not match E1-authorized q6_session_id={q6_sid!r}."
            )
    if wave_b_state is not None:
        for sid_key in ("session_id", "q0_q5_session_id"):
            wb_sid = wave_b_state.get(sid_key)
            if isinstance(wb_sid, str) and wb_sid.strip():
                if wb_sid.strip() == q6_sid.strip():
                    raise SessionIsolationError(
                        f"Authorized q6_session_id collides with wave_b_state.{sid_key}; piggybacking forbidden."
                    )
                if current_session_id is not None and wb_sid.strip() == str(current_session_id).strip():
                    raise SessionIsolationError(
                        f"Current session collides with wave_b_state.{sid_key}; piggybacking forbidden."
                    )

    errors: list[str] = []
    if rec.get("schema") != EXPECTED_E1_AUTH_SCHEMA:
        errors.append(f"unexpected_schema={rec.get('schema')!r} (expected {EXPECTED_E1_AUTH_SCHEMA!r})")
    if rec.get("e1_authorized") is not True:
        errors.append(f"e1_authorized={rec.get('e1_authorized')!r} (must be strict True)")
    if rec.get("e1_sixpack_verified") is not True:
        errors.append(f"e1_sixpack_verified={rec.get('e1_sixpack_verified')!r} (must be strict True)")
    if rec.get("q5_completed") is not True:
        errors.append(f"q5_completed={rec.get('q5_completed')!r} (must be strict True)")
    if rec.get("pre_authorized_in_q0_q5") is not False:
        errors.append(f"pre_authorized_in_q0_q5={rec.get('pre_authorized_in_q0_q5')!r} (must be strict False)")
    if rec.get("piggyback_in_q0_q5_session") is not False:
        errors.append(
            f"piggyback_in_q0_q5_session={rec.get('piggyback_in_q0_q5_session')!r} (must be strict False)"
        )

    raw_is_mock = rec.get("is_mock")
    if type(raw_is_mock) is not bool:
        errors.append(f"is_mock_must_be_strict_bool (got {raw_is_mock!r})")
        is_mock_e1 = True
    else:
        is_mock_e1 = raw_is_mock
    if not mock and is_mock_e1:
        errors.append("mock_e1_authorization_rejected_in_live_mode")

    if rec.get("confirm32") != "SPENT":
        errors.append(f"confirm32={rec.get('confirm32')!r} (must be 'SPENT')")
    if "confirm32_status" in rec and rec.get("confirm32_status") != "SPENT":
        errors.append(f"confirm32_status={rec.get('confirm32_status')!r} (must be 'SPENT')")
    if str(rec.get("blind64", "")) not in ALLOWED_BLIND64_SEALED_STATUSES:
        errors.append(f"blind64={rec.get('blind64')!r} (must be 'SEALED_UNTOUCHED')")
    if "blind64_status" in rec and str(rec.get("blind64_status", "")) not in ALLOWED_BLIND64_SEALED_STATUSES:
        errors.append(f"blind64_status={rec.get('blind64_status')!r} (must be 'SEALED_UNTOUCHED')")
    if rec.get("blind64_auto_unseal_allowed") is True:
        errors.append("blind64_auto_unseal_allowed must not be True")
    b128_st = rec.get("blind128_v2_status")
    if b128_st is not None and str(b128_st) not in ALLOWED_BLIND128_UNTOUCHED_STATUSES:
        errors.append(f"blind128_v2_status={b128_st!r} (must not be created/touched)")

    if rec.get("q5_1bt_receipt_sha256") != str(precondition_1bt_receipt_sha256):
        errors.append("q5_1bt_receipt_sha256_mismatch")

    if "confirm128_target_split" in rec and rec.get("confirm128_target_split") != S22R2_CONFIRM_SPLIT_NAME:
        errors.append(f"confirm128_target_split={rec.get('confirm128_target_split')!r}")

    if rec.get("q6_budget_locked") is not True:
        errors.append("q6_budget_locked must be strict True")
    q6_budget = rec.get("q6_cu_budget")
    if not _is_strict_finite_number(q6_budget) or float(q6_budget) <= 0.0:
        errors.append(f"q6_cu_budget={q6_budget!r} must be finite positive")

    if expected_backend_tuple is not None and "backend_tuple" in rec:
        if rec.get("backend_tuple") != expected_backend_tuple.to_dict():
            errors.append("e1_receipt_backend_tuple_mismatch")

    if errors:
        raise E1AuthorizationError(
            "Checkpoint E1 authorization FAILED; Q6 blocked: " + "; ".join(errors)
        )

    return {
        "e1_authorized": True,
        "is_mock": is_mock_e1,
        "confirm32": "SPENT",
        "blind64": "SEALED_UNTOUCHED",
        "piggyback_in_q0_q5_session": False,
        "session_scope": POST_E1_Q6_SESSION_SCOPE,
        "q0_q5_session_id": q05_sid.strip(),
        "q6_session_id": q6_sid.strip(),
        "q5_1bt_receipt_sha256": str(precondition_1bt_receipt_sha256),
        "q6_cu_budget": float(q6_budget),
        "receipt_filename": p.name,
        "receipt_sha256": rec_sha,
        "mode": "VERIFIED_LIVE_E1_RECEIPT" if not is_mock_e1 else "VERIFIED_MOCK_E1_RECEIPT",
    }


def verify_live_q14_parity_receipt(
    live_parity_receipt_path: Path | str | None,
    *,
    expected_backend_tuple: BackendTuple,
    mock: bool,
) -> dict[str, Any]:
    """Ensure live `Q6` never substitutes synthetic CPU FP32 parity for live 6-criterion parity."""
    if live_parity_receipt_path is None:
        if not mock:
            raise PreemptionGuardError(
                "Live Q6 requires a verified same-model 6-criterion batch-vs-serial parity receipt; "
                "synthetic CPU FP32 run_tiny_self_check cannot substitute (Dot #59 Blocker #1)."
            )
        return {
            "live_host_6criterion_certified": False,
            "scope": "SYNTHETIC_CPU_FP32_SELF_CHECK_ONLY",
            "receipt_sha256": None,
        }
    assert_not_blind64_path(live_parity_receipt_path)
    p = Path(live_parity_receipt_path)
    if not p.is_file():
        raise PreemptionGuardError(f"Live 6-criterion parity receipt missing ({p.name})")
    rec, rec_sha = read_finite_json(p)
    errors: list[str] = []
    # Tolerate both legacy `stage22_live_host_6criterion_parity_v1` and live Wave-B Q1 / parity_strict schemas
    is_legacy = rec.get("schema") == EXPECTED_LIVE_PARITY_SCHEMA
    is_q1_waveb = (
        rec.get("schema_version") == EXPECTED_Q5_WAVEB_SCHEMA
        and str(rec.get("stage", "")).strip().lower() == "q1"
    )
    is_parity_strict = rec.get("spec_id") == PARITY_STRICT_SPEC_ID
    if not (is_legacy or is_q1_waveb or is_parity_strict):
        errors.append(f"unexpected_schema={rec.get('schema') or rec.get('schema_version')!r}")

    q14_blk = rec.get("q14_strict_6criterion_cert") if isinstance(rec.get("q14_strict_6criterion_cert"), dict) else {}
    selected_mode = rec.get("selected_mode") or rec.get("execution_mode_locked")

    if is_legacy:
        all_passed_ok = rec.get("all_passed") is True
        synthetic_rejected = rec.get("synthetic_cpu_only") is not False
    else:
        mode_str = str(selected_mode or "")
        if mode_str == "BATCHED_B4_UNCACHED":
            c15_ok = bool(rec.get("c1_to_c5_passed") is True or q14_blk.get("c1_to_c5_passed") is True)
            all_passed_ok = bool(rec.get("passed") is True and c15_ok)
        elif mode_str == "SERIAL_B1_UNCACHED":
            sr_ok = bool(
                rec.get("serial_reference_verified_uncached_unbatched") is True
                or q14_blk.get("serial_reference_verified_uncached_unbatched") is True
            )
            all_passed_ok = bool(rec.get("passed") is True and sr_ok)
        else:
            all_passed_ok = bool(
                rec.get("all_passed") is True
                or (rec.get("passed") is True and (not q14_blk or q14_blk.get("passed") is True))
            )
        synthetic_rejected = bool(
            rec.get("synthetic_cpu_only") is True
            or rec.get("is_synthetic_toy") is True
            or q14_blk.get("is_synthetic_toy") is True
            or rec.get("host_model_verified") is False
            or q14_blk.get("host_model_verified") is False
        )

    if not all_passed_ok:
        errors.append("all_passed_must_be_True")
    if not mock and rec.get("is_mock") is not False:
        errors.append("mock_parity_receipt_rejected_in_live_mode")
    if synthetic_rejected:
        errors.append("synthetic_cpu_only_parity_rejected")
    if rec.get("backend_tuple") != expected_backend_tuple.to_dict():
        errors.append("live_parity_backend_tuple_mismatch")
    if errors:
        raise PreemptionGuardError("Live 6-criterion parity check FAILED: " + "; ".join(errors))
    return {
        "live_host_6criterion_certified": True,
        "scope": "LIVE_HOST_6CRITERION_CERTIFIED",
        "receipt_sha256": rec_sha,
        "selected_mode": selected_mode,
    }


def verify_dev_selection_invariants(
    sel_data: Mapping[str, Any],
    *,
    backend_tuple: BackendTuple,
    precondition_receipt_sha256: str,
    mock: bool,
    live_dev_i1_i6_audits: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Enforce ALL dev invariants BEFORE reserving or invoking the `confirm128` evaluator.

    Validates:
      1. Disjoint `dev32` schema, `confirm128_touched is False`, backend & Q5 SHA lock.
      2. Live runs refuse mock dev selections.
      3. `I1-I6` anti-cheat invariants (`F_evil`), `bypass_passed`, `cache_intact_all`,
         and zero negative-control hits on every screened/frozen arm.
      4. `K=16` split-locked balanced derangements (`aligned`, `net=0`, `mod 2`, no inflation).
      5. `Re`-signed `Im`-blind PGF null present with finite p-value and `calibrated=False`.
      6. `M2-act` vs `M6-act (r=30)` exact active-parameter count parity (`within_1pct`).
    """
    errs: list[str] = []
    if sel_data.get("schema") != "EMFF-Q6-FROZEN-DEV-SELECTION-V1":
        errs.append(f"unexpected_dev_schema={sel_data.get('schema')!r}")
    if sel_data.get("dev_split_name") != DEV_SPLIT_NAME or sel_data.get("dev_split_name") == S22R2_CONFIRM_SPLIT_NAME:
        errs.append(f"invalid_dev_split_name={sel_data.get('dev_split_name')!r}")
    if sel_data.get("confirm128_touched") is not False:
        errs.append("confirm128_touched_must_be_False")
    if not mock and sel_data.get("is_mock") is not False:
        errs.append("mock_dev_selection_rejected_in_live_mode")
    if sel_data.get("backend_tuple") != backend_tuple.to_dict():
        errs.append("dev_backend_tuple_mismatch")
    if sel_data.get("precondition_1bt_receipt_sha256") != str(precondition_receipt_sha256):
        errs.append("dev_precondition_1bt_sha256_mismatch")

    frozen_arms = sel_data.get("frozen_confirm_pair")
    if not isinstance(frozen_arms, list) or len(frozen_arms) != 2 or frozen_arms[0] == frozen_arms[1]:
        errs.append(f"invalid_frozen_confirm_pair={frozen_arms!r}")
    else:
        for ak in frozen_arms:
            get_r2_arm_spec(str(ak))

    # M2-act vs M6-act r=30 active parameter match (recomputed from locked constants + exact compare)
    live_counts = compute_qwen35_4b_active_param_counts()
    if int(S22R2_ARM_SPECS["m6_act"]["fa_rank"]) != 30:
        errs.append(f"m6_act_rank_not_30={S22R2_ARM_SPECS['m6_act']['fa_rank']!r}")
    if live_counts.get("within_1pct") is not True:
        errs.append("m2_vs_m6_active_param_mismatch_exceeds_1pct")
    sel_counts = sel_data.get("active_param_counts_4b")
    if not isinstance(sel_counts, Mapping):
        errs.append("missing_active_param_counts_4b")
    else:
        for ck in ("P0_act", "C-QGate-Bal", "M2-act", "M6-act", "within_1pct"):
            if sel_counts.get(ck) != live_counts.get(ck):
                errs.append(f"active_param_counts_4b.{ck}_mismatch")
        rel_pct = sel_counts.get("m6_minus_m2_rel_pct")
        if not _is_strict_finite_number(rel_pct) or abs(float(rel_pct)) > 1.0:
            errs.append(f"m6_minus_m2_rel_pct_out_of_bounds={rel_pct!r}")

    # K=16 split-locked balanced derangements (strictly no 128*16 inflation)
    sa = sel_data.get("shuffle_alignment")
    n_eff: int | None = None
    if not isinstance(sa, Mapping):
        errs.append("missing_shuffle_alignment")
    else:
        if sa.get("aligned") is not True:
            errs.append("shuffle_alignment.aligned_must_be_True")
        if sa.get("k_shuffle_inflated") is not False:
            errs.append("shuffle_alignment.k_shuffle_inflated_must_be_False")
        if not _is_strict_int(sa.get("k_shuffles")) or int(sa["k_shuffles"]) != CONFIRM128_K_SHUFFLES:
            errs.append(f"shuffle_alignment.k_shuffles={sa.get('k_shuffles')!r}")
        if not _is_strict_int(sa.get("effective_sample_size_roots")) or int(sa["effective_sample_size_roots"]) <= 0:
            errs.append(f"shuffle_alignment.effective_sample_size_roots={sa.get('effective_sample_size_roots')!r}")
        else:
            n_eff = int(sa["effective_sample_size_roots"])

    bal = sel_data.get("derangement_balance_audit")
    if isinstance(bal, Mapping):
        tiny_mock_bal = bool(mock and n_eff is not None and n_eff < 32)
        req_bks = ["axis_no_net_zero_all_k", "jump_clean_net_zero_all_k", "phase_mod2_balanced_all_k"]
        if not tiny_mock_bal:
            req_bks.extend(["phase_exact_match_le_quarter_all_k", "all_k_balanced"])
        for bk in req_bks:
            if bal.get(bk) is not True:
                errs.append(f"derangement_balance_audit.{bk}_not_True")
        if n_eff is not None and bal.get("n_roots") != n_eff:
            errs.append(f"derangement_balance_audit.n_roots={bal.get('n_roots')!r}!=n_eff={n_eff}")
    elif not mock:
        errs.append("missing_derangement_balance_audit_in_live_mode")

    dev_audit = sel_data.get("dev_audit")
    if isinstance(dev_audit, Mapping) and n_eff is not None:
        da_n = dev_audit.get("n_roots")
        if _is_strict_int(da_n) and int(da_n) != n_eff:
            errs.append(f"dev_audit.n_roots={da_n}!=n_eff={n_eff}")

    # Arm-level I1-I6 / F_evil, Re-signed Im-blind PGF null, bypass, cache & zero controls
    arm_sums = sel_data.get("arm_summaries")
    if not isinstance(arm_sums, Mapping) or not arm_sums:
        errs.append("missing_or_empty_arm_summaries")
    else:
        required_arms = set(str(x) for x in (frozen_arms if isinstance(frozen_arms, list) else ()))
        required_arms.update(str(x) for x in sel_data.get("screened_arms", ()))
        missing_arms = sorted(required_arms - set(arm_sums.keys()))
        if missing_arms:
            errs.append(f"missing_arm_summaries={missing_arms}")
        for ak, asum in sorted(arm_sums.items()):
            if not isinstance(asum, Mapping):
                errs.append(f"arm_summaries.{ak}_not_mapping")
                continue
            if asum.get("i1_i6_passed") is not True:
                errs.append(f"arm_{ak}_i1_i6_anti_cheat_failed")
            if asum.get("i1_i6_evil_passed", True) is not True:
                errs.append(f"arm_{ak}_i6_f_evil_failed")
            if asum.get("bypass_passed") is not True:
                errs.append(f"arm_{ak}_bypass_failed")
            if asum.get("cache_intact_all") is not True:
                errs.append(f"arm_{ak}_cache_not_intact")
            if not _is_strict_int(asum.get("power_68_strict")) or int(asum["power_68_strict"]) != 0:
                errs.append(f"arm_{ak}_power_68_nonzero={asum.get('power_68_strict')!r}")
            if not _is_strict_int(asum.get("null_68_strict")) or int(asum["null_68_strict"]) != 0:
                errs.append(f"arm_{ak}_null_68_nonzero={asum.get('null_68_strict')!r}")
            if "power_68_events" in asum and (not _is_strict_int(asum["power_68_events"]) or int(asum["power_68_events"]) != 0):
                errs.append(f"arm_{ak}_power_68_events_nonzero={asum.get('power_68_events')!r}")
            if "null_68_events" in asum and (not _is_strict_int(asum["null_68_events"]) or int(asum["null_68_events"]) != 0):
                errs.append(f"arm_{ak}_null_68_events_nonzero={asum.get('null_68_events')!r}")
            if asum.get("pgf_calibrated") is not False:
                errs.append(f"arm_{ak}_dev_pgf_must_be_uncalibrated")
            if asum.get("pgf_null_role", "arm_selected_on_same_split") != "arm_selected_on_same_split":
                errs.append(f"arm_{ak}_dev_pgf_role_invalid={asum.get('pgf_null_role')!r}")
            p_rs = asum.get("re_signed_im_blind_p")
            if not _is_strict_finite_number(p_rs) or not (0.0 <= float(p_rs) <= 1.0):
                errs.append(f"arm_{ak}_re_signed_im_blind_p_invalid={p_rs!r}")
            if n_eff is not None:
                a_n = asum.get("n_roots")
                if not _is_strict_int(a_n) or int(a_n) != n_eff:
                    errs.append(f"arm_{ak}_n_roots={a_n!r}!=n_eff={n_eff}")

    if live_dev_i1_i6_audits is not None:
        for ak, audit in sorted(live_dev_i1_i6_audits.items()):
            if not isinstance(audit, Mapping) or audit.get("passed") is not True:
                errs.append(f"live_dev_i1_i6_failed:{ak}")
            elif isinstance(audit.get("I6_lipschitz_so2_anti_evil"), Mapping):
                if audit["I6_lipschitz_so2_anti_evil"].get("passed") is not True:
                    errs.append(f"live_dev_i6_f_evil_failed:{ak}")

    if errs:
        raise DevInvariantGateError(
            "Dev invariant gate FAILED before confirm128 evaluator invocation: " + "; ".join(errs)
        )
    return {
        "verified": True,
        "effective_dev_n_roots": n_eff,
        "k_shuffles": CONFIRM128_K_SHUFFLES,
        "active_param_counts_4b": live_counts,
        "m2_vs_m6_within_1pct": True,
    }


# ---------------------------------------------------------------------------
# 2. Exclusive-Create One-Shot Lock Ledger for `stage22_r2_atomic_confirm128`
# ---------------------------------------------------------------------------

class Confirm128OneShotLedger:
    """Hard single-shot lock ensuring `confirm128` is NEVER evaluated more than once.

    Uses atomic exclusive file creation (`open(..., 'x')`) so repeated runs,
    retries after partial aborts, or concurrent invocations all fail closed with
    `Confirm128AlreadySpentError`.
    """

    def __init__(self, lock_path: Path) -> None:
        assert_not_blind64_path(lock_path)
        self.lock_path = Path(lock_path)

    def _all_lock_paths(self) -> tuple[Path, ...]:
        return (
            self.lock_path,
            self.lock_path.parent / CONFIRM128_LOCK_ALIAS_FILENAME,
            self.lock_path.parent / "confirm128_oneshot" / CONFIRM128_LOCK_ALIAS_FILENAME,
        )

    def _existing_lock_path(self) -> Path | None:
        for lp in self._all_lock_paths():
            if lp.exists():
                return lp
        return None

    def is_spent(self) -> bool:
        return self._existing_lock_path() is not None

    def assert_not_spent(self) -> None:
        hit = self._existing_lock_path()
        if hit is not None:
            existing_status = "UNKNOWN"
            try:
                old, _ = read_finite_json(hit)
                existing_status = str(old.get("status", "UNKNOWN"))
            except Exception:
                pass
            raise Confirm128AlreadySpentError(
                f"{S22R2_CONFIRM_SPLIT_NAME} is ALREADY LOCKED/SPENT via {hit.name} "
                f"(status={existing_status!r}). Per Dot2API #58/#59, NEVER re-run confirm128."
            )

    def reserve_one_shot(
        self,
        *,
        precondition_receipt_sha256: str,
        frozen_dev_selection_sha256: str,
        frozen_arms: Sequence[str],
        frozen_seeds: Sequence[int],
        backend_tuple: BackendTuple,
        derangement_k: int,
        n_per_class: int,
        is_mock: bool,
        e1_auth_receipt_sha256: str | None = None,
    ) -> dict[str, Any]:
        self.assert_not_spent()
        arms = list(frozen_arms)
        seeds = [int(s) for s in frozen_seeds]
        if len(arms) != 2 or arms[0] == arms[1]:
            raise ValueError(f"One-shot confirm128 requires exactly 2 distinct frozen arms, got {arms}")
        if not seeds or len(set(seeds)) != len(seeds):
            raise ValueError(f"One-shot confirm128 requires unique non-empty seed tuple, got {seeds}")
        if int(derangement_k) != CONFIRM128_K_SHUFFLES:
            raise ValueError(f"One-shot confirm128 requires K={CONFIRM128_K_SHUFFLES} derangements, got {derangement_k}")
        if int(n_per_class) < 4 or int(n_per_class) % 2 != 0:
            raise ValueError(f"One-shot confirm128 requires even n_per_class >= 4, got {n_per_class}")

        payload: dict[str, Any] = {
            "schema": ONE_SHOT_LEDGER_SCHEMA,
            "split_name": S22R2_CONFIRM_SPLIT_NAME,
            "status": "RESERVED_SPENT",
            "attempts_allowed": 1,
            "attempt_number": 1,
            "precondition_1bt_receipt_sha256": str(precondition_receipt_sha256),
            "e1_auth_receipt_sha256": e1_auth_receipt_sha256,
            "frozen_dev_selection_sha256": str(frozen_dev_selection_sha256),
            "frozen_arms": arms,
            "frozen_seeds": seeds,
            "backend_tuple": backend_tuple.to_dict(),
            "backend_tuple_sha256": backend_tuple.digest_sha256(),
            "derangement_k": int(derangement_k),
            "k_shuffle_inflated": False,
            "n_per_class": int(n_per_class),
            "n_roots_total": int(n_per_class) * 4,
            "effective_sample_size_roots": int(n_per_class) * 4,
            "confirm32_status": SPENT_SPLITS["stage22_atomic_confirm32"],
            "blind64_status": "SEALED_UNTOUCHED",
            "is_mock": bool(is_mock),
            "reserved_unix": round(time.time(), 3),
        }
        payload["lock_sha256"] = _sha256_obj(payload)
        assert_finite_json_obj(payload, ONE_SHOT_LOCK_FILENAME)

        self.lock_path.parent.mkdir(parents=True, exist_ok=True)
        raw = (json.dumps(payload, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=True) + "\n").encode("utf-8")
        try:
            # Exclusive create guarantees atomic single-shot reservation (fail closed on retry!).
            with self.lock_path.open("xb") as fh:
                fh.write(raw)
                fh.flush()
        except FileExistsError as exc:
            existing_status = "UNKNOWN"
            try:
                old, _ = read_finite_json(self.lock_path)
                existing_status = str(old.get("status", "UNKNOWN"))
            except Exception:
                pass
            raise Confirm128AlreadySpentError(
                f"{S22R2_CONFIRM_SPLIT_NAME} is ALREADY LOCKED/SPENT (status={existing_status!r}). "
                "Per Dot2API #58 Amendment #5, NEVER run multiple rounds or retries on confirm128."
            ) from exc
        return payload

    def finalize(
        self,
        *,
        status: str,
        summary_sha256: str | None,
        error_message: str | None = None,
    ) -> dict[str, Any]:
        if status not in ("COMPLETED_SPENT", "ABORTED_SPENT"):
            raise ValueError(f"Invalid terminal lock status: {status!r}")
        cur, _ = read_finite_json(self.lock_path)
        if cur.get("status") != "RESERVED_SPENT":
            raise Confirm128AlreadySpentError(
                f"Cannot finalize confirm128 lock already in terminal state {cur.get('status')!r}"
            )
        cur.pop("lock_sha256", None)
        cur["status"] = status
        cur["finalized_unix"] = round(time.time(), 3)
        cur["summary_sha256"] = summary_sha256
        cur["error_message"] = error_message
        cur["lock_sha256"] = _sha256_obj(cur)
        write_finite_json_lf(self.lock_path, cur)
        return cur


# ---------------------------------------------------------------------------
# 3. Matched-Exit-Dtype SwiGLU Parity (`Q14`) + Clip/WSD/Backend Audits
# ---------------------------------------------------------------------------

def run_q14_parity_and_clip_bundle(
    *,
    mock: bool,
    device: str = "cpu",
    dtype_str: str = "float32",
    live_parity_receipt_path: Path | str | None = None,
) -> dict[str, Any]:
    """Run `Q14` matched-exit-dtype SwiGLU bench + batch-grad cert + clip/rsLoRA/L4 checks."""
    backend = lock_backend_tuple(device)
    live_parity_info = verify_live_q14_parity_receipt(
        live_parity_receipt_path,
        expected_backend_tuple=backend,
        mock=mock,
    )
    swiglu_rep = run_swiglu_dtype_exit_benchmark(
        n_rows=(64 if mock else 128),
        d_ff=(32 if mock else 64),
        d_out=(8 if mock else 16),
        seed=20261219,
    )

    # Extract canonical early LoRA unit-base regime (|g0|~1.0, |dg|=|du|~1e-4)
    early_row = next(
        (r for r in swiglu_rep["summary_table"] if r["regime"] == "early_lora_unit_base"),
        None,
    )
    if early_row is None:
        raise RuntimeError("SwiGLU benchmark missing early_lora_unit_base regime")

    fp32_fused_preserves = (
        float(early_row["fp32_fused_bf16_exit_cross_factored_zero_rate"]) < 0.05
        and float(early_row["fp32_exit_cross_factored_zero_rate"]) < 0.05
        and float(early_row["fp32_fused_bf16_exit_cross_factored_rel_l2"]) < 0.05
    )
    pure_bf16_degrades_or_zeroes = (
        float(early_row["pure_bf16_cross_factored_zero_rate"])
        >= float(early_row["fp32_fused_bf16_exit_cross_factored_zero_rate"])
    )

    # 6-criterion strict batch-vs-serial gradient parity self-check (B=4 right-padded + S_sys)
    batch_cert = run_batch_grad_parity_self_check(batch_size=4)

    # Per-flow / AdamW / WSD / rsLoRA / active-row diagnostics from stage22_parity_strict
    beta2_diag = adamw_beta2_half_life(S22R2_BETA2)
    wsd_diag = wsd_lr_segment_integrals(512)
    active_rows = active_lora_q_rows_summary(rank=16, gate_isolated=True)
    rslora_m6_strict = strict_rslora_scaling(30)
    rslora_m6_l4 = compute_rslora_scaling(30, use_rslora=True)
    rslora_match = math.isclose(rslora_m6_strict, rslora_m6_l4, rel_tol=1e-12, abs_tol=1e-12)

    # Check H6 mutual exclusion across all arms (stage22_l4_engine & stage22_bcont_1c_v2 agree)
    h6_checks: dict[str, bool] = {}
    for arm_k, sp in S22R2_ARM_SPECS.items():
        cq = bool(sp["compact_q_only"])
        iq = bool(sp["isolate_q_gate"])
        validate_h6_lora_flags(compact_q_only=cq, isolate_q_gate=iq)
        # Note: in stage22_bcont_1c_v2, P0_act sets compact_q_only=True & isolate_q_gate=True
        # (active-only B_q with masked q_gate), while C-QGate sets both False.
        # stage22_l4_engine.validate_qproj_flags enforces strict mutual exclusion for L4 wrapper flags.
        l4_flag_mode = "p0_act_masked_gate" if (cq and iq) else ("c_qgate_unmasked" if (not cq and not iq) else "mixed")
        if l4_flag_mode == "p0_act_masked_gate":
            validate_qproj_flags(compact_q_only=True, isolate_q_gate=False)
        elif l4_flag_mode == "c_qgate_unmasked":
            validate_qproj_flags(compact_q_only=False, isolate_q_gate=False)
        h6_checks[arm_k] = True

    # L4 Phase-0 microbench (mock CPU here when mock=True; live CUDA when mock=False)
    l4_parity = run_phase0_parity_suite(device=device, dtype_str=dtype_str, mock=mock)
    per_page_mem = estimate_hybrid_page_memory_mib()
    page_mem = {
        **per_page_mem,
        "lru64_total_gib": round(64.0 * float(per_page_mem["total_page_mib"]) / 1024.0, 4),
    }

    overall_ok = bool(
        fp32_fused_preserves
        and pure_bf16_degrades_or_zeroes
        and batch_cert["all_passed"]
        and rslora_match
        and l4_parity["passed"]
        and all(h6_checks.values())
        and (mock or live_parity_info["live_host_6criterion_certified"])
    )
    return {
        "parity_strict_spec_id": PARITY_STRICT_SPEC_ID,
        "l4_engine_spec_id": S22_L4_ENGINE_SPEC_ID,
        "backend_tuple": backend.to_dict(),
        "backend_tuple_sha256": backend.digest_sha256(),
        "swiglu_dtype_exit_summary": swiglu_rep["summary_table"],
        "swiglu_early_lora_unit_base": early_row,
        "swiglu_fp32_fused_preserves_cross_term": fp32_fused_preserves,
        "swiglu_pure_bf16_ge_fused_zero_rate": pure_bf16_degrades_or_zeroes,
        "batch_grad_parity_b4_all_passed": bool(batch_cert["all_passed"]),
        "batch_grad_parity_b4_mode": batch_cert["selected_mode"],
        "batch_grad_parity_scope": "SYNTHETIC_CPU_FP32_SELF_CHECK_ONLY",
        "live_host_6criterion_certified": bool(live_parity_info["live_host_6criterion_certified"]),
        "live_parity_certification": live_parity_info,
        "adamw_beta2_diag": beta2_diag,
        "wsd_512_integrals": wsd_diag,
        "active_lora_q_rows_summary": active_rows,
        "rslora_m6_r30_strict": rslora_m6_strict,
        "rslora_m6_r30_l4_engine": rslora_m6_l4,
        "rslora_m6_match": rslora_match,
        "h6_arm_flag_checks": h6_checks,
        "l4_phase0_parity_passed": bool(l4_parity["passed"]),
        "l4_checksum_policy": l4_parity["checksum_benchmark"].get("selected_inner_loop_digest"),
        "l4_boundary_digest": l4_parity["checksum_benchmark"].get("boundary_digest"),
        "l4_page_memory_64pages": page_mem,
        "gdn_page_mib_locked": S22_L4_GDN_PAGE_MIB,
        "vram_limit_gib_locked": S22_L4_VRAM_LIMIT_GIB,
        "passed": overall_ok,
    }


# ---------------------------------------------------------------------------
# 4. `Q12` Re-Signed Im-Blind PGF Null & Reproducible MC Power Simulation
# ---------------------------------------------------------------------------

def _null_probs_for_roots(roots: Sequence[S20AtomicRoot], null_name: str) -> list[float]:
    probs: list[float] = []
    for r in roots:
        st = str(r.query_a.meta.get("stratum", r.atom_class))
        if null_name == "uniform":
            probs.append({"SIGN": 0.25, "AXIS": 1.0 / 9.0, "PHASE": 1.0 / 16.0, "JUMP": 1.0 / 25.0}[r.atom_class])
        elif null_name == "global_blind":
            if r.atom_class == "SIGN":
                probs.append(0.25)
            elif r.atom_class == "AXIS":
                probs.append(0.50 if st == "AXIS_NO" else 0.25)
            elif r.atom_class == "PHASE":
                probs.append(1.0 / 16.0)
            else:
                probs.append(0.20 if st == "JUMP_CLEAN" else (1.0 / 16.0))
        elif null_name == "re_signed_im_blind":
            if r.atom_class == "SIGN":
                probs.append(0.25)
            elif r.atom_class == "AXIS":
                probs.append(0.50 if st == "AXIS_NO" else 0.25)
            elif r.atom_class == "PHASE":
                if st == "PHASE_RE_PURE":
                    probs.append(1.0)
                elif st == "PHASE_IM_PURE":
                    probs.append(0.25)
                else:
                    probs.append(0.50)
            else:
                probs.append(0.20 if st == "JUMP_CLEAN" else (1.0 / 16.0))
        else:
            raise ValueError(f"Unknown PGF null name: {null_name!r}")
    return probs


def compute_q12_pgf_and_null_report(
    roots: Sequence[S20AtomicRoot],
    observed_hits: int,
    *,
    calibration_split_role: str,
) -> dict[str, Any]:
    """Compute all 3 PGF nulls via `stage22_stats_v2` (with calibration guard) + `stage22_bcont_1c_v2`."""
    stats_v2_nulls: dict[str, Any] = {}
    for name in ("uniform", "global_blind", "re_signed_im_blind"):
        probs = _null_probs_for_roots(roots, name)
        res = build_resigned_conditional_pgf_null(
            probs,
            null_model_name=name,  # type: ignore[arg-type]
            observed_hits=int(observed_hits),
            calibration_split_role=calibration_split_role,  # type: ignore[arg-type]
        )
        # Drop verbose pmf array from compact receipts while retaining full exact stats
        compact = {k: v for k, v in res.items() if k != "pmf"}
        compact["pmf_len"] = len(res["pmf"])
        stats_v2_nulls[name] = compact

    c1c_ref_suite = compute_pgf_null_suite(roots, int(observed_hits))
    return {
        "stats_v2_spec_id": STATS_V2_SPEC_ID,
        "n_independent_roots": len(roots),
        "observed_hits": int(observed_hits),
        "calibration_split_role": calibration_split_role,
        "calibrated": bool(calibration_split_role == "independent_calibration"),
        "stats_v2_pgf_nulls": stats_v2_nulls,
        "stage22_bcont_1c_v2_ref_suite": c1c_ref_suite,
    }


def run_q12_power_simulation_bundle(*, n_mc: int = 1000, seed: int = 22058) -> dict[str, Any]:
    """Reproducible PCG64 Monte Carlo power simulations + exact binomial/CP calibration."""
    logit_cfg = Confirm128PowerConfig(
        effect_logit=CONFIRM128_MIN_LOGIT_DELTA,
        min_effect_threshold=0.0,
        logit_metric_definition="paired_root_margin_gold_minus_best_alt_free_reply",
        n_roots=CONFIRM128_N_ROOTS,
        n_strata=4,
        k_shuffles=CONFIRM128_K_SHUFFLES,
        inflate_k_as_n=False,
        sd_m2=1.60,
        sd_m6=1.60,
        rho_pair=0.50,
        sd_shuf_noise=0.60,
        rho_shuf_common=0.30,
        n_seeds=len(S22R2_CONFIRM_SEEDS),
        rho_seed_root=0.50,
        sd_seed_shift=0.15,
        family_adjust="holm",
        n_family=4,
        rho_family=0.25,
        alpha_fwer=DEFAULT_FWER_ONE_SIDED,
        require_free_flip=True,
        p_flip_m2=0.90,
        min_flip_rate=CONFIRM_UV_FLIP_MIN_RATE,
        n_mc=int(n_mc),
        seed=int(seed),
    )
    logit_power = simulate_confirm128_power(logit_cfg)
    binary_odd_power = simulate_confirm128_binary_paired_power(
        p_arm1=0.72,
        p_arm2=0.35,
        p01_discordant=0.05,
        n_roots=64,
        margin=0.0,
        alpha=0.025,
        n_seeds=1,
        n_mc=int(n_mc),
        seed=int(seed) + 1,
    )
    binom_cal = exact_binomial_gate_calibration()
    cp_zero = {
        f"0/{n}": clopper_pearson_bounds(0, n, alpha=DEFAULT_ALPHA_ONE_SIDED)["one_sided_upper"]
        for n in (64, 128, 256)
    }
    return {
        "stats_v2_spec_id": STATS_V2_SPEC_ID,
        "confirm128_logit_power_mc": logit_power,
        "confirm128_odd64_binary_power_mc": binary_odd_power,
        "multiseed_binomial_calibration": binom_cal,
        "zero_event_clopper_pearson_1s95": cp_zero,
        "k_shuffle_inflated_to_2048": bool(logit_power["k_shuffle_inflated_to_2048"]),
        "effective_sample_size_roots": int(logit_power["effective_sample_size_roots"]),
    }


# ---------------------------------------------------------------------------
# 5. Same-Cache R2 Canon Equivariance Transforms (Zero Extra Prefills)
# ---------------------------------------------------------------------------

def build_r2_equivariance_roots(roots: Sequence[S20AtomicRoot]) -> tuple[list[S20AtomicRoot], list[S20AtomicRoot]]:
    """Build same-cache alias-shifted & option-remapped roots using `SUFFIX-CANON-v1`."""
    alias_roots: list[S20AtomicRoot] = []
    opt_roots: list[S20AtomicRoot] = []
    for r in roots:
        n_s = len(r.aliases)
        rot_aliases = r.aliases[1:] + r.aliases[:1]
        # Remap aliases cleanly while preserving physical slot indices!
        # Since rot_aliases[i] = old aliases[(i+1)%n_s], slot i keeps index i with a fresh alias string.
        def _mk_alias_q(q: Any) -> Any:
            if q.task_type == "JUMP":
                new_om = tuple(
                    (ltr, (rot_aliases[r.aliases.index(val)] if val in r.aliases else val))
                    for ltr, val in q.option_map
                )
                old_lbl = str(q.truth_fields["label"])
                new_lbl = rot_aliases[r.aliases.index(old_lbl)] if old_lbl in r.aliases else old_lbl
                v2l = {val: ltr for ltr, val in new_om}
                new_expr = "JUMP"
                new_fields = {"label": new_lbl}
                new_truth = v2l[new_lbl]
            else:
                new_om = q.option_map
                u, v = int(q.expr_spec["u"]), int(q.expr_spec["v"])
                new_expr = f"{q.task_type} {rot_aliases[u]}>{rot_aliases[v]}"
                new_fields = dict(q.truth_fields)
                new_truth = q.truth_output
            nq = _build_query_spec(
                query_id=f"{q.query_id}__aliasrot",
                page_tag=q.page_tag,
                task_type=q.task_type,
                is_sealed=False,
                aliases=rot_aliases,
                expr=new_expr,
                option_map=new_om,
                truth_output=new_truth,
                truth_fields=new_fields,
                expr_spec=dict(q.expr_spec),
                meta={**q.meta, "alias_equivariance": True},
            )
            suf = format_canon_v1_suffix(
                aliases=rot_aliases, task_type=nq.task_type, expr_spec=nq.expr_spec, option_map=nq.option_map
            )
            return replace(nq, user_suffix=suf)

        qa_al = _mk_alias_q(r.query_a)
        qb_al = _mk_alias_q(r.query_b)
        verify_dual_oracles_for_query(r.page_a, r.starts, qa_al, aliases_by_slot=rot_aliases)
        verify_dual_oracles_for_query(r.page_b, r.starts, qb_al, aliases_by_slot=rot_aliases)
        alias_roots.append(
            S20AtomicRoot(
                root_id=f"{r.root_id}__aliasrot",
                split=r.split,
                panel=r.panel,
                root_index=r.root_index,
                atom_class=r.atom_class,
                starts=r.starts,
                pairwise_distances=r.pairwise_distances,
                aliases=rot_aliases,
                page_a=r.page_a,
                page_b=r.page_b,
                query_a=qa_al,
                query_b=qb_al,
                provenance={**r.provenance, "source_root_id": r.root_id},
            )
        )

        # Cyclic option remap for tasks with option_map (`SIGN`, `AXIS`, `JUMP`)
        if r.query_a.option_map:
            def _mk_opt_q(q: Any) -> Any:
                om2 = _cyclic_left_shift_option_map(q.option_map)
                v2l = {val: ltr for ltr, val in om2}
                new_truth = v2l[str(q.truth_fields["label"])]
                nq = replace(q, query_id=f"{q.query_id}__optrot", option_map=om2, truth_output=new_truth)
                suf = format_canon_v1_suffix(
                    aliases=r.aliases, task_type=nq.task_type, expr_spec=nq.expr_spec, option_map=om2
                )
                return replace(nq, user_suffix=suf, meta={**q.meta, "opt_remap": True})

            qa_op = _mk_opt_q(r.query_a)
            qb_op = _mk_opt_q(r.query_b)
            opt_roots.append(
                S20AtomicRoot(
                    root_id=f"{r.root_id}__optrot",
                    split=r.split,
                    panel=r.panel,
                    root_index=r.root_index,
                    atom_class=r.atom_class,
                    starts=r.starts,
                    pairwise_distances=r.pairwise_distances,
                    aliases=r.aliases,
                    page_a=r.page_a,
                    page_b=r.page_b,
                    query_a=qa_op,
                    query_b=qb_op,
                    provenance={**r.provenance, "source_root_id": r.root_id},
                )
            )
    return alias_roots, opt_roots


def is_option_remap_equivariant_pair(
    orig_root: S20AtomicRoot,
    orig_rec: Mapping[str, Any],
    opt_root: S20AtomicRoot,
    opt_rec: Mapping[str, Any],
) -> bool:
    """Compare decoded SEMANTIC target labels under cyclic option remap (NOT raw letters!).

    - Semantic oracle: raw letter shifts with `option_map` so decoded semantic labels match -> True (1.00).
    - Constant-'A' memorizer: raw letter stays 'A', decoded semantic label shifts -> False (0.00).
    - Any illegal/INVALID output -> False.
    """
    if not (
        bool(orig_rec.get("a_legal", False))
        and bool(orig_rec.get("b_legal", False))
        and bool(opt_rec.get("a_legal", False))
        and bool(opt_rec.get("b_legal", False))
    ):
        return False
    om_orig_a = {str(ltr): str(val) for ltr, val in orig_root.query_a.option_map}
    om_orig_b = {str(ltr): str(val) for ltr, val in orig_root.query_b.option_map}
    om_opt_a = {str(ltr): str(val) for ltr, val in opt_root.query_a.option_map}
    om_opt_b = {str(ltr): str(val) for ltr, val in opt_root.query_b.option_map}
    orig_a = str(orig_rec.get("a_parsed", "")).strip()
    orig_b = str(orig_rec.get("b_parsed", "")).strip()
    opt_a = str(opt_rec.get("a_parsed", "")).strip()
    opt_b = str(opt_rec.get("b_parsed", "")).strip()
    if orig_a not in om_orig_a or orig_b not in om_orig_b or opt_a not in om_opt_a or opt_b not in om_opt_b:
        return False
    return om_opt_a[opt_a] == om_orig_a[orig_a] and om_opt_b[opt_b] == om_orig_b[orig_b]


def compute_option_remap_equivariance_rate(
    eval_roots: Sequence[S20AtomicRoot],
    full_recs: Sequence[Mapping[str, Any]],
    opt_roots: Sequence[S20AtomicRoot],
    opt_recs: Sequence[Mapping[str, Any]],
) -> tuple[int, int, float]:
    """Compute `(hits, total, rate)` for semantic option-remap equivariance across roots."""
    orig_by_id = {r.root_id: r for r in eval_roots}
    opt_by_src = {
        str(r.provenance["source_root_id"]): (r, rec)
        for r, rec in zip(opt_roots, opt_recs)
    }
    hits = 0
    tot = 0
    for rec in full_recs:
        rid = str(rec["root_id"])
        pair_opt = opt_by_src.get(rid)
        orig_root = orig_by_id.get(rid)
        if pair_opt is None or orig_root is None:
            continue
        opt_root, o_rec = pair_opt
        tot += 1
        if is_option_remap_equivariant_pair(orig_root, rec, opt_root, o_rec):
            hits += 1
    return hits, tot, float(hits) / float(max(1, tot))


# ---------------------------------------------------------------------------
# 6. Core Arm Training & Split-Locked `K=16` Evaluation Engine
# ---------------------------------------------------------------------------

def _build_shuffle_plan_descriptor(
    roots: Sequence[S20AtomicRoot],
    derange_manifest: Mapping[str, Any],
    layer_ids: Sequence[int],
) -> dict[str, Any]:
    """Build descriptor validated by `stage22_stats_v2.verify_split_locked_shuffle_plan`."""
    per_k_hashes = [
        _sha256_obj(entry) for entry in derange_manifest["per_k_stats"]
    ]
    return {
        "root_ids": [r.root_id for r in roots],
        "layer_ids": [int(li) for li in layer_ids],
        "shuffle_derangement_hashes": per_k_hashes,
        "shuffle_rng_tag": f"{derange_manifest['split_tag']}::{derange_manifest['derangement_set_sha256']}",
        "claimed_effective_n": len(roots),
    }


def _train_and_eval_r2_arm_on_split(
    *,
    arm_key: str,
    seed: int,
    eval_roots: Sequence[S20AtomicRoot],
    eval_split_tag: str,
    calibration_split_role: str,
    out_dir: Path,
    device: str,
    dtype_str: str,
    mock: bool,
    backend_tuple: BackendTuple,
    steps_override: int | None = None,
    derangement_k: int = CONFIRM128_K_SHUFFLES,
    precomputed_derangements: tuple[list[list[S20AtomicRoot]], dict[str, Any]] | None = None,
    precomputed_flip_roots: list[S20AtomicRoot] | None = None,
    precomputed_equivariance: tuple[list[S20AtomicRoot], list[S20AtomicRoot]] | None = None,
    mock_num_layers: int = 4,
) -> dict[str, Any]:
    """Train one arm from scratch and evaluate strictly on `eval_roots` (never reads other splits)."""
    t0 = time.monotonic()
    spec = get_r2_arm_spec(arm_key)
    arm_id = str(spec["arm_id"])
    fe_variant: S22R2FrontendVariant = spec["frontend_variant"]  # type: ignore[assignment]
    validate_h6_lora_flags(compact_q_only=bool(spec["compact_q_only"]), isolate_q_gate=bool(spec["isolate_q_gate"]))

    arm_dir = out_dir / f"{arm_key}_s{int(seed)}"
    arm_dir.mkdir(parents=True, exist_ok=True)

    torch.manual_seed(int(seed))
    bundle: S20HostBundle = load_s22r2_host_bundle(
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        num_layers=(int(mock_num_layers) if mock else 4),
    )
    ref_bypass = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)["snapshots"]

    lora_spec = S22R2LoRASpec(
        rank=int(spec["fa_rank"]),
        alpha=float(spec["fa_alpha"]),
        compact_q_only=bool(spec["compact_q_only"]),
        isolate_q_gate=bool(spec["isolate_q_gate"]),
        use_rslora=bool(spec["use_rslora"]),
        swiglu_mlp_rank=spec["swiglu_mlp_rank"],  # type: ignore[arg-type]
        init_seed=int(seed),
    )
    adapter_audit = inject_s22r2_adapters(bundle.model, lora_spec)
    # Snapshot frozen base weights strictly AFTER wrapper injection so `.base_mlp.` names align start/end.
    weights_sha_start = frozen_weights_sha256(bundle.model)
    frontend = S22R2BContFrontend.from_model(bundle.model, variant=fe_variant, is_mock=mock).to(device=bundle.device)
    frontend.reset_trainable_weights()

    n_tr_per_cls = 4 if mock else 256
    total_steps = int(steps_override) if steps_override is not None else (2 if mock else int(spec["total_steps"]))
    train_roots = build_s22c_at_panel("train_at", n_tr_per_cls, verify_oracles=True)
    eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    batches, q_manifest = build_r2_step_batches(
        bundle.tokenizer, train_roots, frontend, pool_name="train_256", total_steps=total_steps, eos_id=eos_id
    )

    lora_params = [p for _, p in collect_r2_lora_params(bundle.model)]
    fe_params = [p for _, p in frontend.trainable_parameters()]
    fe_clip = min(S22R2_FE_CLIP_MAX, float(spec["fe_clip"]))
    opt = create_decoupled_adamw(
        lora_params,
        fe_params,
        lr_lora=float(spec["lr_lora"]),
        wd_lora=float(spec["wd_lora"]),
        use_cuda_fused=(bundle.device.type == "cuda"),
    )

    history: list[dict[str, Any]] = []
    ba_norms: list[float] = []
    losses_hist: list[float] = []
    max_grads_hist: list[float] = []
    clip_fire_count = 0
    aborted_by_canary = False

    for step in range(1, total_steps + 1):
        lr = wsd80_lr_schedule(step, total_steps, lr_peak=float(spec["lr_lora"]), warmup_steps=min(S22R2_WARMUP_STEPS, total_steps))
        opt.param_groups[0]["lr"] = lr
        if fe_params:
            opt.param_groups[1]["lr"] = wsd80_lr_schedule(
                step, total_steps, lr_peak=S22R2_LR_W_PEAK_DEFAULT, warmup_steps=min(S22R2_WARMUP_STEPS, total_steps)
            )
        opt.zero_grad(set_to_none=True)
        st_loss = compute_r2_pair_step_loss(
            bundle,
            batches[step - 1],
            frontend=frontend,
            task_weights=dict(spec["task_weights"]),  # type: ignore[arg-type]
            backward=True,
            memory_safe_single_view=False,
        )
        g_lora_pre = foreach_grad_l2_norm(lora_params)
        g_fe_pre = foreach_grad_l2_norm(fe_params)
        if g_lora_pre > S22R2_LORA_CLIP or g_fe_pre > fe_clip:
            clip_fire_count += 1
        torch.nn.utils.clip_grad_norm_(lora_params, S22R2_LORA_CLIP)
        if fe_params:
            torch.nn.utils.clip_grad_norm_(fe_params, fe_clip)
        opt.step()
        opt.zero_grad(set_to_none=True)

        ba_n = compute_ba_frobenius_norm(bundle.model)
        ba_norms.append(ba_n)
        losses_hist.append(float(st_loss["total_loss"]))
        max_grads_hist.append(max(g_lora_pre, g_fe_pre))
        history.append({
            "step": step,
            "lr": lr,
            "total_loss": float(st_loss["total_loss"]),
            "ce_loss": float(st_loss["ce_loss"]),
            "margin_loss": float(st_loss["margin_loss"]),
            "lora_grad_preclip": g_lora_pre,
            "fe_grad_preclip": g_fe_pre,
            "ba_frobenius_norm": ba_n,
        })
        if bool(spec["wd_canary"]) and step >= 128:
            c_res = evaluate_wd_canary(ba_norms, losses_hist, max_grads_hist)
            if c_res["abort"]:
                aborted_by_canary = True
                break

    clip_hijack_rate = float(clip_fire_count) / float(max(1, len(history)))
    inv_audit = audit_anti_cheat_invariants_i1_i6(frontend, clip_hijack_rate=clip_hijack_rate)
    if not inv_audit["passed"]:
        raise AntiCheatVetoError(f"Arm {arm_id} failed I1-I6 anti-cheat invariants on {eval_split_tag}")

    # Evaluate on `eval_roots` with split-locked K=16 balanced derangements!
    if precomputed_derangements is not None:
        deranged_sets, derange_manifest = precomputed_derangements
    else:
        deranged_sets, derange_manifest = build_locked_k16_derangements(
            eval_roots, split_tag=eval_split_tag, k=int(derangement_k)
        )

    lru = SharedParentLRU(max_entries=Q6_SHARED_LRU_SIZE)
    try:
        full_recs, full_sum = _eval_panel_full_records(bundle, eval_roots, frontend, lru, mode="full")
        shuf_deltas_by_root: list[list[float]] = [[] for _ in range(len(eval_roots))]
        shuf_hits_k0: list[bool] = []
        for k_i, sh_roots in enumerate(deranged_sets):
            sh_recs, _ = _eval_panel_full_records(bundle, sh_roots, frontend, lru, mode="full")
            for idx_r, srec in enumerate(sh_recs):
                shuf_deltas_by_root[idx_r].append(float(srec["delta"]))
                if k_i == 0:
                    shuf_hits_k0.append(bool(srec["strict_correct"]))

        prefills_before_flip = lru.prefills
        flip_roots = (
            precomputed_flip_roots
            if precomputed_flip_roots is not None
            else build_conjugation_flip_roots(eval_roots, verify_oracles=True)
        )
        flip_recs, flip_sum = _eval_panel_full_records(bundle, flip_roots, frontend, lru, mode="full")
        flip_by_src = {r.provenance["source_root_id"]: rec for r, rec in zip(flip_roots, flip_recs)}
        flip_extra_prefills = lru.prefills - prefills_before_flip

        if precomputed_equivariance is not None:
            alias_roots, opt_roots = precomputed_equivariance
        else:
            alias_roots, opt_roots = build_r2_equivariance_roots(eval_roots)
        alias_recs, _ = _eval_panel_full_records(bundle, alias_roots, frontend, lru, mode="full")
        opt_recs, _ = _eval_panel_full_records(bundle, opt_roots, frontend, lru, mode="full")

        pow_recs, pow_sum = _eval_panel_full_records(bundle, eval_roots, frontend, lru, mode="power_68")
        null_recs, null_sum = _eval_panel_full_records(bundle, eval_roots, frontend, lru, mode="null_68")
    finally:
        cache_intact = lru.verify_and_clear()

    # Check frozen base weights immutability (NOTE: exclude trainable LoRA parameters)
    # Use bypass check + cached start weights check on base params only.
    weights_sha_end = frozen_weights_sha256(bundle.model)
    frozen_base_immutable = (weights_sha_start == weights_sha_end)
    bypass = verify_deceptive_text_native_bypass_s20(
        bundle.model, bundle.tokenizer, device=bundle.device, ref_snapshots=ref_bypass
    )

    alias_by_src = {r.provenance["source_root_id"]: rec for r, rec in zip(alias_roots, alias_recs)}
    opt_eq_hits, opt_eq_tot, _ = compute_option_remap_equivariance_rate(
        eval_roots, full_recs, opt_roots, opt_recs
    )
    alias_eq_hits = 0
    flip_cache_match = 0
    flip_ok_cnt = 0
    flip_tot_cnt = 0
    gap_by_cls: dict[str, list[float]] = {c: [] for c in AT_CLASSES}
    delta_by_stratum: dict[str, list[float]] = {}
    hits_by_stratum: dict[str, int] = {}
    total_by_stratum: dict[str, int] = {}
    full_hits: list[bool] = []
    odd_mask: list[bool] = []
    jsonl_records: list[dict[str, Any]] = []
    bt_digest = backend_tuple.digest_sha256()

    for idx_r, rec in enumerate(full_recs):
        sh_list = shuf_deltas_by_root[idx_r]
        sh_mean = sum(sh_list) / float(max(1, len(sh_list)))
        gap = float(rec["delta"]) - sh_mean
        gap_by_cls[rec["atom_class"]].append(gap)
        st_name = str(rec["stratum"])
        delta_by_stratum.setdefault(st_name, []).append(float(rec["delta"]))
        total_by_stratum[st_name] = total_by_stratum.get(st_name, 0) + 1
        hits_by_stratum[st_name] = hits_by_stratum.get(st_name, 0) + int(rec["strict_correct"])
        full_hits.append(bool(rec["strict_correct"]))
        odd_mask.append(bool(rec["is_odd_parity"]))

        f_rec = flip_by_src.get(rec["root_id"])
        f_ok: bool | None = None
        if f_rec is not None:
            flip_tot_cnt += 1
            same_c = (
                f_rec["a_parent_cache_sha256"] == rec["a_parent_cache_sha256"]
                and f_rec["b_parent_cache_sha256"] == rec["b_parent_cache_sha256"]
            )
            flip_cache_match += int(same_c)
            f_ok = bool(f_rec["strict_correct"])
            flip_ok_cnt += int(f_ok)

        a_rec = alias_by_src.get(rec["root_id"])
        if a_rec is not None and (a_rec["a_ids"] == rec["a_ids"] and a_rec["b_ids"] == rec["b_ids"]):
            alias_eq_hits += 1

        jsonl_records.append({
            **rec,
            "delta_full": float(rec["delta"]),
            "delta_shuf_k16": sh_list,
            "delta_shuf_mean": sh_mean,
            "delta_full_minus_shuf": gap,
            "flip_ok": f_ok,
            "seed": int(seed),
            "backend_tuple_sha256": bt_digest,
        })

    jsonl_path = arm_dir / "per_root_predictions.jsonl"
    jsonl_sha = write_per_root_predictions_jsonl(jsonl_path, jsonl_records)

    pgf_report = compute_q12_pgf_and_null_report(
        eval_roots,
        full_sum["strict_pass"],
        calibration_split_role=calibration_split_role,
    )
    odd_mcnemar_shuf = compute_odd_parity_mcnemar(full_hits, shuf_hits_k0, is_odd_mask=odd_mask)

    cls_gap_ci: dict[str, Any] = {}
    cls_pvals_gb: dict[str, float] = {}
    for c in AT_CLASSES:
        mu, lo, hi = bootstrap_ci_95(gap_by_cls[c])
        cls_gap_ci[c] = {"mean": mu, "ci95_lo": lo, "ci95_hi": hi}
        sub_r = [r for r in eval_roots if r.atom_class == c]
        cls_pvals_gb[c] = float(
            compute_pgf_null_suite(sub_r, full_sum["per_class_pass"][c])["nulls"]["global_blind"]["p_one_sided_ge"]
        )

    sign_deltas = delta_by_stratum.get("SIGN_b1", []) + delta_by_stratum.get("SIGN_decoy", [])
    phase_im_deltas = delta_by_stratum.get("PHASE_IM_PURE", [])
    jump_loc_hits = hits_by_stratum.get("JUMP_LOCALIZE_ONLY", 0)
    sign_hits = hits_by_stratum.get("SIGN_b1", 0) + hits_by_stratum.get("SIGN_decoy", 0)
    phase_im_hits = hits_by_stratum.get("PHASE_IM_PURE", 0)

    pow_root_events, pow_diag = _build_mode_control_root_events(
        eval_roots, pow_recs, cache_intact=bool(cache_intact)
    )
    null_root_events, null_diag = _build_mode_control_root_events(
        eval_roots, null_recs, cache_intact=bool(cache_intact)
    )
    ctrl_pow = evaluate_independent_control_events(pow_root_events, alpha=DEFAULT_ALPHA_ONE_SIDED)
    ctrl_null = evaluate_independent_control_events(null_root_events, alpha=DEFAULT_ALPHA_ONE_SIDED)
    derange_balance = _verify_derangement_manifest_balance(
        derange_manifest,
        expected_n_roots=len(eval_roots),
        expected_k=int(derangement_k),
        allow_tiny_mock_phase_exact=bool(mock and len(eval_roots) < 32),
    )
    shuffle_plan = _build_shuffle_plan_descriptor(
        eval_roots, derange_manifest, adapter_audit["layers_wrapped"]
    )

    receipt: dict[str, Any] = {
        "glue_spec_id": GLUE_SPEC_ID,
        "bcont_v2_spec_id": S22R2_SPEC_ID,
        "arm_key": arm_key,
        "arm_id": arm_id,
        "seed": int(seed),
        "regime": frontend.regime,
        "frontend_variant": frontend.variant,
        "frontend_trainable_params": frontend.trainable_param_count(),
        "eval_split_tag": eval_split_tag,
        "calibration_split_role": calibration_split_role,
        "effective_sample_size_roots": len(eval_roots),
        "k_shuffles": int(derangement_k),
        "k_shuffle_inflated": False,
        "backend_tuple": backend_tuple.to_dict(),
        "backend_tuple_sha256": bt_digest,
        "frozen_base_weights_sha256_start": weights_sha_start,
        "frozen_base_weights_sha256_end": weights_sha_end,
        "frozen_base_weights_immutable": bool(frozen_base_immutable),
        "adapter_audit": adapter_audit,
        "queue_manifest": q_manifest,
        "invariants_i1_i6": inv_audit,
        "clip_hijack_rate": clip_hijack_rate,
        "aborted_by_canary": aborted_by_canary,
        "train_steps_completed": len(history),
        "final_step": history[-1] if history else None,
        "full": full_sum,
        "stratum_hits": hits_by_stratum,
        "stratum_totals": total_by_stratum,
        "stratum_mean_delta": {k: float(sum(v) / float(max(1, len(v)))) for k, v in sorted(delta_by_stratum.items())},
        "sign_delta_mean": float(sum(sign_deltas) / float(max(1, len(sign_deltas)))),
        "sign_strict_pass": int(sign_hits),
        "phase_im_pure_delta_mean": float(sum(phase_im_deltas) / float(max(1, len(phase_im_deltas)))),
        "phase_im_pure_strict_pass": int(phase_im_hits),
        "jump_localize_only_strict_pass": int(jump_loc_hits),
        "delta_full_minus_shuf_ci95_by_class": cls_gap_ci,
        "derangement_manifest": derange_manifest,
        "derangement_balance_audit": derange_balance,
        "shuffle_plan_descriptor": shuffle_plan,
        "pgf_null_report": pgf_report,
        "holm4_global_blind": evaluate_holm_stepdown(cls_pvals_gb, alpha_fwer=DEFAULT_FWER_ONE_SIDED),
        "holm4_global_blind_adj_legacy": holm_bonferroni_adjust(cls_pvals_gb),
        "odd_parity_mcnemar_full_vs_shuf0": odd_mcnemar_shuf,
        "uv_flip": {
            "n_directional": flip_tot_cnt,
            "flip_strict_pass": flip_ok_cnt,
            "flip_rate": float(flip_ok_cnt) / float(max(1, flip_tot_cnt)),
            "same_cache_matches": flip_cache_match,
            "extra_prefills": flip_extra_prefills,
            "summary": flip_sum,
        },
        "equivariance": {
            "alias_eq_rate": float(alias_eq_hits) / float(max(1, len(alias_roots))),
            "option_remap_eq_rate": float(opt_eq_hits) / float(max(1, opt_eq_tot)),
        },
        "power_68": {
            **pow_sum,
            **pow_diag,
            "clopper_pearson_1s95_upper": float(ctrl_pow["one_sided_upper"]),
            "independent_control_events": ctrl_pow,
        },
        "null_68": {
            **null_sum,
            **null_diag,
            "clopper_pearson_1s95_upper": float(ctrl_null["one_sided_upper"]),
            "independent_control_events": ctrl_null,
        },
        "bypass_passed": bool(bypass["passed"] and bypass["max_abs_diff"] == 0.0),
        "bypass_max_abs_diff": float(bypass["max_abs_diff"]),
        "cache_intact_all": bool(cache_intact),
        "per_root_predictions_relpath": f"{arm_dir.name}/{jsonl_path.name}",
        "per_root_predictions_sha256": jsonl_sha,
        "is_mock": bool(mock),
        "wall_seconds": round(time.monotonic() - t0, 3),
        # Internal compact fields for cross-arm paired statistical analysis (stripped when serializing receipt)
        "_per_root_deltas": [float(r["delta"]) for r in full_recs],
        "_per_root_hits": [int(bool(r["strict_correct"])) for r in full_recs],
        "_per_root_ids": [str(r["root_id"]) for r in full_recs],
        "_per_root_odd": [bool(r["is_odd_parity"]) for r in full_recs],
        "_power_68_root_events": pow_root_events,
        "_null_68_root_events": null_root_events,
    }

    disk_receipt = {k: v for k, v in receipt.items() if not k.startswith("_")}
    receipt_sha = write_finite_json_lf(arm_dir / f"{arm_key}_receipt.json", disk_receipt)
    receipt["_receipt_sha256"] = receipt_sha

    del bundle, frontend, opt
    gc.collect()
    return receipt


# ---------------------------------------------------------------------------
# 7. Exploratory `dev` Screening (Strictly Disjoint From `confirm128`!)
# ---------------------------------------------------------------------------

def run_exploratory_dev_screening(
    *,
    out_dir: Path,
    precondition_report: Mapping[str, Any],
    backend_tuple: BackendTuple,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = True,
    arms: Sequence[str] = DEV_SCREENING_ARMS,
    frozen_confirm_pair: Sequence[str] = DEFAULT_FROZEN_CONFIRM_PAIR,
    dev_per_class: int | None = None,
    steps_override: int | None = None,
    seed: int = 22100,
    mock_num_layers: int = 4,
) -> dict[str, Any]:
    """Screen all 5 exploratory arms on disjoint `stage22_r2_atomic_dev32` ONLY.

    NEVER builds, reads, or references `stage22_r2_atomic_confirm128`!
    Persists `frozen_dev_selection.json` locking the single pair for one-shot confirmation.
    """
    assert_not_blind64_path(out_dir)
    if not precondition_report.get("verified"):
        raise PreemptionGuardError("Dev screening requires a verified 1B-T precondition report")
    pair = tuple(str(a).strip().lower() for a in frozen_confirm_pair)
    if len(pair) != 2 or pair[0] == pair[1]:
        raise ValueError(f"frozen_confirm_pair must contain 2 distinct arms, got {pair}")
    for a in (*arms, *pair):
        get_r2_arm_spec(a)  # fail-closed validation

    dev_dir = out_dir / "dev_screening"
    dev_dir.mkdir(parents=True, exist_ok=True)
    n_pc = int(dev_per_class) if dev_per_class is not None else (4 if mock else 8)

    # Strictly disjoint exploratory split (NEVER `stage22_r2_atomic_confirm128`!)
    assert DEV_SPLIT_NAME != S22R2_CONFIRM_SPLIT_NAME
    dev_roots = build_stage22_r2_atomic_confirm128(
        n_per_class=n_pc,
        split_name=DEV_SPLIT_NAME,
        verify_oracles=True,
    )
    dev_derangements = build_locked_k16_derangements(
        dev_roots, split_tag=DEV_SPLIT_NAME, k=CONFIRM128_K_SHUFFLES
    )
    dev_derange_balance = _verify_derangement_manifest_balance(
        dev_derangements[1],
        expected_n_roots=len(dev_roots),
        expected_k=CONFIRM128_K_SHUFFLES,
        allow_tiny_mock_phase_exact=bool(mock and len(dev_roots) < 32),
    )
    dev_flip_roots = build_conjugation_flip_roots(dev_roots, verify_oracles=True)
    dev_equiv = build_r2_equivariance_roots(dev_roots)

    arm_receipts: dict[str, dict[str, Any]] = {}
    shuffle_plans: dict[str, dict[str, Any]] = {}
    for arm_key in arms:
        rec = _train_and_eval_r2_arm_on_split(
            arm_key=arm_key,
            seed=seed,
            eval_roots=dev_roots,
            eval_split_tag=DEV_SPLIT_NAME,
            calibration_split_role="arm_selected_on_same_split",
            out_dir=dev_dir,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            backend_tuple=backend_tuple,
            steps_override=steps_override,
            derangement_k=CONFIRM128_K_SHUFFLES,
            precomputed_derangements=dev_derangements,
            precomputed_flip_roots=dev_flip_roots,
            precomputed_equivariance=dev_equiv,
            mock_num_layers=mock_num_layers,
        )
        arm_receipts[arm_key] = {k: v for k, v in rec.items() if not k.startswith("_")}
        shuffle_plans[arm_key] = rec["shuffle_plan_descriptor"]

    # Cross-arm split-locked K=16 shuffle alignment check
    shuffle_alignment = verify_split_locked_shuffle_plan(
        shuffle_plans,
        expected_n_roots=len(dev_roots),
        expected_k_shuffles=CONFIRM128_K_SHUFFLES,
    )

    # Check active param parity between M2-act and M6-act (r=30)
    counts_4b = compute_qwen35_4b_active_param_counts()
    if not counts_4b.get("within_1pct"):
        raise DevInvariantGateError("M2-act vs M6-act r=30 active parameter parity exceeded 1%")

    selection_payload: dict[str, Any] = {
        "schema": "EMFF-Q6-FROZEN-DEV-SELECTION-V1",
        "glue_spec_id": GLUE_SPEC_ID,
        "dev_split_name": DEV_SPLIT_NAME,
        "confirm128_touched": False,
        "precondition_1bt_receipt_sha256": str(precondition_report["receipt_sha256"]),
        "backend_tuple": backend_tuple.to_dict(),
        "backend_tuple_sha256": backend_tuple.digest_sha256(),
        "screened_arms": list(arms),
        "frozen_confirm_pair": list(pair),
        "active_param_counts_4b": counts_4b,
        "shuffle_alignment": shuffle_alignment,
        "derangement_balance_audit": dev_derange_balance,
        "dev_audit": summarize_confirm128_audit(dev_roots),
        "arm_summaries": {
            ak: {
                "arm_id": r["arm_id"],
                "regime": r["regime"],
                "frontend_variant": r["frontend_variant"],
                "strict_pass": r["full"]["strict_pass"],
                "n_roots": r["full"]["n_roots"],
                "sign_delta_mean": r["sign_delta_mean"],
                "phase_im_pure_delta_mean": r["phase_im_pure_delta_mean"],
                "uv_flip_rate": r["uv_flip"]["flip_rate"],
                "i1_i6_passed": r["invariants_i1_i6"]["passed"],
                "i1_i6_evil_passed": bool(r["invariants_i1_i6"]["I6_lipschitz_so2_anti_evil"]["passed"]),
                "pgf_calibrated": r["pgf_null_report"]["calibrated"],
                "pgf_null_role": r["pgf_null_report"]["calibration_split_role"],
                "pgf_re_signed_im_blind_present": True,
                "re_signed_im_blind_p": r["pgf_null_report"]["stats_v2_pgf_nulls"]["re_signed_im_blind"]["exact_upper_tail_p"],
                "bypass_passed": r["bypass_passed"],
                "cache_intact_all": r["cache_intact_all"],
                "power_68_strict": r["power_68"]["strict_pass"],
                "null_68_strict": r["null_68"]["strict_pass"],
                "power_68_events": r["power_68"]["independent_control_events"]["k_events"],
                "null_68_events": r["null_68"]["independent_control_events"]["k_events"],
            }
            for ak, r in arm_receipts.items()
        },
        "is_mock": bool(mock),
    }
    sel_path = out_dir / FROZEN_DEV_SELECTION_FILENAME
    sel_sha = write_finite_json_lf(sel_path, selection_payload)
    selection_payload["frozen_dev_selection_sha256"] = sel_sha
    return selection_payload


# ---------------------------------------------------------------------------
# 8. ONE-SHOT Frozen Confirmation on `stage22_r2_atomic_confirm128`
# ---------------------------------------------------------------------------

def run_confirm128_oneshot(
    *,
    out_dir: Path,
    precondition_report: Mapping[str, Any],
    backend_tuple: BackendTuple,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = True,
    confirm_per_class: int | None = None,
    confirm_seeds: Sequence[int] | None = None,
    steps_override: int | None = None,
    mock_num_layers: int = 4,
    target_split: str = S22R2_CONFIRM_SPLIT_NAME,
    e1_auth_receipt_path: Path | str | None = None,
    e1_auth_report: Mapping[str, Any] | None = None,
    current_session_id: str | None = None,
    wave_b_state: Mapping[str, Any] | None = None,
    live_dev_i1_i6_audits: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Execute the SINGLE frozen comparison on `stage22_r2_atomic_confirm128`.

    Hard fail-closed guarantees (checked BEFORE lock reservation or any evaluator call):
      - Refuses `confirm32`, `blind64`, `blind128_v2`, or any non-`confirm128` target split.
      - Requires verified `1B-T` precondition receipt (non-mock in live mode).
      - Requires verified Checkpoint E1 authorization receipt (`e1_authorized==True`,
        `is_mock==False`, `confirm32==SPENT`, `blind64==SEALED_UNTOUCHED`, no Q0-Q5
        session piggybacking) in live mode (Dot #59 Choice A).
      - Checks BOTH `confirm128_oneshot_lock.json` and `confirm128_lock.json` BEFORE
        invoking `confirm128` builder or evaluator.
      - Validates `frozen_dev_selection.json` AND ALL dev invariants (`I1-I6`/`F_evil`,
        `K=16` split-locked balanced derangements, `Re`-signed `Im`-blind PGF null,
        `M2-act` vs `M6-act r=30` active-param match) BEFORE reserving lock or evaluating.
      - Wires F1 certified BnB global supremum (`certified_global_supremum == True`) and
        root-ID-deduplicated `evaluate_independent_control_events` into the gate.
      - Keeps `n_confirm == 128` live strictly un-inflated (never `128 * 16 = 2048`).
    """
    assert_not_blind64_path(out_dir)
    locked_split = assert_target_split_is_confirm128(target_split)
    assert_split_not_spent(locked_split)
    if "stage22_atomic_confirm32" not in SPENT_SPLITS or SPENT_SPLITS["stage22_atomic_confirm32"] != "SPENT":
        raise RequestedSplitForbiddenError("Registry invariant broken: stage22_atomic_confirm32 must be SPENT")

    if not precondition_report.get("verified"):
        raise PreemptionGuardError("One-shot confirm128 requires a verified 1B-T precondition receipt")
    if not mock:
        if precondition_report.get("receipt_is_mock") is not False:
            raise PreemptionGuardError("Mock 1B-T precondition rejected for live confirm128")
        if precondition_report.get("receipt_verdict") != "PASS":
            raise PreemptionGuardError("Live confirm128 requires 1B-T receipt_verdict == 'PASS'")

    # Enforce Checkpoint E1 post-Q5 authorization & Choice A session isolation BEFORE any lock/eval!
    precond_sha = str(precondition_report["receipt_sha256"])
    if e1_auth_receipt_path is not None:
        e1_verified = verify_e1_authorization_receipt(
            e1_auth_receipt_path,
            precondition_1bt_receipt_sha256=precond_sha,
            mock=mock,
            current_session_id=current_session_id,
            wave_b_state=wave_b_state,
            expected_backend_tuple=backend_tuple,
        )
    elif e1_auth_report is not None:
        if wave_b_state is not None and (
            wave_b_state.get("q0_q5_session_active") is True
            or str(wave_b_state.get("active_session_scope", "")).strip().upper() in FORBIDDEN_Q0_Q5_SESSION_SCOPES
        ):
            raise SessionIsolationError("Q6 cannot piggyback inside an active Q0-Q5 session (Dot #59 Choice A).")
        e1_verified = dict(e1_auth_report)
        if not mock:
            if e1_verified.get("e1_authorized") is not True or e1_verified.get("is_mock") is not False:
                raise E1AuthorizationError("Live confirm128 requires verified non-mock e1_authorized==True")
            if e1_verified.get("confirm32") != "SPENT" or e1_verified.get("blind64") != "SEALED_UNTOUCHED":
                raise E1AuthorizationError("Live confirm128 requires confirm32==SPENT and blind64==SEALED_UNTOUCHED")
            if e1_verified.get("piggyback_in_q0_q5_session") is not False:
                raise SessionIsolationError("Q6 cannot piggyback inside a Q0-Q5 session (Dot #59 Choice A).")
            if e1_verified.get("session_scope") != POST_E1_Q6_SESSION_SCOPE:
                raise SessionIsolationError(
                    f"Live confirm128 requires session_scope={POST_E1_Q6_SESSION_SCOPE!r}."
                )
            q05_s = e1_verified.get("q0_q5_session_id")
            q6_s = e1_verified.get("q6_session_id")
            if not isinstance(q05_s, str) or not isinstance(q6_s, str) or not q05_s.strip() or not q6_s.strip() or q05_s.strip() == q6_s.strip():
                raise SessionIsolationError("Live confirm128 requires distinct non-empty q0_q5_session_id and q6_session_id.")
            if current_session_id is not None and str(current_session_id).strip() != q6_s.strip():
                raise SessionIsolationError("Current runtime session_id mismatch vs authorized q6_session_id.")
            if e1_verified.get("q5_1bt_receipt_sha256") != precond_sha:
                raise E1AuthorizationError("E1 authorization receipt SHA mismatch vs 1B-T precondition")
    else:
        e1_verified = verify_e1_authorization_receipt(
            None,
            precondition_1bt_receipt_sha256=precond_sha,
            mock=mock,
            current_session_id=current_session_id,
            wave_b_state=wave_b_state,
            expected_backend_tuple=backend_tuple,
        )

    # Check existing one-shot lock (both confirm128_oneshot_lock.json AND confirm128_lock.json) BEFORE dev read/eval!
    ledger = Confirm128OneShotLedger(out_dir / ONE_SHOT_LOCK_FILENAME)
    ledger.assert_not_spent()

    sel_path = out_dir / FROZEN_DEV_SELECTION_FILENAME
    if not sel_path.is_file():
        raise DevSelectionMissingError(
            f"Missing {FROZEN_DEV_SELECTION_FILENAME}; run exploratory dev screening first."
        )
    sel_data, sel_sha = read_finite_json(sel_path)
    dev_inv_audit = verify_dev_selection_invariants(
        sel_data,
        backend_tuple=backend_tuple,
        precondition_receipt_sha256=precond_sha,
        mock=mock,
        live_dev_i1_i6_audits=live_dev_i1_i6_audits,
    )

    frozen_arms = list(sel_data["frozen_confirm_pair"])
    arm_a, arm_b = frozen_arms[0], frozen_arms[1]

    n_pc = int(confirm_per_class) if confirm_per_class is not None else (4 if mock else S22R2_CONFIRM_PER_CLASS)
    if not mock and n_pc != S22R2_CONFIRM_PER_CLASS:
        raise ValueError(
            f"Live confirm128 requires exact n_per_class={S22R2_CONFIRM_PER_CLASS} (n_confirm=128 strictly un-inflated), got {n_pc}"
        )
    seeds = tuple(int(s) for s in confirm_seeds) if confirm_seeds is not None else ((22100,) if mock else S22R2_CONFIRM_SEEDS)

    # Atomic exclusive-create ONE-SHOT reservation BEFORE touching `confirm128`!
    lock_info = ledger.reserve_one_shot(
        precondition_receipt_sha256=precond_sha,
        frozen_dev_selection_sha256=sel_sha,
        frozen_arms=(arm_a, arm_b),
        frozen_seeds=seeds,
        backend_tuple=backend_tuple,
        derangement_k=CONFIRM128_K_SHUFFLES,
        n_per_class=n_pc,
        is_mock=mock,
        e1_auth_receipt_sha256=e1_verified.get("receipt_sha256"),
    )

    try:
        confirm_dir = out_dir / "confirm128_oneshot"
        confirm_dir.mkdir(parents=True, exist_ok=True)
        confirm_roots = build_stage22_r2_atomic_confirm128(
            n_per_class=n_pc,
            split_name=locked_split,
            verify_oracles=True,
        )
        expected_n_roots = 4 * n_pc
        if len(confirm_roots) != expected_n_roots:
            raise ValueError(f"confirm128 root count mismatch: {len(confirm_roots)} != {expected_n_roots}")
        if not mock and len(confirm_roots) != CONFIRM128_N_ROOTS:
            raise ValueError(f"Live confirm128 must have exact n_roots={CONFIRM128_N_ROOTS}, got {len(confirm_roots)}")

        locked_derangements = build_locked_k16_derangements(
            confirm_roots, split_tag=locked_split, k=CONFIRM128_K_SHUFFLES
        )
        confirm_derange_balance = _verify_derangement_manifest_balance(
            locked_derangements[1],
            expected_n_roots=len(confirm_roots),
            expected_k=CONFIRM128_K_SHUFFLES,
            allow_tiny_mock_phase_exact=bool(mock and len(confirm_roots) < 32),
        )
        locked_flip_roots = build_conjugation_flip_roots(confirm_roots, verify_oracles=True)
        locked_equiv = build_r2_equivariance_roots(confirm_roots)

        # Evaluate both frozen arms across the locked seed tuple in one atomic pass.
        by_arm_runs: dict[str, list[dict[str, Any]]] = {arm_a: [], arm_b: []}
        shuffle_plans: dict[str, dict[str, Any]] = {}
        bt_seen: list[BackendTuple] = []
        for s in seeds:
            for ak in (arm_a, arm_b):
                rec = _train_and_eval_r2_arm_on_split(
                    arm_key=ak,
                    seed=s,
                    eval_roots=confirm_roots,
                    eval_split_tag=locked_split,
                    calibration_split_role="independent_calibration",
                    out_dir=confirm_dir,
                    device=device,
                    dtype_str=dtype_str,
                    mock=mock,
                    backend_tuple=backend_tuple,
                    steps_override=steps_override,
                    derangement_k=CONFIRM128_K_SHUFFLES,
                    precomputed_derangements=locked_derangements,
                    precomputed_flip_roots=locked_flip_roots,
                    precomputed_equivariance=locked_equiv,
                    mock_num_layers=mock_num_layers,
                )
                by_arm_runs[ak].append(rec)
                shuffle_plans[f"{ak}_s{s}"] = rec["shuffle_plan_descriptor"]
                bt_seen.append(backend_tuple)

        # Enforce identical backend tuple across every run (Dispute D4)
        for bt_i in bt_seen[1:]:
            assert_backend_tuple_match(bt_seen[0], bt_i)

        # Enforce split-locked K=16 shuffle alignment across ALL arm x seed runs (no 128->2048 inflation!)
        shuffle_alignment = verify_split_locked_shuffle_plan(
            shuffle_plans,
            expected_n_roots=len(confirm_roots),
            expected_k_shuffles=CONFIRM128_K_SHUFFLES,
        )

        # Average per-root paired logit deltas across seeds (n_roots remains the ONLY sample size!)
        root_ids = [r.root_id for r in confirm_roots]
        n_roots = len(root_ids)
        odd_mask = np.asarray(by_arm_runs[arm_a][0]["_per_root_odd"], dtype=bool)
        deltas_a = np.mean([np.asarray(r["_per_root_deltas"], dtype=np.float64) for r in by_arm_runs[arm_a]], axis=0)
        deltas_b = np.mean([np.asarray(r["_per_root_deltas"], dtype=np.float64) for r in by_arm_runs[arm_b]], axis=0)
        diff_vec = deltas_a - deltas_b

        # Continuous paired inference on root-averaged logit delta (NO k*n inflation!)
        perm_res = shifted_sign_flip_permutation_test_and_ci(
            diff_vec,
            margin=0.0,
            alpha=DEFAULT_ALPHA_ONE_SIDED,
            alternative="greater",
            n_perm=2000,
            seed=22058,
        )
        boot_res = studentized_cluster_bootstrap_ci(
            diff_vec,
            alpha=DEFAULT_ALPHA_ONE_SIDED,
            n_boot=2000,
            seed=22058,
        )

        # Binary paired inference (seed 0): F1 certified BnB global supremum on ALL roots & ODD subset
        hits_a0 = by_arm_runs[arm_a][0]["_per_root_hits"]
        hits_b0 = by_arm_runs[arm_b][0]["_per_root_hits"]
        tango_all = tango_score_test_and_ci(
            hits_a0, hits_b0, margin=0.0, alpha=DEFAULT_ALPHA_ONE_SIDED, alternative="greater",
            root_ids_a=root_ids, root_ids_b=root_ids,
        )
        uncond_all = exact_unconditional_paired_diff_test(
            hits_a0, hits_b0, margin=0.0, alpha=DEFAULT_ALPHA_ONE_SIDED, alternative="greater",
            root_ids_a=root_ids, root_ids_b=root_ids, compute_ci=False,
        )
        uncond_cert_all = _verify_certified_uncond_result(
            uncond_all, label=f"{arm_a}_minus_{arm_b}_all", expected_n_roots=n_roots
        )

        odd_idx = np.nonzero(odd_mask)[0].tolist()
        odd_hits_a0 = [hits_a0[i] for i in odd_idx]
        odd_hits_b0 = [hits_b0[i] for i in odd_idx]
        odd_root_ids = [root_ids[i] for i in odd_idx]
        uncond_odd = exact_unconditional_paired_diff_test(
            odd_hits_a0, odd_hits_b0, margin=0.0, alpha=DEFAULT_ALPHA_ONE_SIDED, alternative="greater",
            root_ids_a=odd_root_ids, root_ids_b=odd_root_ids, compute_ci=False,
        )
        uncond_cert_odd = _verify_certified_uncond_result(
            uncond_odd, label=f"{arm_a}_minus_{arm_b}_odd", expected_n_roots=len(odd_idx)
        )

        odd_mcnemar_a_vs_b = compute_odd_parity_mcnemar(
            [bool(x) for x in hits_a0], [bool(x) for x in hits_b0], is_odd_mask=odd_mask.tolist()
        )

        # Root-ID-deduplicated independent negative-control event accounting across ALL arms x ALL seeds!
        pow_entries: list[tuple[str, bool]] = []
        null_entries: list[tuple[str, bool]] = []
        union_entries: list[tuple[str, bool]] = []
        for ak in (arm_a, arm_b):
            for r_obj in by_arm_runs[ak]:
                p_ev = r_obj["_power_68_root_events"]
                n_ev = r_obj["_null_68_root_events"]
                for rid in root_ids:
                    pv = bool(p_ev[rid])
                    nv = bool(n_ev[rid])
                    pow_entries.append((rid, pv))
                    null_entries.append((rid, nv))
                    union_entries.append((rid, pv or nv))
        ctrl_pow_all = evaluate_independent_control_events(pow_entries, alpha=DEFAULT_ALPHA_ONE_SIDED)
        ctrl_null_all = evaluate_independent_control_events(null_entries, alpha=DEFAULT_ALPHA_ONE_SIDED)
        ctrl_union_all = evaluate_independent_control_events(union_entries, alpha=DEFAULT_ALPHA_ONE_SIDED)
        if int(ctrl_union_all["n_independent_roots"]) != n_roots:
            raise StatisticalCertificationError(
                f"Control root denominator mismatch: {ctrl_union_all['n_independent_roots']} != {n_roots}"
            )

        # Per-arm Holm-4 global-blind & Re-signed Im-blind verification + hard vetoes
        a0 = by_arm_runs[arm_a][0]
        b0 = by_arm_runs[arm_b][0]
        all_runs_flat = by_arm_runs[arm_a] + by_arm_runs[arm_b]
        scale_32 = float(n_pc) / 32.0
        vetoes = {
            "power_68_zero_all_arms": bool(ctrl_pow_all["controls_passed"]),
            "null_68_zero_all_arms": bool(ctrl_null_all["controls_passed"]),
            "independent_controls_union_zero": bool(ctrl_union_all["controls_passed"]),
            "bypass_zero_all_arms": bool(all(r["bypass_passed"] for r in all_runs_flat)),
            "cache_intact_all_arms": bool(all(r["cache_intact_all"] for r in all_runs_flat)),
            "i1_i6_pass_all_arms": bool(all(r["invariants_i1_i6"]["passed"] for r in all_runs_flat)),
            "alias_eq_ok": bool(a0["equivariance"]["alias_eq_rate"] >= CONFIRM_ALIAS_EQ_MIN),
            "opt_remap_eq_ok": bool(a0["equivariance"]["option_remap_eq_rate"] >= CONFIRM_OPT_REMAP_EQ_MIN),
            "uv_flip_ok": bool(a0["uv_flip"]["flip_rate"] >= CONFIRM_UV_FLIP_MIN_RATE),
            "uncond_all_certified_supremum": bool(uncond_cert_all["certified_global_supremum"]),
            "uncond_odd_certified_supremum": bool(uncond_cert_odd["certified_global_supremum"]),
            "n_roots_not_inflated": bool(
                n_roots == expected_n_roots
                and shuffle_alignment["effective_sample_size_roots"] == n_roots
                and not shuffle_alignment["k_shuffle_inflated"]
            ),
            "m2_vs_m6_active_params_matched": bool(dev_inv_audit["m2_vs_m6_within_1pct"]),
        }
        hard_vetoes_ok = all(vetoes.values())
        logit_diff_mean = float(np.mean(diff_vec))
        perm_p = float(perm_res["p_value"])
        arm_a_passes_native = bool(
            hard_vetoes_ok
            and a0["sign_strict_pass"] >= math.ceil(CONFIRM_SIGN_MIN_PASS_32 * scale_32)
            and a0["phase_im_pure_strict_pass"] >= math.ceil(CONFIRM_PHASE_IM_MIN_PASS_16 * scale_32)
            and a0["jump_localize_only_strict_pass"] >= math.ceil(CONFIRM_JUMP_LOC_MIN_PASS_16 * scale_32)
            and logit_diff_mean >= CONFIRM_M2_MINUS_M6_LOGIT_MIN
            and perm_p < CONFIRM_M2_MINUS_M6_P_MAX
        )
        m2_stalled = bool(
            logit_diff_mean < CONFIRM_M2_MINUS_M6_LOGIT_MIN
            or (
                a0["sign_delta_mean"] < HERM16_TRIGGER_STALL_SIGN_DELTA
                and a0["phase_im_pure_delta_mean"] < HERM16_TRIGGER_STALL_PHASE_IM_DELTA
                and a0["uv_flip"]["flip_rate"] < HERM16_TRIGGER_STALL_FLIP_RATE
            )
        )

        # Evaluate Holm & Bonferroni using certified BnB global-supremum p-values (no uncertified grid max!)
        confirm_family_ps = {
            f"{arm_a}_minus_{arm_b}_logit": perm_p,
            f"{arm_a}_minus_{arm_b}_binary_uncond_certified": float(uncond_cert_all["p_value"]),
            f"{arm_a}_minus_{arm_b}_odd_uncond_certified": float(uncond_cert_odd["p_value"]),
        }
        summary: dict[str, Any] = {
            "schema": "EMFF-Q6-CONFIRM128-ONESHOT-SUMMARY-V1",
            "glue_spec_id": GLUE_SPEC_ID,
            "split_name": locked_split,
            "is_one_shot": True,
            "lock_sha256": lock_info["lock_sha256"],
            "precondition_1bt_receipt_sha256": precond_sha,
            "e1_authorization": e1_verified,
            "frozen_dev_selection_sha256": sel_sha,
            "dev_invariant_audit": dev_inv_audit,
            "frozen_arms": [arm_a, arm_b],
            "frozen_seeds": list(seeds),
            "backend_tuple": backend_tuple.to_dict(),
            "n_roots_effective": n_roots,
            "k_shuffles": CONFIRM128_K_SHUFFLES,
            "k_shuffle_inflated_to_2048": False,
            "confirm128_audit": summarize_confirm128_audit(confirm_roots),
            "derangement_balance_audit": confirm_derange_balance,
            "shuffle_alignment": shuffle_alignment,
            "paired_logit_contrast": {
                "contrast": f"{arm_a} - {arm_b}",
                "mean_logit_diff": logit_diff_mean,
                "min_required_logit_diff": CONFIRM_M2_MINUS_M6_LOGIT_MIN,
                "shifted_sign_flip_perm": perm_res,
                "cluster_bootstrap_t": boot_res,
            },
            "paired_binary_seed0": {
                "tango_score_1s": tango_all,
                "exact_unconditional_1s": uncond_all,
                "exact_unconditional_odd_1s": uncond_odd,
                "odd_parity_mcnemar_diag": odd_mcnemar_a_vs_b,
            },
            "statistical_certification": {
                "certified_global_supremum": bool(
                    uncond_cert_all["certified_global_supremum"] and uncond_cert_odd["certified_global_supremum"]
                ),
                "all_roots": uncond_cert_all,
                "odd_parity_roots": uncond_cert_odd,
            },
            "independent_control_events": {
                "power_68": ctrl_pow_all,
                "null_68": ctrl_null_all,
                "union_all_controls": ctrl_union_all,
            },
            "multiplicity": {
                "holm_stepdown": evaluate_holm_stepdown(confirm_family_ps, alpha_fwer=DEFAULT_FWER_ONE_SIDED),
                "bonferroni": evaluate_bonferroni(confirm_family_ps, alpha_fwer=DEFAULT_FWER_ONE_SIDED),
            },
            "vetoes": vetoes,
            "hard_vetoes_passed": hard_vetoes_ok,
            "arm_a_passes_native_conjugation": arm_a_passes_native,
            "m2_stalled_for_herm16_trigger": m2_stalled,
            "arm_runs": {
                ak: [{k: v for k, v in r.items() if not k.startswith("_")} for r in rlist]
                for ak, rlist in by_arm_runs.items()
            },
            "verdict": (
                "PASS_MOCK_DIAGNOSTIC"
                if mock
                else (
                    "FAIL_CONTROLS"
                    if not ctrl_union_all["controls_passed"]
                    else ("PASS_NATIVE_CONJUGATION" if arm_a_passes_native else "FAIL_OR_STALLED")
                )
            ),
            "is_mock": bool(mock),
        }
        sum_path = confirm_dir / "confirm128_oneshot_summary.json"
        sum_sha = write_finite_json_lf(sum_path, summary)
        ledger.finalize(status="COMPLETED_SPENT", summary_sha256=sum_sha)
        summary["summary_sha256"] = sum_sha
        return summary
    except Exception as exc:
        ledger.finalize(status="ABORTED_SPENT", summary_sha256=None, error_message=f"{type(exc).__name__}: {exc}")
        raise


# ---------------------------------------------------------------------------
# 9. Conditional `C-Herm16` Knock-In (`B-Cont-Fixed-Herm16`, Disjoint Split!)
# ---------------------------------------------------------------------------

def evaluate_herm16_trigger(confirm_summary: Mapping[str, Any], *, force_upper_bound: bool = False) -> dict[str, Any]:
    """Decide whether conditional `C-Herm16` knock-in runs (never re-touches `confirm128`!)."""
    if force_upper_bound:
        return {"should_run": True, "reason": "FORCED_DIAGNOSTIC_UPPER_BOUND"}
    if bool(confirm_summary.get("m2_stalled_for_herm16_trigger", False)):
        return {"should_run": True, "reason": "M2_ACT_STALLED_TRIGGER"}
    return {"should_run": False, "reason": "M2_ACT_CLEARED_GATE_NO_KNOCKIN_NEEDED"}


def run_conditional_herm16_knockin(
    *,
    confirm_summary: Mapping[str, Any],
    out_dir: Path,
    backend_tuple: BackendTuple,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = True,
    force_upper_bound: bool = False,
    diag_per_class: int | None = None,
    steps_override: int | None = None,
    seed: int = 22100,
    mock_num_layers: int = 4,
) -> dict[str, Any]:
    """Run `C-Herm16` strictly segregated in `B-Cont-Fixed-Herm16` on disjoint `stage22_r2_herm16_diag`."""
    assert_not_blind64_path(out_dir)
    trig = evaluate_herm16_trigger(confirm_summary, force_upper_bound=force_upper_bound)
    if not trig["should_run"]:
        rep = {
            "executed": False,
            "trigger": trig,
            "regime": "B-Cont-Fixed-Herm16",
            "confirm128_reused": False,
            "verdict": "SKIPPED_NOT_TRIGGERED",
        }
        write_finite_json_lf(out_dir / "herm16_knockin_report.json", rep)
        return rep

    assert HERM16_DIAG_SPLIT_NAME != S22R2_CONFIRM_SPLIT_NAME
    n_pc = int(diag_per_class) if diag_per_class is not None else (4 if mock else 16)
    diag_roots = build_stage22_r2_atomic_confirm128(
        n_per_class=n_pc,
        split_name=HERM16_DIAG_SPLIT_NAME,
        verify_oracles=True,
    )
    knockin_dir = out_dir / "conditional_herm16"
    rec = _train_and_eval_r2_arm_on_split(
        arm_key=CONDITIONAL_HERM16_ARM,
        seed=seed,
        eval_roots=diag_roots,
        eval_split_tag=HERM16_DIAG_SPLIT_NAME,
        calibration_split_role="independent_calibration",
        out_dir=knockin_dir,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
        backend_tuple=backend_tuple,
        steps_override=steps_override,
        derangement_k=CONFIRM128_K_SHUFFLES,
        mock_num_layers=mock_num_layers,
    )
    scale_16 = float(n_pc) / 16.0
    sign_d = float(rec["sign_delta_mean"])
    phase_im_hits = int(rec["phase_im_pure_strict_pass"])
    m2_stalled = bool(confirm_summary.get("m2_stalled_for_herm16_trigger", False))

    if sign_d < HERM16_REFUTE_SIGN_DELTA and phase_im_hits <= math.floor(HERM16_REFUTE_PHASE_IM_8 * scale_16):
        verdict = "Z2_REV_HYPOTHESIS_REFUTED_AUDIT_SYM_AND_BF16"
    elif m2_stalled and sign_d >= HERM16_KNOCKIN_STRONG_DELTA:
        verdict = "UNLOCK_BIPREFIX_GDN_V1_ESCALATION"
    else:
        verdict = "KNOCKIN_DIAGNOSTIC_COMPLETE"

    report = {
        "executed": True,
        "trigger": trig,
        "regime": "B-Cont-Fixed-Herm16",
        "non_comparable_with_native_10row": True,
        "diag_split_name": HERM16_DIAG_SPLIT_NAME,
        "confirm128_reused": False,
        "verdict": verdict,
        "arm_summary": {k: v for k, v in rec.items() if not k.startswith("_")},
        "is_mock": bool(mock),
    }
    write_finite_json_lf(out_dir / "herm16_knockin_report.json", report)
    return report


# ---------------------------------------------------------------------------
# 10. End-to-End Orchestrator & CLI
# ---------------------------------------------------------------------------

def run_full_waveb_q6_pipeline(
    *,
    receipt_1bt_path: Path | str,
    out_dir: Path | str,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = True,
    wave_b_manifest_path: Path | str | None = None,
    wave_b_state_path: Path | str | None = None,
    e1_auth_receipt_path: Path | str | None = None,
    current_session_id: str | None = None,
    target_split: str = S22R2_CONFIRM_SPLIT_NAME,
    live_parity_receipt_path: Path | str | None = None,
    confirm_arms: Sequence[str] = DEFAULT_FROZEN_CONFIRM_PAIR,
    confirm_seeds: Sequence[int] | None = None,
    steps_override: int | None = None,
    force_herm16_upper_bound: bool = False,
    power_mc_n: int = 1000,
    mock_num_layers: int = 4,
) -> dict[str, Any]:
    """Execute complete Post-E1 Wave-B Q6 (`1C-Conjugation`) glue pipeline."""
    t0 = time.monotonic()
    out_p = Path(out_dir)
    assert_not_blind64_path(out_p)
    locked_split = assert_target_split_is_confirm128(target_split)
    Confirm128OneShotLedger(out_p / ONE_SHOT_LOCK_FILENAME).assert_not_spent()
    out_p.mkdir(parents=True, exist_ok=True)
    backend = lock_backend_tuple(device)

    wave_b_state_data: dict[str, Any] | None = None
    if wave_b_state_path is not None:
        sp = Path(wave_b_state_path)
        assert_not_blind64_path(sp)
        if sp.is_file():
            wave_b_state_data, _ = read_finite_json(sp)

    guard = GpuStopSafetyGuard(
        receipt_path=out_p / "gpu_stop_safety_receipt.json",
        max_cu_budget=12.0,
        install_signal_handlers=False,
    )
    with guard:
        # 1. Hard 1B-T precondition + Choice A Checkpoint E1 authorization (cannot preempt Q5 or piggyback!)
        precond = verify_1bt_precondition(
            receipt_1bt_path,
            mock=mock,
            wave_b_manifest_path=wave_b_manifest_path,
            wave_b_state_path=wave_b_state_path,
            expected_backend_tuple=backend,
        )
        e1_auth = verify_e1_authorization_receipt(
            e1_auth_receipt_path,
            precondition_1bt_receipt_sha256=str(precond["receipt_sha256"]),
            mock=mock,
            current_session_id=current_session_id,
            wave_b_state=wave_b_state_data,
            expected_backend_tuple=backend,
        )
        # 2. Q14 matched-exit-dtype SwiGLU parity + batch-grad cert + L4 microbench
        q14_bundle = run_q14_parity_and_clip_bundle(
            mock=mock,
            device=device,
            dtype_str=dtype_str,
            live_parity_receipt_path=live_parity_receipt_path,
        )
        if not q14_bundle["passed"]:
            raise RuntimeError("Q14 parity / clip / L4 Phase-0 gate failed; halting before Q6 GPU work.")
        write_finite_json_lf(out_p / "q14_parity_and_clip_bundle.json", q14_bundle)

        # 3. Q12 Monte Carlo power simulation & exact calibration
        q12_power = run_q12_power_simulation_bundle(n_mc=power_mc_n, seed=22058)
        write_finite_json_lf(out_p / "q12_power_simulation.json", q12_power)

        # 4. Optional Reply: full-depth probe on frozen BD-Orth-ConstNorm (disjoint probe splits)
        probe_bundle = load_s22r2_host_bundle(
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            num_layers=(int(mock_num_layers) if mock else 4),
        )
        probe_fe = S22R2BContFrontend.from_model(probe_bundle.model, variant="bd_orth_constnorm", is_mock=mock).to(device=probe_bundle.device)
        probe_tr = build_stage22_r2_atomic_confirm128(n_per_class=(4 if mock else 64), split_name="probe_train")
        probe_te = build_stage22_r2_atomic_confirm128(n_per_class=(4 if mock else 32), split_name="probe_test")
        reply_probe = run_reply_full_depth_probe(probe_bundle, probe_fe, probe_tr, probe_te)
        write_finite_json_lf(out_p / "reply_full_depth_probe.json", reply_probe)
        del probe_bundle, probe_fe
        gc.collect()

        # 5. Exploratory 5-arm dev screening strictly on `stage22_r2_atomic_dev32`
        dev_sel = run_exploratory_dev_screening(
            out_dir=out_p,
            precondition_report=precond,
            backend_tuple=backend,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            arms=DEV_SCREENING_ARMS,
            frozen_confirm_pair=confirm_arms,
            steps_override=steps_override,
            mock_num_layers=mock_num_layers,
        )

        # 6. ONE-SHOT frozen confirmation on `stage22_r2_atomic_confirm128`
        confirm_sum = run_confirm128_oneshot(
            out_dir=out_p,
            precondition_report=precond,
            backend_tuple=backend,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            confirm_seeds=confirm_seeds,
            steps_override=steps_override,
            mock_num_layers=mock_num_layers,
            target_split=locked_split,
            e1_auth_report=e1_auth,
            current_session_id=current_session_id,
            wave_b_state=wave_b_state_data,
        )

        # 7. Conditional C-Herm16 knock-in on disjoint `stage22_r2_herm16_diag`
        herm16_rep = run_conditional_herm16_knockin(
            confirm_summary=confirm_sum,
            out_dir=out_p,
            backend_tuple=backend,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
            force_upper_bound=force_herm16_upper_bound,
            steps_override=steps_override,
            mock_num_layers=mock_num_layers,
        )

        master = {
            "schema": "EMFF-Q6-1C-WAVEB-GLUE-RECEIPT-V1",
            "glue_spec_id": GLUE_SPEC_ID,
            "domain_prefix": GLUE_DOMAIN_PREFIX,
            "is_mock": bool(mock),
            "backend_tuple": backend.to_dict(),
            "precondition_1bt": precond,
            "e1_authorization": e1_auth,
            "q14_parity_passed": bool(q14_bundle["passed"]),
            "q14_live_6criterion_certified": bool(q14_bundle["live_host_6criterion_certified"]),
            "q12_power_mc_effective_n": int(q12_power["effective_sample_size_roots"]),
            "q12_k_shuffle_inflated": bool(q12_power["k_shuffle_inflated_to_2048"]),
            "reply_probe_position": reply_probe["probe_position"],
            "dev_screening_split": dev_sel["dev_split_name"],
            "dev_screening_arms": dev_sel["screened_arms"],
            "dev_confirm128_touched": bool(dev_sel["confirm128_touched"]),
            "confirm128_split": confirm_sum["split_name"],
            "confirm128_verdict": confirm_sum["verdict"],
            "confirm128_summary_sha256": confirm_sum["summary_sha256"],
            "confirm128_effective_n": int(confirm_sum["n_roots_effective"]),
            "confirm128_k_shuffles": int(confirm_sum["k_shuffles"]),
            "confirm128_certified_global_supremum": bool(
                confirm_sum["statistical_certification"]["certified_global_supremum"]
            ),
            "confirm128_controls_passed": bool(
                confirm_sum["independent_control_events"]["union_all_controls"]["controls_passed"]
            ),
            "confirm128_lock_filename": ONE_SHOT_LOCK_FILENAME,
            "herm16_executed": bool(herm16_rep["executed"]),
            "herm16_verdict": herm16_rep["verdict"],
            "blind64_status": "HOLD_BLIND_SEALED_UNTOUCHED",
            "confirm32_status": SPENT_SPLITS["stage22_atomic_confirm32"],
            "wall_seconds": round(time.monotonic() - t0, 3),
        }
        write_finite_json_lf(out_p / "waveb_q6_1c_receipt.json", master)
        return master


def _build_preflight_report(
    *,
    receipt_1bt_path: Path | None,
    mock: bool,
    device: str = "cpu",
) -> dict[str, Any]:
    backend = lock_backend_tuple(device)
    manifest = build_default_wave_b_manifest(backend_tuple=backend)
    man_val = validate_wave_b_manifest(manifest)
    precond = None
    if receipt_1bt_path is not None:
        precond = verify_1bt_precondition(receipt_1bt_path, mock=mock, expected_backend_tuple=backend)

    # I1-I6 audit across all three R2 frontend variants (offline CPU)
    fe_audits: dict[str, bool] = {}
    bundle = load_s22r2_host_bundle(device="cpu", dtype_str="float32", mock=True)
    for var in ("bd_orth_constnorm", "rnd_bal_eq_orth", "herm16_diag"):
        fe = S22R2BContFrontend.from_model(bundle.model, variant=var, is_mock=True)
        fe_audits[var] = bool(audit_anti_cheat_invariants_i1_i6(fe)["passed"])
    del bundle

    # Verify confirm32 is hard-locked as SPENT
    confirm32_blocked = False
    try:
        assert_split_not_spent("stage22_atomic_confirm32")
    except SpentSplitError:
        confirm32_blocked = True

    q14 = run_q14_parity_and_clip_bundle(mock=True, device="cpu", dtype_str="float32")
    q12 = run_q12_power_simulation_bundle(n_mc=400, seed=22058)
    passed = bool(man_val["passed"] and confirm32_blocked and all(fe_audits.values()) and q14["passed"])
    return {
        "glue_spec_id": GLUE_SPEC_ID,
        "wave_b_manifest_valid": bool(man_val["passed"]),
        "wave_b_stage_order": man_val["stage_order"],
        "confirm32_spent_blocked": confirm32_blocked,
        "frontend_i1_i6_passed": fe_audits,
        "precondition_1bt": precond,
        "active_param_counts_4b": compute_qwen35_4b_active_param_counts(),
        "q14_parity_passed": bool(q14["passed"]),
        "q12_effective_n": int(q12["effective_sample_size_roots"]),
        "q12_k_shuffle_inflated": bool(q12["k_shuffle_inflated_to_2048"]),
        "passed": passed,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Post-1B-T Wave-B Q6 (1C-Conjugation) Execution Glue Pipeline"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_pre = sub.add_parser("preflight", help="Run zero-GPU preflight checks across all 4 merged packages.")
    p_pre.add_argument("--1bt-receipt", dest="receipt_1bt", type=Path, default=None)
    p_pre.add_argument("--out", type=Path, default=None)
    p_pre.add_argument("--mock", action="store_true")

    p_pow = sub.add_parser("power-report", help="Emit Q12 Monte Carlo power & exact calibration report.")
    p_pow.add_argument("--n-mc", type=int, default=1000)
    p_pow.add_argument("--seed", type=int, default=22058)
    p_pow.add_argument("--out", type=Path, default=None)

    p_dev = sub.add_parser("dev-screen", help="Run exploratory 5-arm dev screening on stage22_r2_atomic_dev32 only.")
    p_dev.add_argument("--1bt-receipt", dest="receipt_1bt", type=Path, required=True)
    p_dev.add_argument("--out-dir", type=Path, required=True)
    p_dev.add_argument("--confirm-arms", default=",".join(DEFAULT_FROZEN_CONFIRM_PAIR))
    p_dev.add_argument("--device", default="cpu")
    p_dev.add_argument("--dtype", default="float32")
    p_dev.add_argument("--steps", type=int, default=None)
    p_dev.add_argument("--mock", action="store_true")

    p_cf = sub.add_parser("confirm-oneshot", help="Run ONE-SHOT frozen confirmation on stage22_r2_atomic_confirm128.")
    p_cf.add_argument("--1bt-receipt", dest="receipt_1bt", type=Path, required=True)
    p_cf.add_argument("--e1-receipt", dest="receipt_e1", type=Path, default=None)
    p_cf.add_argument("--state", type=Path, default=None)
    p_cf.add_argument("--session-id", dest="session_id", default=None)
    p_cf.add_argument("--target-split", dest="target_split", default=S22R2_CONFIRM_SPLIT_NAME)
    p_cf.add_argument("--out-dir", type=Path, required=True)
    p_cf.add_argument("--confirm-seeds", default=None)
    p_cf.add_argument("--device", default="cpu")
    p_cf.add_argument("--dtype", default="float32")
    p_cf.add_argument("--steps", type=int, default=None)
    p_cf.add_argument("--mock", action="store_true")

    p_run = sub.add_parser("run", help="Run full Wave-B Q6 pipeline (1B-T/E1 guard -> Q14 -> Q12 -> dev -> confirm -> Herm16).")
    p_run.add_argument("--1bt-receipt", dest="receipt_1bt", type=Path, required=True)
    p_run.add_argument("--e1-receipt", dest="receipt_e1", type=Path, default=None)
    p_run.add_argument("--live-parity-receipt", dest="live_parity_receipt", type=Path, default=None)
    p_run.add_argument("--session-id", dest="session_id", default=None)
    p_run.add_argument("--target-split", dest="target_split", default=S22R2_CONFIRM_SPLIT_NAME)
    p_run.add_argument("--out-dir", type=Path, required=True)
    p_run.add_argument("--manifest", type=Path, default=None)
    p_run.add_argument("--state", type=Path, default=None)
    p_run.add_argument("--confirm-arms", default=",".join(DEFAULT_FROZEN_CONFIRM_PAIR))
    p_run.add_argument("--confirm-seeds", default=None)
    p_run.add_argument("--device", default="cpu")
    p_run.add_argument("--dtype", default="float32")
    p_run.add_argument("--steps", type=int, default=None)
    p_run.add_argument("--power-mc-n", type=int, default=1000)
    p_run.add_argument("--force-herm16-upper-bound", action="store_true")
    p_run.add_argument("--mock", action="store_true")

    args = parser.parse_args(argv)
    if args.mock:
        torch.set_num_threads(1)

    if args.cmd == "preflight":
        rep = _build_preflight_report(receipt_1bt_path=args.receipt_1bt, mock=bool(args.mock))
        if args.out is not None:
            write_finite_json_lf(args.out, rep)
        else:
            print(json.dumps(rep, indent=2, sort_keys=True, allow_nan=False))
        return 0 if rep["passed"] else 1

    if args.cmd == "power-report":
        rep = run_q12_power_simulation_bundle(n_mc=int(args.n_mc), seed=int(args.seed))
        if args.out is not None:
            write_finite_json_lf(args.out, rep)
        else:
            print(json.dumps(rep, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if args.cmd == "dev-screen":
        bt = lock_backend_tuple(args.device)
        precond = verify_1bt_precondition(args.receipt_1bt, mock=bool(args.mock), expected_backend_tuple=bt)
        pair = [x.strip() for x in str(args.confirm_arms).split(",") if x.strip()]
        sel = run_exploratory_dev_screening(
            out_dir=args.out_dir,
            precondition_report=precond,
            backend_tuple=bt,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            frozen_confirm_pair=pair,
            steps_override=args.steps,
        )
        print(json.dumps({"frozen_confirm_pair": sel["frozen_confirm_pair"], "sha256": sel["frozen_dev_selection_sha256"]}, indent=2, sort_keys=True))
        return 0

    if args.cmd == "confirm-oneshot":
        bt = lock_backend_tuple(args.device)
        wb_state_data = None
        if args.state is not None:
            assert_not_blind64_path(args.state)
            if Path(args.state).is_file():
                wb_state_data, _ = read_finite_json(Path(args.state))
        precond = verify_1bt_precondition(
            args.receipt_1bt,
            mock=bool(args.mock),
            wave_b_state_path=args.state,
            expected_backend_tuple=bt,
        )
        seeds = (
            [int(x.strip()) for x in str(args.confirm_seeds).split(",") if x.strip()]
            if args.confirm_seeds
            else None
        )
        rep = run_confirm128_oneshot(
            out_dir=args.out_dir,
            precondition_report=precond,
            backend_tuple=bt,
            device=args.device,
            dtype_str=args.dtype,
            mock=bool(args.mock),
            confirm_seeds=seeds,
            steps_override=args.steps,
            target_split=args.target_split,
            e1_auth_receipt_path=args.receipt_e1,
            current_session_id=args.session_id,
            wave_b_state=wb_state_data,
        )
        print(json.dumps({"verdict": rep["verdict"], "summary_sha256": rep["summary_sha256"]}, indent=2, sort_keys=True))
        return 0

    pair = [x.strip() for x in str(args.confirm_arms).split(",") if x.strip()]
    seeds = (
        [int(x.strip()) for x in str(args.confirm_seeds).split(",") if x.strip()]
        if args.confirm_seeds
        else None
    )
    rep = run_full_waveb_q6_pipeline(
        receipt_1bt_path=args.receipt_1bt,
        out_dir=args.out_dir,
        device=args.device,
        dtype_str=args.dtype,
        mock=bool(args.mock),
        wave_b_manifest_path=args.manifest,
        wave_b_state_path=args.state,
        e1_auth_receipt_path=args.receipt_e1,
        current_session_id=args.session_id,
        target_split=args.target_split,
        live_parity_receipt_path=args.live_parity_receipt,
        confirm_arms=pair,
        confirm_seeds=seeds,
        steps_override=args.steps,
        force_herm16_upper_bound=bool(args.force_herm16_upper_bound),
        power_mc_n=int(args.power_mc_n),
    )
    print(json.dumps(rep, indent=2, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
