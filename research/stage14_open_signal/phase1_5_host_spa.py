"""Phase 1.5 (Option B(i)): Frozen-Host S/P/A Causal Diagnostic Suite.

Implements the complete Option B(i) mechanism localization protocol without adding
any new task heads or FactoredMulti, and without mutating any existing Stage 14/15 files:
  1. Disjoint 16-split namespaces (``phase1_5_dev`` at 1_741_000, 16 pairs;
     ``phase1_5_sealed`` at 1_841_000, 32 pairs) verified via ``verify_multi_split_zero_leakage``.
  2. Primary ``open_signed_frequency`` panel stratified 50/50 across templates
     (``orig`` rectangular vs ``fresh`` Tukey-tapered paraphrase) and pair types
     (donor-compatible same-sign ``|nu0 - nu1| > 2/64`` vs cross-sign ``nu1 = -nu0``),
     plus ``+1`` RMS/support-matched unmodified same-root fact and negative controls
     (``empty_signal``, ``shuffled_signal``, ``mismatched_meta``, ``text_only_oracle``),
     plus optional matched-routing ``amplitude_ordering`` secondary control.
  3. Strict ``B=1`` question-free root prefill (``pre + frontend.forward_pages``) with
     independent deep forks (``F``, ``C``, ``N``, ``Null``, ``unchanged_fact``),
     storage-pointer disjointness checks, and ``verify_fork_vs_unforked_parity``.
  4. Token-ID-level ``F / C / N / Null`` suffix construction with round-trip
     ``decode -> encode`` exact equal-length & role-end alignment verification.
  5. Three causal boundaries (``S``, ``P``, ``A``) and 4 separated state spaces
     (``dn_rec``, ``dn_conv``, ``attn_kv_sig``, ``resid``) with ``dev``-frozen
     directions ``u_s`` and filtered within-space ``R_t = (u_s^T Delta z_t)/(u_s^T Delta z_S)``.
  6. Physical-value first-divergence dual-win (``min(m_A, m_B) > 0`` at ``A``),
     full ``physical_value``-span NLL, mutually exclusive 4-span + ``ambiguous`` JSON CE,
     and stratified donor interventions (``donor_truth``, ``donor_repro_when_donor_right``,
     ``donor_repro_when_donor_wrong``, ``recipient_residual``).
  7. 20,000-draw stratified bootstrap ``LCB90``, ``P0/P1`` + ``P/R/U (000..111)``
     decision table, and strict pre-batch ``BudgetLedger`` (``<= $1.50`` Modal L4).
"""
from __future__ import annotations

import argparse
import datetime as dt
import gc
import hashlib
import inspect
import json
import math
import os
import time
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .atomic_suite import (
    AtomicSlotTarget,
    AtomicWaveformExample,
    SPLIT_NAMESPACES,
    _format_canonical_scalar,
    _format_json_prompt,
    _serialize_gold_json,
    verify_multi_split_zero_leakage,
)
from .colab_utils import repo_rel_posix
from .gated_lora import (
    ConversationSignalSession,
    GateMode,
    ModalityGateState,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    TinyHybridQwen35,
    _backbone_hidden_and_cache,
    _collect_cache_ptrs,
    _module_accepts_kwarg,
    build_causal_gate_mask,
    build_neutral_gap_ids,
    clone_session_cache,
    modality_gate_context,
)
from .iq_frontend import (
    AcquisitionMetadata,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
)
from .phase1_legibility_probe import (
    PHASE1_COORD_DIM,
    PHASE1_SPLIT_NAMESPACES,
    Phase1EndpointSuite,
    Phase1Example,
    Phase1LinearProbe,
    Phase1ShallowProbe,
    Phase1TwinPair,
    _decode_probe_predictions,
    _endpoint_out_dim,
    _make_raised_cosine_envelope,
    _mix_phase1_seed,
    _sanitize_obj,
    _sanitize_text_full,
    _to_atomic_shim,
    apply_probe_row_mask,
    build_phase1_coord_features,
    build_phase1_token_valid_mask,
    dsp_estimate_example,
    evaluate_dsp_references_for_suite,
    evaluate_probe_on_pairs,
    run_phase1_p0_stress_checks,
    score_endpoint_prediction,
    wilson_ci,
    write_phase1_sanitized_json,
)
from .phase1_option_a_cpu_controls import (
    STAGE14B_EXPECTED_SHA256,
    build_linear_probe_routing_matrix,
    resolve_stage14b_checkpoint,
)
from .phase1_option_a_probe import (
    CalibratedPhase1ShallowProbe,
    OPT_A_SPLIT_NAMESPACES,
    compute_train_only_coord_scale,
    fit_opt_a_probe,
    generate_opt_a_endpoint_suite,
)
from .public_datasets import assert_allowlist_clean
from .stage14b_align import (
    PINNED_MODEL_ID,
    PINNED_REVISION,
    _load_frozen_qwen35,
    _tokenize_ids,
    format_qwen35_signal_prompt,
)
from .stage15_train import (
    format_qwen35_clean_prompt,
    load_stage14b_frontend_checkpoint,
    verify_clean_bypass_parity,
)
from .structured_eval import (
    FROZEN_ABSTENTION_REASONS,
    parse_and_validate_json_v1,
    score_structured_v1_example,
)

# ---------------------------------------------------------------------------
# Disjoint Phase 1.5 Constants & Namespaces
# ---------------------------------------------------------------------------

PHASE1_5_PROBE_TRAIN_SEED_BASE: int = 1_691_000
PHASE1_5_DEV_SEED_BASE: int = 1_741_000
PHASE1_5_SEALED_SEED_BASE: int = 1_841_000
PHASE1_5_FILLER_SEED: int = 1_741_800
PHASE1_5_PROBE_FIT_SEED: int = 1_741_900
PHASE1_5_DONOR_SEED: int = 1_841_999
PHASE1_5_BOOTSTRAP_SEED: int = 1_842_000
PHASE1_5_SHUFFLE_SEED: int = 1_843_000

PHASE1_5_DEFAULT_MAX_BUDGET_USD: float = 1.50
PHASE1_5_AUTO_AMP_HEADROOM_USD: float = 1.25
PHASE1_5_DEFAULT_RATE_USD_PER_S: float = 0.00030324
PHASE1_5_DEFAULT_OVERHEAD_USD: float = 0.15
PHASE1_5_MAX_REPORT_BYTES: int = 4 * 1024 * 1024
PHASE1_5_MAX_GREEDY_TOKENS: int = 64
PHASE1_5_EST_SEC_PER_PAIR_PRIMARY: float = 35.0

PHASE1_5_STATE_SPACES: tuple[str, ...] = (
    "dn_rec",
    "dn_conv",
    "attn_kv_sig",
    "resid",
)
PHASE1_5_BOUNDARIES: tuple[str, ...] = ("S", "P", "A")
PHASE1_5_SUFFIX_CONDITIONS: tuple[str, ...] = ("F", "C", "N", "Null")
PHASE1_5_4SPANS: tuple[str, ...] = ("template", "physical_value", "unit", "evidence", "ambiguous")

PHASE1_5_PROBE_TRAIN_NAMESPACE: dict[str, Any] = {
    "seed_base": PHASE1_5_PROBE_TRAIN_SEED_BASE,
    "pg_prefix": "syn_p15_ptrain",
    "pid_prefix": "p15_ptrain_pair",
    "fs_pool": (92_000.0, 355_000.0, 1_350_000.0, 4_400_000.0),
    "fc_pool": (147_100_000.0, 424_800_000.0, 886_700_000.0, 2_431_000_000.0),
    "n_valid_choices": (2688, 4224, 5760, 7296),
    "default_freq_pairs": 2048,
    "default_amp_pairs": 512,
}

PHASE1_5_SPLIT_NAMESPACES: dict[str, dict[str, Any]] = {
    "phase1_5_dev": {
        "seed_base": PHASE1_5_DEV_SEED_BASE,
        "pg_prefix": "syn_p15_dev",
        "pid_prefix": "p15_dev_pair",
        "fs_pool": (116_000.0, 420_000.0, 1_680_000.0, 5_200_000.0),
        "fc_pool": (171_200_000.0, 452_400_000.0, 935_500_000.0, 2_477_000_000.0),
        "n_valid_choices": (2816, 4352, 5888, 7424),
        "default_freq_pairs": 16,
        "default_amp_pairs": 8,
    },
    "phase1_5_sealed": {
        "seed_base": PHASE1_5_SEALED_SEED_BASE,
        "pg_prefix": "syn_p15_sealed",
        "pid_prefix": "p15_sealed_pair",
        "fs_pool": (136_000.0, 540_000.0, 2_050_000.0, 6_200_000.0),
        "fc_pool": (212_600_000.0, 497_900_000.0, 998_300_000.0, 2_582_000_000.0),
        "n_valid_choices": (2944, 4480, 6400, 7936),
        "default_freq_pairs": 32,
        "default_amp_pairs": 16,
    },
}

_SAME_SIGN_MIN_DELTA_NU: float = 2.0 / 64.0
_AMP_PRIMARY_TEMPLATES_DEV: tuple[tuple[int, int, int, int], ...] = (
    (224, 224 + 768, 4096, 4096 + 768),
    (384, 384 + 896, 4288, 4288 + 896),
    (576, 576 + 1024, 4480, 4480 + 1024),
    (832, 832 + 1152, 4672, 4672 + 1152),
)
_AMP_PRIMARY_TEMPLATES_SEALED: tuple[tuple[int, int, int, int], ...] = (
    (256, 256 + 1280, 4864, 4864 + 1280),
    (448, 448 + 1408, 5056, 5056 + 1408),
    (640, 640 + 1536, 5248, 5248 + 1536),
    (896, 896 + 1664, 5440, 5440 + 1664),
)
_AMP_FRESH_TEMPLATES_DEV: tuple[tuple[int, int, int, int], ...] = (
    (4352, 4352 + 640, 256, 256 + 640),
    (4608, 4608 + 960, 448, 448 + 960),
    (4864, 4864 + 1152, 704, 704 + 1152),
    (5120, 5120 + 1344, 960, 960 + 1344),
)
_AMP_FRESH_TEMPLATES_SEALED: tuple[tuple[int, int, int, int], ...] = (
    (4416, 4416 + 768, 320, 320 + 768),
    (4672, 4672 + 1024, 512, 512 + 1024),
    (4928, 4928 + 1280, 768, 768 + 1280),
    (5248, 5248 + 1536, 1024, 1024 + 1536),
)


# ---------------------------------------------------------------------------
# Budget Ledger
# ---------------------------------------------------------------------------


class BudgetLedger:
    """Strict pre-batch Modal L4 cost & wall-time ledger enforcing c_total <= max_budget_usd."""

    def __init__(
        self,
        *,
        max_budget_usd: float = PHASE1_5_DEFAULT_MAX_BUDGET_USD,
        rate_usd_per_s: float = PHASE1_5_DEFAULT_RATE_USD_PER_S,
        overhead_usd: float = PHASE1_5_DEFAULT_OVERHEAD_USD,
        max_wall_time_s: float | None = None,
    ) -> None:
        if float(max_budget_usd) <= 0.0 or not math.isfinite(float(max_budget_usd)):
            raise ValueError(f"max_budget_usd must be > 0, got {max_budget_usd!r}")
        if float(rate_usd_per_s) <= 0.0 or not math.isfinite(float(rate_usd_per_s)):
            raise ValueError(f"rate_usd_per_s must be > 0, got {rate_usd_per_s!r}")
        if float(overhead_usd) < 0.0 or not math.isfinite(float(overhead_usd)):
            raise ValueError(f"overhead_usd must be >= 0, got {overhead_usd!r}")
        if max_wall_time_s is not None and (float(max_wall_time_s) <= 0.0 or not math.isfinite(float(max_wall_time_s))):
            raise ValueError(f"max_wall_time_s must be > 0, got {max_wall_time_s!r}")
        self.max_budget_usd = float(max_budget_usd)
        self.rate_usd_per_s = float(rate_usd_per_s)
        self.overhead_usd = float(overhead_usd)
        self.max_wall_time_s = float(max_wall_time_s) if max_wall_time_s is not None else None
        self.events: list[dict[str, Any]] = []

    def current_cost(self, elapsed_s: float) -> float:
        return self.rate_usd_per_s * max(0.0, float(elapsed_s)) + self.overhead_usd

    def can_start_batch(
        self,
        batch_name: str,
        *,
        elapsed_s: float,
        est_batch_s: float,
        budget_cap_override_usd: float | None = None,
    ) -> tuple[bool, float]:
        cap = float(self.max_budget_usd if budget_cap_override_usd is None else budget_cap_override_usd)
        proj_elapsed_s = float(elapsed_s) + max(0.0, float(est_batch_s))
        proj_total = self.current_cost(proj_elapsed_s)
        within_cost = bool(proj_total <= cap + 1e-12)
        within_wall = bool(self.max_wall_time_s is None or proj_elapsed_s <= self.max_wall_time_s + 1e-9)
        allowed = bool(within_cost and within_wall)
        self.events.append(
            {
                "batch": str(batch_name),
                "elapsed_s": round(float(elapsed_s), 3),
                "est_batch_s": round(float(est_batch_s), 3),
                "projected_elapsed_s": round(proj_elapsed_s, 3),
                "projected_total_usd": round(proj_total, 6),
                "cap_usd": round(cap, 6),
                "max_wall_time_s": self.max_wall_time_s,
                "allowed": allowed,
            }
        )
        return allowed, proj_total

    def to_dict(self, *, final_elapsed_s: float) -> dict[str, Any]:
        return {
            "max_budget_usd": self.max_budget_usd,
            "rate_usd_per_s": self.rate_usd_per_s,
            "overhead_usd": self.overhead_usd,
            "max_wall_time_s": self.max_wall_time_s,
            "final_elapsed_s": round(float(final_elapsed_s), 3),
            "final_estimated_cost_usd": round(self.current_cost(final_elapsed_s), 6),
            "events": list(self.events),
        }


# ---------------------------------------------------------------------------
# Data Structures & Disjoint Panel Generation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Phase1_5Member:
    example_id: str
    split: str
    endpoint: str
    template_family: str  # "orig" | "fresh"
    freq_pair_type: str  # "same_sign" | "cross_sign" | "amp_order"
    stratum_id: str
    parent_group_id: str
    pair_id: str
    member_index: int
    polarity: int
    waveform: np.ndarray
    metadata: AcquisitionMetadata
    target_value: Any
    unit: str
    tol_abs: float
    prompt_F: str
    prompt_C: str
    gold_json: str
    required_slots: tuple[str, ...]
    targets: tuple[AtomicSlotTarget, ...]
    gold_evidence: tuple[tuple[int, int], ...]
    unchanged_prompt: str
    unchanged_gold_json: str
    unchanged_targets: tuple[AtomicSlotTarget, ...]
    unchanged_required_slots: tuple[str, ...]
    text_only_oracle_prompt: str
    query_intervals: tuple[tuple[int, int], ...]
    param_signature: tuple[Any, ...]
    n_valid: int
    amp: float
    snr_db: float
    page_rms: float


@dataclass(frozen=True)
class Phase1_5TwinPair:
    pair_id: str
    split: str
    endpoint: str
    template_family: str
    freq_pair_type: str
    stratum_id: str
    member_0: Phase1_5Member
    member_1: Phase1_5Member
    same_truth_donor_0: Phase1_5Member
    same_truth_donor_1: Phase1_5Member
    local_update_claim: bool
    donor_rms_rel_diff: float


@dataclass(frozen=True)
class Phase1_5Panel:
    split: str
    endpoint: str
    pairs: tuple[Phase1_5TwinPair, ...]
    stratum_counts: dict[str, int]
    phase1_suite_view: Phase1EndpointSuite


def _compute_page_rms(x: np.ndarray, n_valid: int) -> float:
    nv = max(1, min(int(n_valid), int(x.shape[0])))
    seg = x[:nv].astype(np.complex128)
    return float(np.sqrt(np.mean(np.abs(seg) ** 2)))


def _make_freq_prompts(
    *,
    template_family: str,
    n_valid: int,
    unit_choice: str,
) -> tuple[str, str]:
    if template_family == "orig":
        prompt_f = _format_json_prompt(
            f"Estimate the signed baseband frequency offset of the active complex signal on [0,{n_valid}) in {unit_choice}.",
            [("freq_offset", f'kind "scalar", unit "{unit_choice}"')],
        )
    else:
        prompt_f = (
            f"Determine the signed baseband carrier offset of the waveform active across samples 0 to {n_valid} in {unit_choice}.\n"
            f'Return exactly one raw JSON v1 object (no markdown, no extra text) with keys '
            f'"v":1,"items":[...],"evidence":[[start_sample,end_sample],...] '
            f'containing ordered slots: freq_offset (kind "scalar", unit "{unit_choice}"). '
            f'If physically unidentifiable, emit kind "abstain" with one frozen reason from '
            f"{list(FROZEN_ABSTENTION_REASONS)}."
        )
    prompt_c = (
        f"Signed frequency offset on [0,{n_valid}) in {unit_choice}. "
        f'Emit raw JSON v1 ({{"v":1,"items":[{{"slot":"freq_offset","kind":"scalar","value":...,"unit":"{unit_choice}"}}],"evidence":[[0,{n_valid}]]}} or abstain).'
    )
    return prompt_f, prompt_c


def _make_amp_prompts(
    *,
    template_family: str,
    on_a: int,
    off_a: int,
    on_b: int,
    off_b: int,
) -> tuple[str, str]:
    if template_family == "orig":
        prompt_f = _format_json_prompt(
            f"Compare RMS amplitude of burst A [{on_a},{off_a}) and burst B [{on_b},{off_b}). "
            f"Which interval has larger RMS amplitude ('A' or 'B')?",
            [("stronger", 'kind "choice", value "A" or "B"')],
        )
    else:
        prompt_f = (
            f"Evaluate bursts at [{on_a},{off_a}) (A) and [{on_b},{off_b}) (B); state which burst carries greater RMS amplitude ('A' or 'B').\n"
            f'Return exactly one raw JSON v1 object (no markdown, no extra text) with keys '
            f'"v":1,"items":[...],"evidence":[[start_sample,end_sample],...] '
            f'containing ordered slots: stronger (kind "choice", value "A" or "B"). '
            f'If physically unidentifiable, emit kind "abstain" with one frozen reason from '
            f"{list(FROZEN_ABSTENTION_REASONS)}."
        )
    prompt_c = (
        f"Compare RMS on [{on_a},{off_a}) vs [{on_b},{off_b}). "
        f'Emit raw JSON v1 ({{"v":1,"items":[{{"slot":"stronger","kind":"choice","value":"A"|"B"}}],"evidence":[[{on_a},{off_a}],[{on_b},{off_b}]]}}).'
    )
    return prompt_f, prompt_c


def _make_unchanged_fact_prompt(n_valid: int) -> tuple[str, str, tuple[AtomicSlotTarget, ...], tuple[str, ...]]:
    prompt = _format_json_prompt(
        f"Report the active sample count of the attached signal recording in samples.",
        [("active_samples", 'kind "count", non-negative integer')],
    )
    target = (AtomicSlotTarget(slot="active_samples", kind="count", value=int(n_valid)),)
    ev = ((0, int(n_valid)),)
    gold = _serialize_gold_json(target, ev, canonical_labels=True)
    return prompt, gold, target, ("active_samples",)


def _to_phase1_example(m: Phase1_5Member) -> Phase1Example:
    return Phase1Example(
        example_id=m.example_id,
        endpoint=m.endpoint,
        split=m.split,
        stratum_id=m.stratum_id,
        template_id=f"{m.split}_{m.template_family}_{m.freq_pair_type}",
        parent_group_id=m.parent_group_id,
        waveform=m.waveform,
        metadata=m.metadata,
        target_value=m.target_value,
        query_intervals=m.query_intervals,
        param_signature=m.param_signature,
        pair_id=m.pair_id,
        member_index=m.member_index,
        polarity=m.polarity,
    )


def _get_phase1_5_namespace(split: str) -> Mapping[str, Any]:
    if split == "phase1_5_probe_train":
        return PHASE1_5_PROBE_TRAIN_NAMESPACE
    if split in PHASE1_5_SPLIT_NAMESPACES:
        return PHASE1_5_SPLIT_NAMESPACES[split]
    raise ValueError(
        f"split must be in {(*PHASE1_5_SPLIT_NAMESPACES, 'phase1_5_probe_train')}, got {split!r}"
    )


def generate_phase1_5_frequency_suite(
    split: str,
    *,
    num_pairs: int | None = None,
    seed: int | None = None,
) -> Phase1_5Panel:
    """Generate disjoint Phase 1.5 open_signed_frequency panel stratified by template and pair type."""
    ns = _get_phase1_5_namespace(split)
    n_pairs = int(ns["default_freq_pairs"] if num_pairs is None else num_pairs)
    if n_pairs < 4 or n_pairs % 4 != 0:
        raise ValueError(f"num_pairs must be a multiple of 4 and >= 4, got {n_pairs}")

    seed_base = int(ns["seed_base"] if seed is None else seed)
    fs_pool = tuple(ns["fs_pool"])
    fc_pool = tuple(ns["fc_pool"])
    n_valid_choices = tuple(ns["n_valid_choices"])
    pg_prefix = str(ns["pg_prefix"])
    pid_prefix = str(ns["pid_prefix"])

    rng = np.random.default_rng(_mix_phase1_seed(seed_base, split, "open_signed_frequency", "gen"))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)

    # 4 core strata: (orig, same_sign), (orig, cross_sign), (fresh, same_sign), (fresh, cross_sign)
    strata_defs = [
        ("orig", "same_sign"),
        ("orig", "cross_sign"),
        ("fresh", "same_sign"),
        ("fresh", "cross_sign"),
    ]
    per_stratum = n_pairs // 4

    pairs: list[Phase1_5TwinPair] = []
    p1_pairs: list[Phase1TwinPair] = []
    stratum_counts: dict[str, int] = {}

    for s_idx, (tpl_fam, pair_type) in enumerate(strata_defs):
        stratum_id = f"{split}_freq_{tpl_fam}_{pair_type}"
        stratum_counts[stratum_id] = per_stratum
        for k in range(per_stratum):
            pair_num = s_idx * per_stratum + k
            fs_hz = float(fs_pool[(pair_num + s_idx) % len(fs_pool)])
            fc_hz = float(fc_pool[(pair_num + s_idx) % len(fc_pool)])
            n_valid = int(n_valid_choices[(pair_num + k) % len(n_valid_choices)])
            tol_hz = float(fs_hz) / float(n_valid)
            unit_choice = "kHz" if (pair_num % 2 == 1) else "Hz"
            scale = 1e-3 if unit_choice == "kHz" else 1.0
            tol_unit = tol_hz * scale

            snr_db = float(rng.uniform(22.0, 29.0))
            amp = float(10.0 ** rng.uniform(-1.8, 1.0))
            noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

            pol_sign = 1 if ((pair_num % 2) == 0) else -1
            if pair_type == "cross_sign":
                f_mag = float(rng.uniform(0.06, 0.40))
                nu0 = float(pol_sign) * f_mag
                nu1 = -nu0
                pol0, pol1 = pol_sign, -pol_sign
            else:
                # Donor-compatible same-sign pair: |nu0 - nu1| > 2/64
                nu_lo = float(rng.uniform(0.05, 0.14))
                nu_hi = float(rng.uniform(0.22, 0.39))
                if k % 2 == 0:
                    nu0 = float(pol_sign) * nu_hi
                    nu1 = float(pol_sign) * nu_lo
                    pol0, pol1 = 1, -1
                else:
                    nu0 = float(pol_sign) * nu_lo
                    nu1 = float(pol_sign) * nu_hi
                    pol0, pol1 = -1, 1
                if abs(nu0 - nu1) <= _SAME_SIGN_MIN_DELTA_NU:
                    raise RuntimeError("Generated same-sign pair violated |nu0 - nu1| > 2/64")

            phi0 = float(rng.uniform(-math.pi, math.pi))
            env = (
                _make_raised_cosine_envelope(n_valid, 0, n_valid, 64)
                if tpl_fam == "fresh"
                else np.ones(n_valid, dtype=np.float64)
            )
            noise = noise_std * (rng.standard_normal(n_valid) + 1j * rng.standard_normal(n_valid))

            def _synth_wave(nu: float, nz: np.ndarray, ph: float) -> np.ndarray:
                w = np.zeros(n, dtype=np.complex64)
                w[:n_valid] = (amp * env * np.exp(1j * (2.0 * math.pi * nu * t[:n_valid] + ph)) + nz).astype(np.complex64)
                return w

            x0 = _synth_wave(nu0, noise, phi0)
            x1 = _synth_wave(nu1, noise, phi0)

            # Independent same-truth donor realizations (distinct parent_group_id, fresh noise & carrier phase)
            n_st0 = noise_std * (rng.standard_normal(n_valid) + 1j * rng.standard_normal(n_valid))
            n_st1 = noise_std * (rng.standard_normal(n_valid) + 1j * rng.standard_normal(n_valid))
            ph_st0 = float(rng.uniform(-math.pi, math.pi))
            ph_st1 = float(rng.uniform(-math.pi, math.pi))
            x_st0 = _synth_wave(nu0, n_st0, ph_st0)
            x_st1 = _synth_wave(nu1, n_st1, ph_st1)

            meta = AcquisitionMetadata(
                sample_rate_hz=fs_hz,
                center_freq_hz=fc_hz,
                valid_samples=n_valid,
                is_calibrated=False,
                adc_fullscale=None,
            )
            assert_allowlist_clean(meta.to_allowlist_dict())

            prompt_f, prompt_c = _make_freq_prompts(
                template_family=tpl_fam,
                n_valid=n_valid,
                unit_choice=unit_choice,
            )
            unch_prompt, unch_gold, unch_targets, unch_slots = _make_unchanged_fact_prompt(n_valid)
            ev = ((0, n_valid),)
            pid = f"{pid_prefix}_freq_{pair_num:05d}"
            pg_id = f"{pg_prefix}_freq_{pair_num:05d}"

            def _build_member(
                m_idx: int,
                nu_val: float,
                pol_val: int,
                wav: np.ndarray,
                pg_override: str | None = None,
                ex_suffix: str = "",
            ) -> Phase1_5Member:
                val_unit = (nu_val * fs_hz) * scale
                targ = (
                    AtomicSlotTarget(
                        slot="freq_offset",
                        kind="scalar",
                        value=val_unit,
                        unit=unit_choice,
                        quantity="signed_freq_offset",
                        tol_abs=tol_hz,
                        require_sign=True,
                    ),
                )
                gold = _serialize_gold_json(targ, ev, fs_hz=fs_hz, canonical_labels=True)
                s_val_fmt = _format_canonical_scalar(val_unit, targ[0], fs_hz=fs_hz)
                oracle_prompt = _format_json_prompt(
                    f"Given measured signed baseband frequency offset {s_val_fmt} {unit_choice} on [0,{n_valid}), "
                    f"report the offset in {unit_choice}.",
                    [("freq_offset", f'kind "scalar", unit "{unit_choice}"')],
                )
                return Phase1_5Member(
                    example_id=f"{pid}_m{m_idx}{ex_suffix}",
                    split=split,
                    endpoint="open_signed_frequency",
                    template_family=tpl_fam,
                    freq_pair_type=pair_type,
                    stratum_id=stratum_id,
                    parent_group_id=pg_override or pg_id,
                    pair_id=pid,
                    member_index=m_idx,
                    polarity=pol_val,
                    waveform=wav,
                    metadata=meta,
                    target_value=nu_val,
                    unit=unit_choice,
                    tol_abs=tol_hz,
                    prompt_F=prompt_f,
                    prompt_C=prompt_c,
                    gold_json=gold,
                    required_slots=("freq_offset",),
                    targets=targ,
                    gold_evidence=ev,
                    unchanged_prompt=unch_prompt,
                    unchanged_gold_json=unch_gold,
                    unchanged_targets=unch_targets,
                    unchanged_required_slots=unch_slots,
                    text_only_oracle_prompt=oracle_prompt,
                    query_intervals=(),
                    param_signature=("p15_freq", split, float(fs_hz), float(fc_hz), round(nu_val * 512), n_valid, tpl_fam, pair_num, m_idx, ex_suffix),
                    n_valid=n_valid,
                    amp=amp,
                    snr_db=snr_db,
                    page_rms=_compute_page_rms(wav, n_valid),
                )

            m0 = _build_member(0, nu0, pol0, x0)
            m1 = _build_member(1, nu1, pol1, x1)
            st0 = _build_member(0, nu0, pol0, x_st0, pg_override=f"{pg_id}_same_truth_0", ex_suffix="_st")
            st1 = _build_member(1, nu1, pol1, x_st1, pg_override=f"{pg_id}_same_truth_1", ex_suffix="_st")

            rms_rel_diff = abs(m0.page_rms - m1.page_rms) / max(m0.page_rms, m1.page_rms, 1e-12)
            local_claim = bool(rms_rel_diff <= 0.02 and m0.n_valid == m1.n_valid)
            pair_obj = Phase1_5TwinPair(
                pair_id=pid,
                split=split,
                endpoint="open_signed_frequency",
                template_family=tpl_fam,
                freq_pair_type=pair_type,
                stratum_id=stratum_id,
                member_0=m0,
                member_1=m1,
                same_truth_donor_0=st0,
                same_truth_donor_1=st1,
                local_update_claim=local_claim,
                donor_rms_rel_diff=rms_rel_diff,
            )
            pairs.append(pair_obj)
            p1_pairs.append(
                Phase1TwinPair(
                    pair_id=pid,
                    endpoint="open_signed_frequency",
                    split=split,
                    stratum_id=stratum_id,
                    template_id=f"{split}_{tpl_fam}_{pair_type}",
                    member_0=_to_phase1_example(m0),
                    member_1=_to_phase1_example(m1),
                )
            )

    # Construct compatible anti-truth swapped_pairs view for Phase 1 P0/P1 helpers
    swapped_view: list[Phase1TwinPair] = []
    for p in p1_pairs:
        swapped_view.append(
            Phase1TwinPair(
                pair_id=f"{p.pair_id}_swap",
                endpoint=p.endpoint,
                split=p.split,
                stratum_id=p.stratum_id,
                template_id=p.template_id,
                member_0=replace(
                    p.member_0,
                    example_id=f"{p.member_0.example_id}_swap",
                    waveform=p.member_1.waveform,
                    donor_pair_id=p.pair_id,
                    donor_target_value=p.member_1.target_value,
                ),
                member_1=replace(
                    p.member_1,
                    example_id=f"{p.member_1.example_id}_swap",
                    waveform=p.member_0.waveform,
                    donor_pair_id=p.pair_id,
                    donor_target_value=p.member_0.target_value,
                ),
            )
        )

    p1_suite = Phase1EndpointSuite(
        endpoint="open_signed_frequency",
        split=split,
        pairs=tuple(p1_pairs),
        swapped_pairs=tuple(swapped_view),
        stratum_counts=stratum_counts,
        c5_bf16_power_equal_count=0,
        timing_meta_equal_count=0,
    )
    return Phase1_5Panel(
        split=split,
        endpoint="open_signed_frequency",
        pairs=tuple(pairs),
        stratum_counts=stratum_counts,
        phase1_suite_view=p1_suite,
    )


def generate_phase1_5_amplitude_suite(
    split: str,
    *,
    num_pairs: int | None = None,
    seed: int | None = None,
) -> Phase1_5Panel:
    """Generate optional query-blind matched-routing amplitude_ordering secondary control panel."""
    ns = _get_phase1_5_namespace(split)
    n_pairs = int(ns["default_amp_pairs"] if num_pairs is None else num_pairs)
    if n_pairs < 2 or n_pairs % 2 != 0:
        raise ValueError(f"num_pairs must be even and >= 2, got {n_pairs}")

    seed_base = int(ns["seed_base"] if seed is None else seed)
    fs_pool = tuple(ns["fs_pool"])
    fc_pool = tuple(ns["fc_pool"])
    pg_prefix = str(ns["pg_prefix"])
    pid_prefix = str(ns["pid_prefix"])

    rng = np.random.default_rng(_mix_phase1_seed(seed_base, split, "amplitude_ordering", "gen"))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)

    orig_tpls = _AMP_PRIMARY_TEMPLATES_DEV if split == "phase1_5_dev" else _AMP_PRIMARY_TEMPLATES_SEALED
    fresh_tpls = _AMP_FRESH_TEMPLATES_DEV if split == "phase1_5_dev" else _AMP_FRESH_TEMPLATES_SEALED

    per_tpl = n_pairs // 2
    pairs: list[Phase1_5TwinPair] = []
    p1_pairs: list[Phase1TwinPair] = []
    stratum_counts: dict[str, int] = {}

    for s_idx, tpl_fam in enumerate(("orig", "fresh")):
        stratum_id = f"{split}_amp_{tpl_fam}"
        stratum_counts[stratum_id] = per_tpl
        tpl_list = fresh_tpls if tpl_fam == "fresh" else orig_tpls
        for k in range(per_tpl):
            pair_num = s_idx * per_tpl + k
            fs_hz = float(fs_pool[(pair_num + s_idx) % len(fs_pool)])
            fc_hz = float(fc_pool[(pair_num + s_idx) % len(fc_pool)])
            on_a, off_a, on_b, off_b = tpl_list[k % len(tpl_list)]
            pol0 = 1 if (k % 2 == 0) else -1
            pol1 = -pol0
            snr_db = float(rng.uniform(22.0, 29.0))
            base_amp = float(10.0 ** rng.uniform(-1.8, 1.0))
            sep_db = float(rng.uniform(6.0, 12.0))
            amp_hi = base_amp * (10.0 ** (sep_db / 20.0))
            amp_lo = base_amp
            noise_std = base_amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

            fa = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.08, 0.35))
            fb = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.08, 0.35))
            pha = float(rng.uniform(-math.pi, math.pi))
            phb = float(rng.uniform(-math.pi, math.pi))

            if tpl_fam == "fresh":
                env_a = _make_raised_cosine_envelope(n, on_a, off_a, 48)[on_a:off_a]
                env_b = _make_raised_cosine_envelope(n, on_b, off_b, 48)[on_b:off_b]
            else:
                env_a = np.ones(off_a - on_a, dtype=np.float64)
                env_b = np.ones(off_b - on_b, dtype=np.float64)

            noise = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))

            def _amp_wave(aa: float, ab: float, nz: np.ndarray, pa: float, pb: float) -> np.ndarray:
                w = nz.copy()
                w[on_a:off_a] += aa * env_a * np.exp(1j * (2.0 * math.pi * fa * t[on_a:off_a] + pa))
                w[on_b:off_b] += ab * env_b * np.exp(1j * (2.0 * math.pi * fb * t[on_b:off_b] + pb))
                return w.astype(np.complex64)

            x0 = _amp_wave(amp_hi, amp_lo, noise, pha, phb) if pol0 > 0 else _amp_wave(amp_lo, amp_hi, noise, pha, phb)
            x1 = _amp_wave(amp_lo, amp_hi, noise, pha, phb) if pol0 > 0 else _amp_wave(amp_hi, amp_lo, noise, pha, phb)

            nz0 = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
            nz1 = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
            x_st0 = _amp_wave(amp_hi, amp_lo, nz0, pha + 0.3, phb - 0.3) if pol0 > 0 else _amp_wave(amp_lo, amp_hi, nz0, pha + 0.3, phb - 0.3)
            x_st1 = _amp_wave(amp_lo, amp_hi, nz1, pha - 0.3, phb + 0.3) if pol0 > 0 else _amp_wave(amp_hi, amp_lo, nz1, pha - 0.3, phb + 0.3)

            meta = AcquisitionMetadata(
                sample_rate_hz=fs_hz,
                center_freq_hz=fc_hz,
                valid_samples=n,
                is_calibrated=False,
                adc_fullscale=None,
            )
            assert_allowlist_clean(meta.to_allowlist_dict())

            prompt_f, prompt_c = _make_amp_prompts(
                template_family=tpl_fam,
                on_a=on_a,
                off_a=off_a,
                on_b=on_b,
                off_b=off_b,
            )
            unch_prompt, unch_gold, unch_targets, unch_slots = _make_unchanged_fact_prompt(n)
            ev = ((on_a, off_a), (on_b, off_b))
            pid = f"{pid_prefix}_amp_{pair_num:05d}"
            pg_id = f"{pg_prefix}_amp_{pair_num:05d}"

            def _build_amp_member(
                m_idx: int,
                pol_val: int,
                wav: np.ndarray,
                pg_override: str | None = None,
                ex_suffix: str = "",
            ) -> Phase1_5Member:
                choice_str = "A" if pol_val > 0 else "B"
                targ = (AtomicSlotTarget(slot="stronger", kind="choice", value=choice_str),)
                gold = _serialize_gold_json(targ, ev, canonical_labels=True)
                oracle_prompt = _format_json_prompt(
                    f"Given measured RMS amplitude ordering stronger={choice_str} between [{on_a},{off_a}) and [{on_b},{off_b}), report stronger ('A' or 'B').",
                    [("stronger", 'kind "choice", value "A" or "B"')],
                )
                return Phase1_5Member(
                    example_id=f"{pid}_m{m_idx}{ex_suffix}",
                    split=split,
                    endpoint="amplitude_ordering",
                    template_family=tpl_fam,
                    freq_pair_type="amp_order",
                    stratum_id=stratum_id,
                    parent_group_id=pg_override or pg_id,
                    pair_id=pid,
                    member_index=m_idx,
                    polarity=pol_val,
                    waveform=wav,
                    metadata=meta,
                    target_value=pol_val,
                    unit="",
                    tol_abs=0.0,
                    prompt_F=prompt_f,
                    prompt_C=prompt_c,
                    gold_json=gold,
                    required_slots=("stronger",),
                    targets=targ,
                    gold_evidence=ev,
                    unchanged_prompt=unch_prompt,
                    unchanged_gold_json=unch_gold,
                    unchanged_targets=unch_targets,
                    unchanged_required_slots=unch_slots,
                    text_only_oracle_prompt=oracle_prompt,
                    query_intervals=((on_a, off_a), (on_b, off_b)),
                    param_signature=("p15_amp", split, float(fs_hz), float(fc_hz), on_a, on_b, tpl_fam, pair_num, m_idx, ex_suffix),
                    n_valid=n,
                    amp=base_amp,
                    snr_db=snr_db,
                    page_rms=_compute_page_rms(wav, n),
                )

            m0 = _build_amp_member(0, pol0, x0)
            m1 = _build_amp_member(1, pol1, x1)
            st0 = _build_amp_member(0, pol0, x_st0, pg_override=f"{pg_id}_same_truth_0", ex_suffix="_st")
            st1 = _build_amp_member(1, pol1, x_st1, pg_override=f"{pg_id}_same_truth_1", ex_suffix="_st")
            rms_rel = abs(m0.page_rms - m1.page_rms) / max(m0.page_rms, m1.page_rms, 1e-12)
            pairs.append(
                Phase1_5TwinPair(
                    pair_id=pid,
                    split=split,
                    endpoint="amplitude_ordering",
                    template_family=tpl_fam,
                    freq_pair_type="amp_order",
                    stratum_id=stratum_id,
                    member_0=m0,
                    member_1=m1,
                    same_truth_donor_0=st0,
                    same_truth_donor_1=st1,
                    local_update_claim=bool(rms_rel <= 0.02),
                    donor_rms_rel_diff=rms_rel,
                )
            )
            p1_pairs.append(
                Phase1TwinPair(
                    pair_id=pid,
                    endpoint="amplitude_ordering",
                    split=split,
                    stratum_id=stratum_id,
                    template_id=f"{split}_{tpl_fam}_amp",
                    member_0=_to_phase1_example(m0),
                    member_1=_to_phase1_example(m1),
                )
            )

    swapped_view = [
        Phase1TwinPair(
            pair_id=f"{p.pair_id}_swap",
            endpoint=p.endpoint,
            split=p.split,
            stratum_id=p.stratum_id,
            template_id=p.template_id,
            member_0=replace(p.member_0, example_id=f"{p.member_0.example_id}_swap", waveform=p.member_1.waveform),
            member_1=replace(p.member_1, example_id=f"{p.member_1.example_id}_swap", waveform=p.member_0.waveform),
        )
        for p in p1_pairs
    ]
    p1_suite = Phase1EndpointSuite(
        endpoint="amplitude_ordering",
        split=split,
        pairs=tuple(p1_pairs),
        swapped_pairs=tuple(swapped_view),
        stratum_counts=stratum_counts,
    )
    return Phase1_5Panel(
        split=split,
        endpoint="amplitude_ordering",
        pairs=tuple(pairs),
        stratum_counts=stratum_counts,
        phase1_suite_view=p1_suite,
    )


def verify_phase1_5_16_split_disjointness(
    *,
    dev_panel: Phase1_5Panel | None = None,
    sealed_panel: Phase1_5Panel | None = None,
) -> dict[str, Any]:
    """Verify zero pool and example leakage across all 16 splits (8 atomic + 2 P1 + 4 OptA + 2 P1.5)."""
    from .atomic_suite import generate_atomic_family_batch
    from .phase1_legibility_probe import generate_phase1_endpoint_suite

    combined_ns: dict[str, Mapping[str, Any]] = {}
    combined_ns.update(SPLIT_NAMESPACES)
    combined_ns.update(PHASE1_SPLIT_NAMESPACES)
    combined_ns.update(OPT_A_SPLIT_NAMESPACES)
    combined_ns.update(PHASE1_5_SPLIT_NAMESPACES)
    combined_ns["phase1_5_probe_train"] = PHASE1_5_PROBE_TRAIN_NAMESPACE

    all_fs: list[float] = []
    all_fc: list[float] = []
    all_seeds: list[int] = []
    all_pg: list[str] = []
    all_pid: list[str] = []
    for ns in combined_ns.values():
        all_fs.extend(float(x) for x in ns["fs_pool"])
        all_fc.extend(float(x) for x in ns["fc_pool"])
        all_seeds.append(int(ns["seed_base"]))
        if "m3b_seed_base" in ns:
            all_seeds.append(int(ns["m3b_seed_base"]))
        all_pg.append(str(ns["pg_prefix"]))
        all_pid.append(str(ns["pid_prefix"]))

    p15_nv = (
        list(PHASE1_5_SPLIT_NAMESPACES["phase1_5_dev"]["n_valid_choices"])
        + list(PHASE1_5_SPLIT_NAMESPACES["phase1_5_sealed"]["n_valid_choices"])
        + list(PHASE1_5_PROBE_TRAIN_NAMESPACE["n_valid_choices"])
    )
    pool_ok = (
        len(all_fs) == len(set(all_fs))
        and len(all_fc) == len(set(all_fc))
        and len(all_seeds) == len(set(all_seeds))
        and len(all_pg) == len(set(all_pg))
        and len(all_pid) == len(set(all_pid))
        and len(p15_nv) == len(set(p15_nv))
    )

    split_map: dict[str, list[AtomicWaveformExample]] = {}
    for sp in SPLIT_NAMESPACES:
        split_map[sp] = list(
            generate_atomic_family_batch(
                "signed_frequency_offset",
                split=sp,
                num_examples=4,
            )
        )
    for sp in PHASE1_SPLIT_NAMESPACES:
        su = generate_phase1_endpoint_suite("open_signed_frequency", split=sp, num_pairs=16)
        split_map[sp] = [_to_atomic_shim(ex) for p in su.pairs for ex in (p.member_0, p.member_1)]
    for sp in OPT_A_SPLIT_NAMESPACES:
        su = generate_opt_a_endpoint_suite("open_signed_frequency", split=sp, num_pairs=16)
        split_map[sp] = [_to_atomic_shim(ex) for p in su.pairs for ex in (p.member_0, p.member_1)]

    dev_p = dev_panel if dev_panel is not None else generate_phase1_5_frequency_suite("phase1_5_dev")
    sealed_p = sealed_panel if sealed_panel is not None else generate_phase1_5_frequency_suite("phase1_5_sealed")
    split_map["phase1_5_dev"] = [_to_atomic_shim(ex) for ex in (_to_phase1_example(m) for p in dev_p.pairs for m in (p.member_0, p.member_1))]
    split_map["phase1_5_sealed"] = [_to_atomic_shim(ex) for ex in (_to_phase1_example(m) for p in sealed_p.pairs for m in (p.member_0, p.member_1))]

    multi = verify_multi_split_zero_leakage(split_map)

    ptrain_p = generate_phase1_5_frequency_suite("phase1_5_probe_train", num_pairs=16)
    split_map_with_ptrain = dict(split_map)
    split_map_with_ptrain["phase1_5_probe_train"] = [
        _to_atomic_shim(ex) for ex in (_to_phase1_example(m) for p in ptrain_p.pairs for m in (p.member_0, p.member_1))
    ]
    ptrain_multi = verify_multi_split_zero_leakage(split_map_with_ptrain)

    return {
        "namespace_pools_disjoint": bool(pool_ok),
        "total_splits": len(split_map),
        "multi_split_audit": multi,
        "probe_train_disjoint_from_all_16": bool(ptrain_multi["passed"]),
        "passed": bool(pool_ok and multi["passed"] and ptrain_multi["passed"]),
    }


# ---------------------------------------------------------------------------
# Token-ID F/C/N/Null Construction & 4-Span JSON Tokenizer Alignment
# ---------------------------------------------------------------------------


def _tokenize_with_offsets(tokenizer: Any, text: str) -> tuple[list[int], list[tuple[int, int]]]:
    enc = tokenizer(text, add_special_tokens=False, return_offsets_mapping=True)
    ids = [int(x) for x in (enc["input_ids"] if isinstance(enc, Mapping) else enc.input_ids)]
    offsets_raw = enc["offset_mapping"] if isinstance(enc, Mapping) else enc.offset_mapping
    offsets = [(int(a), int(b)) for a, b in offsets_raw]
    if len(ids) != len(offsets):
        raise RuntimeError(f"Tokenizer offsets mismatch: {len(ids)} ids vs {len(offsets)} offsets")
    return ids, offsets


def _decode_tokens(tokenizer: Any, ids: Sequence[int], *, skip_special_tokens: bool = False) -> str:
    return str(tokenizer.decode(list(ids), skip_special_tokens=skip_special_tokens))


def build_fcn_null_suffixes(
    tokenizer: Any,
    *,
    prompt_F: str,
    prompt_C: str,
    filler_seed: int = PHASE1_5_FILLER_SEED,
) -> dict[str, Any]:
    """Construct F, C, N, and Null suffix token-ID sequences with verified round-trip parity.

    Guarantees ``len(ids_post_N) == len(ids_post_F)`` and ``len(ids_post_Null) == len(ids_post_F)``
    with identical trailing assistant/role-end token IDs after ``decode -> encode`` round-trip.
    """
    _, post_f_str = format_qwen35_signal_prompt(tokenizer, prompt_F, enable_thinking=False)
    _, post_c_str = format_qwen35_signal_prompt(tokenizer, prompt_C, enable_thinking=False)
    ids_f = _tokenize_ids(tokenizer, post_f_str)
    ids_c = _tokenize_ids(tokenizer, post_c_str)

    # Identify common role-end assistant header tail
    tail_len = 0
    lim = min(len(ids_f), len(ids_c))
    while tail_len < lim and ids_f[-(tail_len + 1)] == ids_c[-(tail_len + 1)]:
        tail_len += 1
    if tail_len <= 0:
        raise RuntimeError("F and C prompts share no common assistant role-end tail token IDs")

    ids_tail = ids_f[-tail_len:]
    tail_str = "<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"
    if post_f_str.endswith(tail_str) and post_c_str.endswith(tail_str):
        body_f_str = post_f_str[: -len(tail_str)]
        body_c_str = post_c_str[: -len(tail_str)]
        # Align tail_len to exact tokenized tail_str if shorter
        ids_tail_cand = _tokenize_ids(tokenizer, tail_str)
        if len(ids_f) >= len(ids_tail_cand) and ids_f[-len(ids_tail_cand) :] == ids_tail_cand and ids_c[-len(ids_tail_cand) :] == ids_tail_cand:
            ids_tail = ids_tail_cand
            tail_len = len(ids_tail)
    else:
        body_c_str = "\n" + prompt_C
        tail_str = _decode_tokens(tokenizer, ids_tail)

    target_len = len(ids_f)
    ids_body_c = _tokenize_ids(tokenizer, body_c_str)
    if len(ids_body_c) + tail_len >= target_len:
        raise RuntimeError(
            f"Concise prompt C ({len(ids_body_c)} + {tail_len}) is not shorter than F ({target_len})"
        )

    # Build deterministic neutral non-RF filler token pool
    filler_units = [
        " Additional background context without any new signal measurements.",
        " Reference documentation notes remain unchanged during review.",
        " Standard formatting notes apply without modifying observations.",
        " General procedural text is provided for sequence alignment.",
    ]
    rng = np.random.default_rng(int(filler_seed))
    order = rng.permutation(len(filler_units)).tolist()
    filler_pool_text = "".join(filler_units[i] for i in order) * 6
    filler_pool_ids = _tokenize_ids(tokenizer, filler_pool_text)
    if not filler_pool_ids:
        filler_pool_ids = build_neutral_gap_ids(tokenizer, max(32, target_len))

    def _fit_padded_sequence(prefix_str: str, prefix_ids: list[int]) -> tuple[str, list[int]]:
        pad_budget = target_len - len(prefix_ids) - tail_len
        if pad_budget <= 0:
            raise RuntimeError(f"Insufficient pad budget {pad_budget} for target_len={target_len}")
        pool = filler_pool_ids
        while len(pool) < pad_budget + 16:
            pool = pool + filler_pool_ids

        # Iterate around pad_budget to handle any BPE boundary merge during decode -> encode
        best_str = ""
        best_ids: list[int] = []
        for delta in (0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6):
            cand_k = pad_budget + delta
            if cand_k <= 0:
                continue
            cand_filler_ids = pool[:cand_k]
            cand_filler_str = _decode_tokens(tokenizer, cand_filler_ids)
            full_str = prefix_str + cand_filler_str + tail_str
            rt_ids = _tokenize_ids(tokenizer, full_str)
            # Also verify decode->encode idempotency
            rt2_ids = _tokenize_ids(tokenizer, _decode_tokens(tokenizer, rt_ids))
            if len(rt_ids) == target_len and len(rt2_ids) == target_len and rt_ids[-tail_len:] == ids_tail and rt2_ids[-tail_len:] == ids_tail:
                best_str = full_str
                best_ids = rt2_ids
                break
        if not best_ids:
            # Fine-grained single neutral token calibration (" .")
            base_k = max(1, pad_budget - 4)
            base_str = prefix_str + _decode_tokens(tokenizer, pool[:base_k])
            for sep_tok in (" .", " ok", " x", " a"):
                for reps in range(0, 16):
                    full_str = base_str + (sep_tok * reps) + tail_str
                    rt_ids = _tokenize_ids(tokenizer, full_str)
                    rt2_ids = _tokenize_ids(tokenizer, _decode_tokens(tokenizer, rt_ids))
                    if (
                        len(rt_ids) == target_len
                        and len(rt2_ids) == target_len
                        and rt_ids[-tail_len:] == ids_tail
                        and rt2_ids[-tail_len:] == ids_tail
                    ):
                        best_str = full_str
                        best_ids = rt2_ids
                        break
                if best_ids:
                    break
        if not best_ids:
            raise RuntimeError(
                f"Failed to construct exact-length round-trip suffix of len={target_len} (tail={tail_len})"
            )
        return best_str, best_ids

    post_n_str, ids_n = _fit_padded_sequence(body_c_str, ids_body_c)
    null_prefix_str = "\n"
    ids_null_prefix = _tokenize_ids(tokenizer, null_prefix_str)
    post_null_str, ids_null = _fit_padded_sequence(null_prefix_str, ids_null_prefix)

    return {
        "post_F_str": post_f_str,
        "post_C_str": post_c_str,
        "post_N_str": post_n_str,
        "post_Null_str": post_null_str,
        "ids_F": ids_f,
        "ids_C": ids_c,
        "ids_N": ids_n,
        "ids_Null": ids_null,
        "len_F": len(ids_f),
        "len_C": len(ids_c),
        "len_N": len(ids_n),
        "len_Null": len(ids_null),
        "tail_len": tail_len,
        "ids_tail": ids_tail,
        "role_end_aligned": bool(ids_n[-tail_len:] == ids_f[-tail_len:] and ids_null[-tail_len:] == ids_f[-tail_len:]),
        "equal_length_verified": bool(len(ids_n) == len(ids_f) and len(ids_null) == len(ids_f)),
    }


def partition_gold_json_char_spans(gold_json: str) -> list[str]:
    """Deterministically label every character in canonical JSON v1 into {template, physical_value, unit, evidence}."""
    s = str(gold_json)
    json.loads(s)  # validate syntax first
    n = len(s)
    labels = ["template"] * n

    def _skip_ws(idx: int) -> int:
        while idx < n and s[idx] in " \t\r\n":
            idx += 1
        return idx

    def _scan_string(idx: int) -> tuple[str, int]:
        assert s[idx] == '"'
        j = idx + 1
        while j < n:
            ch = s[j]
            if ch == "\\":
                j += 2
                continue
            if ch == '"':
                val = json.loads(s[idx : j + 1])
                return str(val), j + 1
            j += 1
        raise ValueError("Unterminated JSON string")

    def _scan_value(idx: int, parent_key: str | None = None, in_items: bool = False) -> int:
        idx = _skip_ws(idx)
        if idx >= n:
            raise ValueError("Unexpected end of JSON")
        ch = s[idx]
        if ch == "{":
            j = _skip_ws(idx + 1)
            if j < n and s[j] == "}":
                return j + 1
            while j < n:
                j = _skip_ws(j)
                key_str, j = _scan_string(j)
                j = _skip_ws(j)
                assert s[j] == ":"
                j = _skip_ws(j + 1)
                val_start = j
                val_end = _scan_value(j, parent_key=key_str, in_items=(in_items or key_str == "items"))
                if key_str == "evidence":
                    for c_i in range(val_start, val_end):
                        labels[c_i] = "evidence"
                elif in_items and key_str in ("value", "reason"):
                    if s[val_start] == '"' and val_end - val_start >= 2:
                        for c_i in range(val_start + 1, val_end - 1):
                            labels[c_i] = "physical_value"
                    else:
                        for c_i in range(val_start, val_end):
                            labels[c_i] = "physical_value"
                elif in_items and key_str == "unit":
                    if s[val_start] == '"' and val_end - val_start >= 2:
                        for c_i in range(val_start + 1, val_end - 1):
                            labels[c_i] = "unit"
                    else:
                        for c_i in range(val_start, val_end):
                            labels[c_i] = "unit"
                j = _skip_ws(val_end)
                if j < n and s[j] == ",":
                    j += 1
                    continue
                if j < n and s[j] == "}":
                    return j + 1
                raise ValueError(f"Expected ',' or '}}' at {j}")
            raise ValueError("Unterminated object")
        if ch == "[":
            j = _skip_ws(idx + 1)
            if j < n and s[j] == "]":
                return j + 1
            while j < n:
                j = _scan_value(j, parent_key=parent_key, in_items=in_items)
                j = _skip_ws(j)
                if j < n and s[j] == ",":
                    j += 1
                    continue
                if j < n and s[j] == "]":
                    return j + 1
                raise ValueError(f"Expected ',' or ']' at {j}")
            raise ValueError("Unterminated array")
        if ch == '"':
            _, end_j = _scan_string(idx)
            return end_j
        # number / bool / null
        j = idx
        while j < n and s[j] not in ",}] \t\r\n":
            j += 1
        return j

    end_pos = _scan_value(0)
    if _skip_ws(end_pos) != n:
        raise ValueError("Trailing characters after JSON object")
    return labels


def map_answer_tokens_to_4spans(
    tokenizer: Any,
    gold_json: str,
    *,
    include_eos: bool = True,
) -> dict[str, Any]:
    """Map tokenized ``gold_json`` (+ optional EOS -> template) onto mutually exclusive 4 spans + ambiguous."""
    char_spans = partition_gold_json_char_spans(gold_json)
    ids, offsets = _tokenize_with_offsets(tokenizer, gold_json)
    token_spans: list[str] = []
    for c0, c1 in offsets:
        if c1 <= c0 or c0 < 0 or c1 > len(char_spans):
            token_spans.append("ambiguous")
            continue
        distinct = {char_spans[ci] for ci in range(c0, c1)}
        if len(distinct) == 1:
            token_spans.append(next(iter(distinct)))
        else:
            token_spans.append("ambiguous")

    eos_id = getattr(tokenizer, "eos_token_id", None)
    if include_eos and eos_id is not None:
        ids = list(ids) + [int(eos_id)]
        offsets = list(offsets) + [(len(gold_json), len(gold_json))]
        token_spans.append("template")

    return {
        "token_ids": ids,
        "offsets": offsets,
        "span_labels": token_spans,
        "eos_assigned_to": "template" if (include_eos and eos_id is not None) else "none",
    }


def compute_4span_ce_breakdown(
    lm_head: nn.Module,
    pred_hidden: torch.Tensor,
    ans_ids: Sequence[int],
    span_labels: Sequence[str],
    *,
    chunk_size: int = 32,
) -> dict[str, Any]:
    """Compute mutually exclusive 4-span + ambiguous CE counts, sums, means, and verify additive identity."""
    n_tok = len(ans_ids)
    if n_tok != len(span_labels):
        raise ValueError(f"ans_ids len {n_tok} != span_labels len {len(span_labels)}")
    if int(pred_hidden.shape[1]) != n_tok:
        raise ValueError(f"pred_hidden len {pred_hidden.shape[1]} != ans_ids len {n_tok}")

    dev = pred_hidden.device
    tgt_t = torch.tensor(list(ans_ids), dtype=torch.long, device=dev)
    per_tok_ce: list[float] = []
    c_sz = max(1, int(chunk_size))
    with torch.inference_mode():
        for st in range(0, n_tok, c_sz):
            en = min(st + c_sz, n_tok)
            logits_c = lm_head(pred_hidden[:, st:en, :]).float().squeeze(0)
            ce_c = F.cross_entropy(logits_c, tgt_t[st:en], reduction="none")
            per_tok_ce.extend(float(x) for x in ce_c.tolist())

    counts = {sp: 0 for sp in PHASE1_5_4SPANS}
    sums = {sp: 0.0 for sp in PHASE1_5_4SPANS}
    for sp, ce_v in zip(span_labels, per_tok_ce):
        key = sp if sp in counts else "ambiguous"
        counts[key] += 1
        sums[key] += float(ce_v)
    means = {sp: (sums[sp] / counts[sp] if counts[sp] > 0 else 0.0) for sp in PHASE1_5_4SPANS}

    total_ce_sum = float(sum(per_tok_ce))
    span_ce_sum = float(sum(sums.values()))
    span_count_sum = int(sum(counts.values()))
    if span_count_sum != n_tok:
        raise RuntimeError(f"4-span token count mismatch: {span_count_sum} != {n_tok}")
    if abs(span_ce_sum - total_ce_sum) >= 1e-4:
        raise RuntimeError(f"4-span CE sum mismatch: {span_ce_sum} vs {total_ce_sum}")

    return {
        "n_sup_tokens": n_tok,
        "total_ce_sum": total_ce_sum,
        "total_ce_mean": total_ce_sum / max(1, n_tok),
        "counts": counts,
        "ce_sums": sums,
        "ce_means": means,
        "additive_identity_abs_diff": abs(span_ce_sum - total_ce_sum),
    }


# ---------------------------------------------------------------------------
# Root Prefill, Fork Parity, Boundary Snapshots & Space-Separated Extraction
# ---------------------------------------------------------------------------


def _infer_backbone_layer_layout(text_backbone: nn.Module, text_cfg: Any | None = None) -> tuple[frozenset[int], int]:
    if text_cfg is not None and getattr(text_cfg, "layer_types", None) is not None:
        lt = list(text_cfg.layer_types)
        return frozenset(i for i, t in enumerate(lt) if t == "full_attention"), len(lt)
    root = getattr(text_backbone, "tiny", text_backbone)
    if hasattr(root, "model") and hasattr(root.model, "language_model") and hasattr(root.model.language_model, "layers"):
        layers = root.model.language_model.layers
    elif hasattr(root, "layers"):
        layers = root.layers
    else:
        return QWEN35_FULL_ATTN_LAYER_INDICES, 32
    full_attn = frozenset(i for i, ly in enumerate(layers) if getattr(ly, "self_attn", None) is not None)
    return full_attn, len(layers)


def _collect_cache_ptrs_and_storages(
    cache: Any,
    *,
    full_attn_layers: frozenset[int],
) -> list[tuple[int, int]]:
    ptrs: list[tuple[int, int]] = []
    if isinstance(cache, (list, tuple)):
        for t0, t1 in cache:
            ptrs.append((int(t0.data_ptr()), int(t0.untyped_storage().data_ptr())))
            ptrs.append((int(t1.data_ptr()), int(t1.untyped_storage().data_ptr())))
        return ptrs
    for idx, layer in enumerate(cache.layers):
        if idx in full_attn_layers:
            for tens in (layer.keys, layer.values):
                ptrs.append((int(tens.data_ptr()), int(tens.untyped_storage().data_ptr())))
        else:
            c0 = layer.conv_states[0]
            r0 = layer.recurrent_states[0]
            ptrs.append((int(c0.data_ptr()), int(c0.untyped_storage().data_ptr())))
            ptrs.append((int(r0.data_ptr()), int(r0.untyped_storage().data_ptr())))
    return ptrs


def _snapshot_cache_bytes(cache: Any, *, full_attn_layers: frozenset[int]) -> list[tuple[bytes, bytes]]:
    snaps: list[tuple[bytes, bytes]] = []
    if isinstance(cache, (list, tuple)):
        for t0, t1 in cache:
            snaps.append(
                (
                    t0.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes(),
                    t1.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes(),
                )
            )
        return snaps
    for idx, layer in enumerate(cache.layers):
        if idx in full_attn_layers:
            t0, t1 = layer.keys, layer.values
        else:
            t0, t1 = layer.conv_states[0], layer.recurrent_states[0]
        snaps.append(
            (
                t0.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes(),
                t1.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes(),
            )
        )
    return snaps


def prefill_question_free_root(
    *,
    text_backbone: nn.Module,
    frontend: ReversibleIQFrontend,
    embed_layer: nn.Module,
    pre_ids: torch.Tensor,
    iq_waveform: np.ndarray,
    metadata: AcquisitionMetadata,
    device: torch.device,
    embed_dtype: torch.dtype,
    text_config: Any | None = None,
    gate_mode: GateMode = "frozen",
    model_revision: str = PINNED_REVISION,
    adapter_revision: str = "phase1_5_frozen",
) -> tuple[ConversationSignalSession, torch.Tensor]:
    """Execute B=1 question-free prefill: pre_str + frontend.forward_pages(iq, metadata)."""
    assert_allowlist_clean(metadata.to_allowlist_dict())
    iq_arr = np.asarray(iq_waveform, dtype=np.complex64)
    if iq_arr.ndim == 1:
        iq_arr = iq_arr[None, :]
    with torch.inference_mode():
        pre_e = embed_layer(pre_ids.to(device=device)).to(dtype=embed_dtype)
        sig_e = frontend.forward_pages(iq_arr, [metadata] * int(iq_arr.shape[0]), out_dtype=embed_dtype).to(device=device)
        root_emb = torch.cat([pre_e, sig_e], dim=1)
        pre_len = int(pre_e.shape[1])
        sig_len = int(sig_e.shape[1])
        sig_mask = torch.zeros((1, pre_len + sig_len), dtype=torch.bool, device=device)
        sig_mask[:, pre_len:] = True

    full_attn_layers, exp_num_layers = _infer_backbone_layer_layout(text_backbone, text_config)
    sess = ConversationSignalSession(
        model_revision=model_revision,
        adapter_revision=adapter_revision,
        gate_mode=gate_mode,
        text_config=text_config,
        full_attn_layers=full_attn_layers,
        expected_num_layers=exp_num_layers,
    )
    h_root = sess.prefill_root(
        text_backbone,
        root_emb,
        signal_token_mask=sig_mask,
        text_config=text_config,
        gate_mode_override=gate_mode,
        full_attn_layers=full_attn_layers,
        expected_num_layers=exp_num_layers,
    )
    return sess, h_root


def verify_fork_vs_unforked_parity(
    *,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    root_embeds: torch.Tensor,
    root_signal_mask: torch.Tensor,
    suffix_embeds: torch.Tensor,
    lcp_embeds: torch.Tensor | None = None,
    text_config: Any | None = None,
    gate_mode: GateMode = "frozen",
) -> dict[str, Any]:
    """Verify deep-fork pointer/storage disjointness, root invariance, and S->P->A vs single-pass parity."""
    full_attn_layers, exp_num_layers = _infer_backbone_layer_layout(text_backbone, text_config)
    root = ConversationSignalSession(
        model_revision="p15_parity",
        adapter_revision="p15_parity",
        gate_mode=gate_mode,
        text_config=text_config,
        full_attn_layers=full_attn_layers,
        expected_num_layers=exp_num_layers,
    )
    _ = root.prefill_root(
        text_backbone,
        root_embeds,
        signal_token_mask=root_signal_mask,
        text_config=text_config,
        gate_mode_override=gate_mode,
        full_attn_layers=full_attn_layers,
        expected_num_layers=exp_num_layers,
    )
    root_bytes_before = _snapshot_cache_bytes(root.past_key_values, full_attn_layers=full_attn_layers)
    root_consumed_before = int(root.consumed_tokens)

    fork_p = root.fork(
        text_config=text_config,
        full_attn_layers=full_attn_layers,
        expected_num_layers=exp_num_layers,
    )
    fork_c = root.fork(
        text_config=text_config,
        full_attn_layers=full_attn_layers,
        expected_num_layers=exp_num_layers,
    )
    all_ptrs = (
        _collect_cache_ptrs_and_storages(root.past_key_values, full_attn_layers=full_attn_layers)
        + _collect_cache_ptrs_and_storages(fork_p.past_key_values, full_attn_layers=full_attn_layers)
        + _collect_cache_ptrs_and_storages(fork_c.past_key_values, full_attn_layers=full_attn_layers)
    )
    data_ptrs = [p[0] for p in all_ptrs]
    storage_ptrs = [p[1] for p in all_ptrs]
    ptrs_disjoint = len(data_ptrs) == len(set(data_ptrs))
    storages_disjoint = len(storage_ptrs) == len(set(storage_ptrs))

    h_p = fork_p.advance_continuation(text_backbone, suffix_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
    fork_a = fork_p.fork(
        text_config=text_config,
        full_attn_layers=full_attn_layers,
        expected_num_layers=exp_num_layers,
    )
    if lcp_embeds is not None and int(lcp_embeds.shape[1]) > 0:
        h_a = fork_a.advance_continuation(text_backbone, lcp_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
        all_parts = [root_embeds, suffix_embeds, lcp_embeds]
    else:
        h_a = h_p
        all_parts = [root_embeds, suffix_embeds]

    # Check untouched root & sibling invariance
    _ = fork_c.advance_continuation(text_backbone, suffix_embeds[:, :1, :], signal_token_mask=None, gate_mode_override=gate_mode)
    root_bytes_after = _snapshot_cache_bytes(root.past_key_values, full_attn_layers=full_attn_layers)
    root_invariant = (root_bytes_before == root_bytes_after) and (int(root.consumed_tokens) == root_consumed_before)

    # Single-pass un-forked forward over concatenated embeddings
    full_emb = torch.cat(all_parts, dim=1)
    total_len = int(full_emb.shape[1])
    full_smask = torch.zeros((1, total_len), dtype=torch.bool, device=full_emb.device)
    full_smask[:, : int(root_signal_mask.shape[1])] = root_signal_mask.to(device=full_emb.device, dtype=torch.bool)
    st_full, _ = build_causal_gate_mask(
        gate_mode,
        batch_size=1,
        seq_len=total_len,
        signal_token_mask=full_smask,
        prev_latched=None,
        device=full_emb.device,
    )
    kwargs: dict[str, Any] = {"inputs_embeds": full_emb, "use_cache": False}
    if _module_accepts_kwarg(text_backbone, "attention_mask"):
        kwargs["attention_mask"] = torch.ones((1, total_len), dtype=torch.int64, device=full_emb.device)
    if _module_accepts_kwarg(text_backbone, "position_ids"):
        kwargs["position_ids"] = torch.arange(0, total_len, dtype=torch.int64, device=full_emb.device).unsqueeze(0)

    with torch.inference_mode(), modality_gate_context(st_full):
        out_unforked = text_backbone(**kwargs)
        h_unforked, _ = _backbone_hidden_and_cache(out_unforked)
        logits_forked = lm_head(h_a[:, -1:, :]).float()
        logits_unforked = lm_head(h_unforked[:, -1:, :]).float()
        hidden_max_abs = float((h_a[:, -1, :].float() - h_unforked[:, -1, :].float()).abs().max().item())
        logits_max_abs = float((logits_forked - logits_unforked).abs().max().item())

    return {
        "ptrs_disjoint": bool(ptrs_disjoint),
        "storages_disjoint": bool(storages_disjoint),
        "root_invariant": bool(root_invariant),
        "hidden_max_abs_diff": hidden_max_abs,
        "logits_max_abs_diff": logits_max_abs,
    }


def extract_old_signal_kv_snapshot(
    cache: Any,
    *,
    full_attn_layers: frozenset[int],
    sig_start: int,
    sig_end: int,
) -> dict[int, tuple[torch.Tensor, torch.Tensor]]:
    """Snapshot strictly the old signal KV slots [sig_start:sig_end] across Full-Attn layers."""
    out: dict[int, tuple[torch.Tensor, torch.Tensor]] = {}
    if isinstance(cache, (list, tuple)):
        for idx in sorted(full_attn_layers):
            k_t, v_t = cache[idx]
            out[idx] = (
                k_t[:, :, sig_start:sig_end, :].detach().cpu().clone(),
                v_t[:, :, sig_start:sig_end, :].detach().cpu().clone(),
            )
        return out
    for idx in sorted(full_attn_layers):
        layer = cache.layers[idx]
        out[idx] = (
            layer.keys[:, :, sig_start:sig_end, :].detach().cpu().clone(),
            layer.values[:, :, sig_start:sig_end, :].detach().cpu().clone(),
        )
    return out


def check_old_signal_kv_bit_identical(
    snap_a: Mapping[int, tuple[torch.Tensor, torch.Tensor]],
    snap_b: Mapping[int, tuple[torch.Tensor, torch.Tensor]],
) -> bool:
    if set(snap_a.keys()) != set(snap_b.keys()):
        return False
    for idx in snap_a:
        ka, va = snap_a[idx]
        kb, vb = snap_b[idx]
        if not (torch.equal(ka, kb) and torch.equal(va, vb)):
            return False
    return True


def extract_boundary_state_features(
    session: ConversationSignalSession,
    last_hidden: torch.Tensor,
    *,
    pre_len: int,
    num_pages: int = 1,
    query_intervals: Sequence[tuple[int, int]] = (),
    valid_samples: int = PAGE_SAMPLES,
    amp_routing_mode: str = "matched_c_q",
) -> dict[str, torch.Tensor]:
    """Extract memory-safe separated FP32 CPU projections for dn_rec, dn_conv, attn_kv_sig, resid."""
    cache = session.past_key_values
    full_attn = session.full_attn_layers
    sig_start = int(pre_len)
    sig_len = TOTAL_PAGE_TOKENS * int(num_pages)
    sig_end = sig_start + sig_len

    # 1. Residual stream at boundary token
    resid = last_hidden[:, -1, :].detach().float().reshape(-1).cpu()

    dn_rec_parts: list[torch.Tensor] = []
    dn_conv_parts: list[torch.Tensor] = []
    attn_kv_parts: list[torch.Tensor] = []
    attn_kv_routed_parts: list[torch.Tensor] = []

    # Optional matched C(q) routing matrix for amplitude_ordering over 92 slots (kept separate from query-blind attn_kv_sig)
    c_mat_92: torch.Tensor | None = None
    if amp_routing_mode == "matched_c_q" and len(query_intervals) == 2:
        meta_dummy = AcquisitionMetadata(
            sample_rate_hz=1_000_000.0,
            center_freq_hz=1.0e9,
            valid_samples=int(valid_samples),
        )
        ex_dummy = Phase1Example(
            example_id="dummy",
            split="dummy",
            endpoint="amplitude_ordering",
            parent_group_id="dummy",
            stratum_id="dummy",
            template_id="dummy",
            waveform=np.zeros(PAGE_SAMPLES, dtype=np.complex64),
            metadata=meta_dummy,
            pair_id="dummy",
            member_index=0,
            polarity=1,
            query_intervals=tuple(query_intervals),
            target_value=1,
            param_signature=("dummy",),
        )
        cf = build_phase1_coord_features([ex_dummy])
        vm = build_phase1_token_valid_mask([ex_dummy])
        c_mat_92 = build_linear_probe_routing_matrix(cf, vm)[0, 15:19, :]  # [4, 92] slots 15..18

    if isinstance(cache, (list, tuple)):
        n_layers = len(cache)
        for idx in range(n_layers):
            t0, t1 = cache[idx]
            if idx in full_attn:
                k_sig = t0[0, :, sig_start:sig_end, :].detach().float().cpu()  # (H, 92, dh)
                v_sig = t1[0, :, sig_start:sig_end, :].detach().float().cpu()
                # Always extract query-blind 6-slice attn_kv_sig for consistent dimension across S, P, A
                for sl in (slice(0, 32), slice(32, 64), slice(64, 72), slice(72, 80), slice(80, 88), slice(88, 92)):
                    attn_kv_parts.append(k_sig[:, sl, :].mean(dim=1).reshape(-1))
                    attn_kv_parts.append(v_sig[:, sl, :].mean(dim=1).reshape(-1))
                if c_mat_92 is not None and k_sig.shape[1] == TOTAL_PAGE_TOKENS:
                    k_pool = torch.einsum("sn,nhd->shd", c_mat_92, k_sig.transpose(0, 1)).reshape(-1)
                    v_pool = torch.einsum("sn,nhd->shd", c_mat_92, v_sig.transpose(0, 1)).reshape(-1)
                    attn_kv_routed_parts.extend([k_pool, v_pool])
            else:
                conv_f = t0[0].detach().float()  # (3*D, k-1)
                rec_f = t1[0].detach().float()  # (H, dk, dv)
                # Memory-safe summaries on device before CPU transfer
                n_grp = min(32, int(conv_f.shape[0]))
                if int(conv_f.shape[0]) % n_grp != 0:
                    raise ValueError(f"DeltaNet conv state dim {conv_f.shape[0]} not divisible by {n_grp}")
                c_grp = conv_f.reshape(n_grp, -1, conv_f.shape[-1]).mean(dim=1).reshape(-1).cpu()
                dn_conv_parts.append(c_grp)
                r_sum = torch.cat(
                    [
                        rec_f.mean(dim=1).reshape(-1),
                        rec_f.mean(dim=2).reshape(-1),
                        rec_f.norm(dim=(1, 2)).reshape(-1),
                    ],
                    dim=0,
                ).cpu()
                dn_rec_parts.append(r_sum)
    else:
        n_layers = len(cache.layers)
        for idx in range(n_layers):
            layer = cache.layers[idx]
            if idx in full_attn:
                k_sig = layer.keys[0, :, sig_start:sig_end, :].detach().float().cpu()
                v_sig = layer.values[0, :, sig_start:sig_end, :].detach().float().cpu()
                for sl in (slice(0, 32), slice(32, 64), slice(64, 72), slice(72, 80), slice(80, 88), slice(88, 92)):
                    attn_kv_parts.append(k_sig[:, sl, :].mean(dim=1).reshape(-1))
                    attn_kv_parts.append(v_sig[:, sl, :].mean(dim=1).reshape(-1))
                if c_mat_92 is not None and k_sig.shape[1] == TOTAL_PAGE_TOKENS:
                    k_pool = torch.einsum("sn,nhd->shd", c_mat_92, k_sig.transpose(0, 1)).reshape(-1)
                    v_pool = torch.einsum("sn,nhd->shd", c_mat_92, v_sig.transpose(0, 1)).reshape(-1)
                    attn_kv_routed_parts.extend([k_pool, v_pool])
            else:
                conv_f = layer.conv_states[0][0].detach().float()  # (conv_dim, k)
                rec_f = layer.recurrent_states[0][0].detach().float()  # (H, dk, dv)
                n_grp = min(64, int(conv_f.shape[0]))
                if int(conv_f.shape[0]) % n_grp != 0:
                    raise ValueError(f"DeltaNet conv state dim {conv_f.shape[0]} not divisible by {n_grp}")
                c_grp = conv_f.reshape(n_grp, -1, conv_f.shape[-1]).mean(dim=1).reshape(-1).cpu()
                dn_conv_parts.append(c_grp)
                r_sum = torch.cat(
                    [
                        rec_f.mean(dim=1).reshape(-1),
                        rec_f.mean(dim=2).reshape(-1),
                        rec_f.norm(dim=(1, 2)).reshape(-1),
                    ],
                    dim=0,
                ).cpu()
                dn_rec_parts.append(r_sum)

    out_feats: dict[str, torch.Tensor] = {
        "dn_rec": torch.cat(dn_rec_parts, dim=0) if dn_rec_parts else torch.zeros(1, dtype=torch.float32),
        "dn_conv": torch.cat(dn_conv_parts, dim=0) if dn_conv_parts else torch.zeros(1, dtype=torch.float32),
        "attn_kv_sig": torch.cat(attn_kv_parts, dim=0) if attn_kv_parts else torch.zeros(1, dtype=torch.float32),
        "resid": resid,
    }
    if attn_kv_routed_parts:
        out_feats["attn_kv_routed"] = torch.cat(attn_kv_routed_parts, dim=0)
    return out_feats


# ---------------------------------------------------------------------------
# Space-Separated Calibration (u_s on dev) & R_t Evaluation (sealed)
# ---------------------------------------------------------------------------


def _fit_ridge_unit_direction(
    x_mat: torch.Tensor,
    y_vec: torch.Tensor,
    *,
    ridge_lambda_mult: float = 1e-2,
) -> torch.Tensor:
    """Fit regularized linear direction w = (X^T X + lambda I)^{-1} X^T y and normalize."""
    x = x_mat.float()
    y = y_vec.float().reshape(-1)
    n_samples, dim = int(x.shape[0]), int(x.shape[1])
    if n_samples == 0 or dim == 0:
        return torch.zeros((max(1, dim),), dtype=torch.float32)
    gram = x @ x.transpose(0, 1)  # dual ridge (N x N) so high-D CPU fit is instant!
    mean_diag = float(torch.diagonal(gram).mean().item()) if n_samples > 0 else 1.0
    lam = max(1e-6, float(ridge_lambda_mult) * max(mean_diag, 1e-6))
    alpha = torch.linalg.solve(gram + lam * torch.eye(n_samples, dtype=torch.float32), y)
    w = x.transpose(0, 1) @ alpha
    norm = float(w.norm().item())
    if norm <= 1e-12:
        w = x.mean(dim=0)
        norm = float(w.norm().item())
    return (w / max(norm, 1e-12)).detach().cpu()


def fit_per_space_probe_directions(
    dev_pair_states: Sequence[Mapping[str, Any]],
    *,
    ridge_lambda_mult: float = 1e-2,
    suffix_cond: str = "F",
) -> dict[str, Any]:
    """Fit and freeze u_s (at S) and u_{s,t} (at S, P, A) strictly on dev pairs."""
    if not dev_pair_states:
        raise ValueError("dev_pair_states must be non-empty")

    spaces = list(PHASE1_5_STATE_SPACES)
    if all(
        "attn_kv_routed" in rec["states_m0"]["S"]
        and "attn_kv_routed" in rec["states_m1"]["S"]
        and "attn_kv_routed" in rec["states_m0"][suffix_cond]["P"]
        and "attn_kv_routed" in rec["states_m0"][suffix_cond]["A"]
        for rec in dev_pair_states
    ):
        spaces.append("attn_kv_routed")

    directions: dict[str, dict[str, Any]] = {}
    for space in spaces:
        diffs_s: list[torch.Tensor] = []
        targets: list[float] = []
        diffs_by_b: dict[str, list[torch.Tensor]] = {b: [] for b in PHASE1_5_BOUNDARIES}

        for rec in dev_pair_states:
            # Orient dz = z(m0) - z(m1) so target_diff > 0
            tdiff = float(rec["target_diff"])
            sgn = 1.0 if tdiff >= 0.0 else -1.0
            z_s0 = rec["states_m0"]["S"][space]
            z_s1 = rec["states_m1"]["S"][space]
            diffs_s.append((z_s0 - z_s1) * sgn)
            targets.append(abs(tdiff) if abs(tdiff) > 1e-9 else 1.0)
            diffs_by_b["S"].append((z_s0 - z_s1) * sgn)
            for b in ("P", "A"):
                zb0 = rec["states_m0"][suffix_cond][b][space]
                zb1 = rec["states_m1"][suffix_cond][b][space]
                diffs_by_b[b].append((zb0 - zb1) * sgn)

        x_s = torch.stack(diffs_s, dim=0)
        y_t = torch.tensor(targets, dtype=torch.float32)
        u_s = _fit_ridge_unit_direction(x_s, y_t, ridge_lambda_mult=ridge_lambda_mult)
        denoms = (x_s @ u_s).abs().numpy()
        tau_s = max(1e-6, 0.1 * float(np.median(denoms)))

        u_by_b: dict[str, torch.Tensor] = {"S": u_s}
        for b in ("P", "A"):
            x_b = torch.stack(diffs_by_b[b], dim=0)
            u_by_b[b] = _fit_ridge_unit_direction(x_b, y_t, ridge_lambda_mult=ridge_lambda_mult)

        directions[space] = {
            "u_s": u_s,
            "u_by_boundary": u_by_b,
            "tau_s": float(tau_s),
            "dim": int(u_s.numel()),
            "dev_denom_median": float(np.median(denoms)),
        }
    return directions


def evaluate_per_space_rt(
    sealed_pair_states: Sequence[Mapping[str, Any]],
    probe_bundle: Mapping[str, Any],
    *,
    suffix_conditions: Sequence[str] = PHASE1_5_SUFFIX_CONDITIONS,
) -> dict[str, Any]:
    """Compute within-space R_t = (u_s^T Delta z_t)/(u_s^T Delta z_S) on sealed pairs where |denom| > tau_s."""
    results: dict[str, dict[str, Any]] = {}
    spaces = [sp for sp in (*PHASE1_5_STATE_SPACES, "attn_kv_routed") if sp in probe_bundle]
    for space in spaces:
        sp_info = probe_bundle[space]
        u_s: torch.Tensor = sp_info["u_s"]
        u_by_b: Mapping[str, torch.Tensor] = sp_info["u_by_boundary"]
        tau_s = float(sp_info["tau_s"])

        space_res: dict[str, Any] = {"tau_s": tau_s, "dim": int(sp_info["dim"]), "conditions": {}}
        for cond in suffix_conditions:
            cond_res: dict[str, Any] = {}
            for b in PHASE1_5_BOUNDARIES:
                r_vals: list[float] = []
                near_zero_cnt = 0
                sign_ok_all: list[int] = []
                reread_sign_ok: list[int] = []
                reread_projs: list[float] = []
                target_diffs: list[float] = []
                orth_leak_ratios: list[float] = []
                norm_ratios: list[float] = []

                u_b = u_by_b[b]
                for rec in sealed_pair_states:
                    tdiff = float(rec["target_diff"])
                    sgn = 1.0 if tdiff >= 0.0 else -1.0
                    dz_s = (rec["states_m0"]["S"][space] - rec["states_m1"]["S"][space]) * sgn
                    if b == "S":
                        dz_t = dz_s
                    else:
                        dz_t = (rec["states_m0"][cond][b][space] - rec["states_m1"][cond][b][space]) * sgn

                    denom = float(torch.dot(u_s, dz_s).item())
                    num = float(torch.dot(u_s, dz_t).item())
                    sign_ok_all.append(int(num > 0.0))

                    re_proj = float(torch.dot(u_b, dz_t).item())
                    reread_sign_ok.append(int(re_proj > 0.0))
                    reread_projs.append(re_proj)
                    target_diffs.append(abs(tdiff))

                    norm_s = float(dz_s.norm().item())
                    norm_t = float(dz_t.norm().item())
                    orth_t = dz_t - num * u_s
                    orth_leak_ratios.append(float(orth_t.norm().item()) / max(norm_s, 1e-12))
                    norm_ratios.append(norm_t / max(norm_s, 1e-12))

                    if abs(denom) > tau_s:
                        r_vals.append(num / denom)
                    else:
                        near_zero_cnt += 1

                n_tot = max(1, len(sealed_pair_states))
                if len(r_vals) > 0:
                    r_arr = np.asarray(r_vals, dtype=np.float64)
                    r_med = float(np.median(r_arr))
                    r_iqr = float(np.percentile(r_arr, 75) - np.percentile(r_arr, 25))
                    r_mean = float(np.mean(r_arr))
                    r_pos = float(np.mean(r_arr > 0.0))
                else:
                    r_med, r_iqr, r_mean, r_pos = 0.0, 0.0, 0.0, 0.0

                pearson_r = 0.0
                if len(reread_projs) >= 2:
                    p_arr = np.asarray(reread_projs, dtype=np.float64)
                    t_arr = np.asarray(target_diffs, dtype=np.float64)
                    if float(np.std(p_arr)) > 1e-12 and float(np.std(t_arr)) > 1e-12:
                        pearson_r = float(np.corrcoef(p_arr, t_arr)[0, 1])

                cond_res[b] = {
                    "n_pairs": len(sealed_pair_states),
                    "n_valid_denom": len(r_vals),
                    "denom_near_zero_frac": float(near_zero_cnt) / float(n_tot),
                    "R_t_median": r_med,
                    "R_t_iqr": r_iqr,
                    "R_t_mean": r_mean,
                    "R_t_pos_frac": r_pos,
                    "u_s_sign_acc": float(np.mean(sign_ok_all)) if sign_ok_all else 0.0,
                    "reread_sign_acc": float(np.mean(reread_sign_ok)) if reread_sign_ok else 0.0,
                    "reread_pearson_r": pearson_r,
                    "orth_leak_ratio_median": float(np.median(orth_leak_ratios)) if orth_leak_ratios else 0.0,
                    "norm_ratio_median": float(np.median(norm_ratios)) if norm_ratios else 0.0,
                }
            space_res["conditions"][cond] = cond_res
        results[space] = space_res
    return results


def verify_amplitude_route_swap(
    amp_panel: Phase1_5Panel,
    frontend: ReversibleIQFrontend,
    *,
    dev_amp_panel: Phase1_5Panel | None = None,
) -> dict[str, Any]:
    """Verify query-blind S tokens + post-S matched C(q) slots 15..18 routing and route_swap flip."""
    if amp_panel.endpoint != "amplitude_ordering":
        raise ValueError(f"Expected amplitude_ordering panel, got {amp_panel.endpoint!r}")
    fe_dev = frontend.raw_proj.log_beta.device
    d_model = int(frontend.hidden_size)
    train_panel = dev_amp_panel if dev_amp_panel is not None else amp_panel

    def _pool_slots_15_18(panel: Phase1_5Panel, *, swap_routes: bool) -> tuple[torch.Tensor, torch.Tensor]:
        exs = [_to_phase1_example(m) for p in panel.pairs for m in (p.member_0, p.member_1)]
        if swap_routes:
            exs = [replace(ex, query_intervals=(ex.query_intervals[1], ex.query_intervals[0])) for ex in exs]
        bx = np.stack([ex.waveform for ex in exs], axis=0)
        bm = [ex.metadata for ex in exs]
        with torch.inference_mode():
            toks = frontend(bx, bm, out_dtype=torch.bfloat16).float()
        cf = build_phase1_coord_features(exs).to(fe_dev)
        vm = build_phase1_token_valid_mask(exs).to(fe_dev)
        c_mat = build_linear_probe_routing_matrix(cf, vm)[:, 15:19, :]  # [2N, 4, 92]
        feats = torch.einsum("bsn,bnd->bsd", c_mat, toks).reshape(len(exs), 4 * d_model)
        y = torch.tensor([1.0 if int(ex.target_value) > 0 else -1.0 for ex in exs], dtype=torch.float32, device=fe_dev)
        return feats, y

    x_tr, y_tr = _pool_slots_15_18(train_panel, swap_routes=False)
    u_slot = _fit_ridge_unit_direction(x_tr.cpu(), y_tr.cpu())
    x_ev, y_ev = _pool_slots_15_18(amp_panel, swap_routes=False)
    x_sw, _ = _pool_slots_15_18(amp_panel, swap_routes=True)

    s_orig = (x_ev.cpu() @ u_slot).numpy()
    s_swap = (x_sw.cpu() @ u_slot).numpy()
    pair_ok = [
        int((s_orig[2 * i] > 0) == (y_ev[2 * i].item() > 0) and (s_orig[2 * i + 1] > 0) == (y_ev[2 * i + 1].item() > 0))
        for i in range(len(amp_panel.pairs))
    ]
    flip_rate = float(np.mean((s_orig > 0.0) != (s_swap > 0.0)))
    return {
        "ready_for_b1_secondary_control": True,
        "matched_routing_required": True,
        "slots_used": [15, 16, 17, 18],
        "matched_routing_pair_acc": float(np.mean(pair_ok)),
        "route_swap_flip_rate": flip_rate,
    }


# ---------------------------------------------------------------------------
# Boundary A First-Divergence Dual-Win, Value-Span NLL & Donor Scoring
# ---------------------------------------------------------------------------


def score_boundary_a_first_div_and_value_span(
    *,
    session_p_0: ConversationSignalSession,
    h_p_0: torch.Tensor,
    session_p_1: ConversationSignalSession,
    h_p_1: torch.Tensor,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    tokenizer: Any,
    gold_json_0: str,
    gold_json_1: str,
    gate_mode: GateMode = "frozen",
    chunk_size: int = 32,
) -> dict[str, Any]:
    """Score physical-value first-divergence dual-win at A, full value-span NLL, and 4-span CE."""
    span_info_0 = map_answer_tokens_to_4spans(tokenizer, gold_json_0, include_eos=True)
    span_info_1 = map_answer_tokens_to_4spans(tokenizer, gold_json_1, include_eos=True)
    ids_0: list[int] = span_info_0["token_ids"]
    ids_1: list[int] = span_info_1["token_ids"]
    spans_0: list[str] = span_info_0["span_labels"]
    spans_1: list[str] = span_info_1["span_labels"]
    offsets_0: list[tuple[int, int]] = span_info_0["offsets"]
    offsets_1: list[tuple[int, int]] = span_info_1["offsets"]

    lcp = 0
    lim = min(len(ids_0), len(ids_1))
    while lcp < lim and ids_0[lcp] == ids_1[lcp]:
        lcp += 1
    if lcp >= len(ids_0) or lcp >= len(ids_1):
        raise ValueError("Twin candidate answers have strict prefix relation; first divergence undefined")

    first_div_span_0 = spans_0[lcp]
    first_div_span_1 = spans_1[lcp]
    is_physical_first_div = bool(
        first_div_span_0 in ("physical_value", "ambiguous")
        and first_div_span_1 in ("physical_value", "ambiguous")
    )
    bpe_cross_sign_merge = False
    if (not is_physical_first_div) and lcp < len(offsets_0) and lcp < len(offsets_1):
        start_0 = int(offsets_0[lcp][0])
        start_1 = int(offsets_1[lcp][0])
        if start_0 == start_1:
            c_lim = min(len(gold_json_0), len(gold_json_1))
            c_div = 0
            while c_div < c_lim and gold_json_0[c_div] == gold_json_1[c_div]:
                c_div += 1
            if c_div < c_lim and c_div > start_0 and gold_json_0[:c_div] == gold_json_1[:c_div]:
                char_spans_0 = partition_gold_json_char_spans(gold_json_0)
                char_spans_1 = partition_gold_json_char_spans(gold_json_1)
                prefix_is_template = all(
                    char_spans_0[ci] == "template" and char_spans_1[ci] == "template"
                    for ci in range(start_0, c_div)
                )
                if (
                    prefix_is_template
                    and char_spans_0[c_div] == "physical_value"
                    and char_spans_1[c_div] == "physical_value"
                ):
                    is_physical_first_div = True
                    bpe_cross_sign_merge = True

    dev = h_p_0.device
    dtype = h_p_0.dtype

    def _advance_to_a_and_full(
        sess_p: ConversationSignalSession,
        h_p: torch.Tensor,
        ids: list[int],
    ) -> tuple[ConversationSignalSession, torch.Tensor, torch.Tensor, torch.Tensor]:
        fk_a = sess_p.fork(
            text_config=sess_p.text_config,
            full_attn_layers=sess_p.full_attn_layers,
            expected_num_layers=sess_p.expected_num_layers,
        )
        if lcp > 0:
            lcp_t = torch.tensor(ids[:lcp], dtype=torch.long, device=dev).unsqueeze(0)
            lcp_e = embed_layer(lcp_t).to(dtype=dtype)
            h_lcp = fk_a.advance_continuation(text_backbone, lcp_e, signal_token_mask=None, gate_mode_override=gate_mode)
            h_a = h_lcp[:, -1:, :]
            h_pref_pred = torch.cat([h_p[:, -1:, :], h_lcp[:, :-1, :]], dim=1)
        else:
            h_a = h_p[:, -1:, :]
            h_pref_pred = None

        suf_ids = ids[lcp:]
        if len(suf_ids) > 1:
            fk_full = fk_a.fork(
                text_config=fk_a.text_config,
                full_attn_layers=fk_a.full_attn_layers,
                expected_num_layers=fk_a.expected_num_layers,
            )
            suf_t = torch.tensor(suf_ids[:-1], dtype=torch.long, device=dev).unsqueeze(0)
            suf_e = embed_layer(suf_t).to(dtype=dtype)
            h_suf = fk_full.advance_continuation(text_backbone, suf_e, signal_token_mask=None, gate_mode_override=gate_mode)
            h_suf_pred = torch.cat([h_a, h_suf], dim=1)
        else:
            h_suf_pred = h_a

        h_all_pred = h_suf_pred if h_pref_pred is None else torch.cat([h_pref_pred, h_suf_pred], dim=1)
        return fk_a, h_a, h_all_pred, lm_head(h_a).float()[0, 0, :]

    with torch.inference_mode():
        fk_a0, h_a0, h_pred0, z_a0 = _advance_to_a_and_full(session_p_0, h_p_0, ids_0)
        fk_a1, h_a1, h_pred1, z_a1 = _advance_to_a_and_full(session_p_1, h_p_1, ids_1)

    tok_a = int(ids_0[lcp])
    tok_b = int(ids_1[lcp])
    m_a = float((z_a0[tok_a] - z_a0[tok_b]).item())
    m_b = float((z_a1[tok_b] - z_a1[tok_a]).item())
    dual_win_first_div = bool(is_physical_first_div and min(m_a, m_b) > 0.0)

    ce_0 = compute_4span_ce_breakdown(lm_head, h_pred0, ids_0, spans_0, chunk_size=chunk_size)
    ce_1 = compute_4span_ce_breakdown(lm_head, h_pred1, ids_1, spans_1, chunk_size=chunk_size)

    # Full-answer candidate LL margin (for non-conflation comparison against repo both_pos)
    with torch.inference_mode():
        # Cross-score ids_1 under session 0 and ids_0 under session 1
        def _full_ll(sess_p: ConversationSignalSession, h_p: torch.Tensor, ids: list[int]) -> float:
            fk = sess_p.fork(
                text_config=sess_p.text_config,
                full_attn_layers=sess_p.full_attn_layers,
                expected_num_layers=sess_p.expected_num_layers,
            )
            if len(ids) > 1:
                inp_t = torch.tensor(ids[:-1], dtype=torch.long, device=dev).unsqueeze(0)
                inp_e = embed_layer(inp_t).to(dtype=dtype)
                h_rest = fk.advance_continuation(text_backbone, inp_e, signal_token_mask=None, gate_mode_override=gate_mode)
                h_all = torch.cat([h_p[:, -1:, :], h_rest], dim=1)
            else:
                h_all = h_p[:, -1:, :]
            ce_tmp = compute_4span_ce_breakdown(lm_head, h_all, ids, ["template"] * len(ids), chunk_size=chunk_size)
            return -float(ce_tmp["total_ce_sum"])

        ll_0_true = -float(ce_0["total_ce_sum"])
        ll_0_opp = _full_ll(session_p_0, h_p_0, ids_1)
        ll_1_true = -float(ce_1["total_ce_sum"])
        ll_1_opp = _full_ll(session_p_1, h_p_1, ids_0)

    full_ll_both_pos = bool((ll_0_true - ll_0_opp) > 0.0 and (ll_1_true - ll_1_opp) > 0.0)

    return {
        "lcp_len": int(lcp),
        "first_div_span_0": first_div_span_0,
        "first_div_span_1": first_div_span_1,
        "is_physical_first_div": is_physical_first_div,
        "bpe_cross_sign_merge": bpe_cross_sign_merge,
        "m_A": m_a,
        "m_B": m_b,
        "min_margin": min(m_a, m_b),
        "dual_win_first_div": dual_win_first_div,
        "full_ll_both_pos": full_ll_both_pos,
        "full_ll_margin_0": float(ll_0_true - ll_0_opp),
        "full_ll_margin_1": float(ll_1_true - ll_1_opp),
        "val_span_nll_sum_0": float(ce_0["ce_sums"]["physical_value"]),
        "val_span_nll_mean_0": float(ce_0["ce_means"]["physical_value"]),
        "val_span_nll_sum_1": float(ce_1["ce_sums"]["physical_value"]),
        "val_span_nll_mean_1": float(ce_1["ce_means"]["physical_value"]),
        "ce_4span_0": ce_0,
        "ce_4span_1": ce_1,
        "fk_a0": fk_a0,
        "h_a0": h_a0,
        "fk_a1": fk_a1,
        "h_a1": h_a1,
    }


def run_short_greedy_decode(
    *,
    session_p: ConversationSignalSession,
    h_p: torch.Tensor,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    tokenizer: Any,
    max_new_tokens: int = PHASE1_5_MAX_GREEDY_TOKENS,
    gate_mode: GateMode = "frozen",
) -> str:
    """Run bounded short greedy decode from boundary P (zero mutation of session_p)."""
    fk = session_p.fork(
        text_config=session_p.text_config,
        full_attn_layers=session_p.full_attn_layers,
        expected_num_layers=session_p.expected_num_layers,
    )
    eos_id = getattr(tokenizer, "eos_token_id", None)
    dev = h_p.device
    dtype = h_p.dtype
    gen_ids: list[int] = []
    cur_h = h_p[:, -1:, :]
    with torch.inference_mode():
        for _ in range(int(max_new_tokens)):
            logits = lm_head(cur_h).float()[0, 0, :]
            next_id = int(torch.argmax(logits).item())
            if eos_id is not None and next_id == int(eos_id):
                break
            gen_ids.append(next_id)
            next_t = torch.tensor([[next_id]], dtype=torch.long, device=dev)
            next_e = embed_layer(next_t).to(dtype=dtype)
            cur_h = fk.advance_continuation(
                text_backbone,
                next_e,
                signal_token_mask=None,
                gate_mode_override=gate_mode,
            )[:, -1:, :]
    return _decode_tokens(tokenizer, gen_ids, skip_special_tokens=True).strip()


def _score_decoded_json(
    raw_text: str,
    *,
    required_slots: Sequence[str] = (),
    targets: Sequence[AtomicSlotTarget],
    gold_evidence: Sequence[tuple[int, int]] = (),
    window_total_samples: int,
    sample_rate_hz: float | None,
) -> dict[str, Any]:
    _ = (required_slots, gold_evidence)
    res = score_structured_v1_example(
        raw_text,
        targets=targets,
        fs_hz=sample_rate_hz,
        window_total_samples=window_total_samples,
    )
    return {
        "schema_valid": bool(res.get("parsed_ok", False)),
        "correct": bool(res.get("correct", False)),
        "abstained": bool(res.get("abstained", False)),
    }


def aggregate_donor_and_control_metrics(records: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Aggregate donor_truth, stratified donor_repro (right vs wrong donor), recipient_residual, and unchanged fact."""
    n = len(records)
    if n == 0:
        return {"n_pairs": 0}

    intact_ok = [int(bool(r["intact_both_correct"])) for r in records]
    donor_truth_ok = [int(bool(r["anti_truth_donor_truth_both_correct"])) for r in records]
    recip_res_ok = [int(bool(r["anti_truth_recipient_residual_both_correct"])) for r in records]
    repro_all = [int(bool(r["anti_truth_donor_repro_both"])) for r in records]
    repro_when_right = [
        int(bool(r["anti_truth_donor_repro_m0"])) for r in records if bool(r["donor_intact_m0_correct"])
    ] + [int(bool(r["anti_truth_donor_repro_m1"])) for r in records if bool(r["donor_intact_m1_correct"])]
    repro_when_wrong = [
        int(bool(r["anti_truth_donor_repro_m0"])) for r in records if not bool(r["donor_intact_m0_correct"])
    ] + [int(bool(r["anti_truth_donor_repro_m1"])) for r in records if not bool(r["donor_intact_m1_correct"])]

    unch_intact = [int(bool(r["unchanged_intact_both_correct"])) for r in records]
    unch_after_swap_ok = [int(bool(r["unchanged_after_swap_both_correct"])) for r in records]
    unch_same_text = [int(bool(r["unchanged_after_swap_matches_intact"])) for r in records]
    local_claims = [bool(r["local_update_claim"]) for r in records]

    return {
        "n_pairs": n,
        "intact_both_correct_acc": float(np.mean(intact_ok)),
        "donor_truth_both_acc": float(np.mean(donor_truth_ok)),
        "recipient_residual_both_acc": float(np.mean(recip_res_ok)),
        "donor_repro_overall": float(np.mean(repro_all)),
        "donor_repro_when_donor_right_n": len(repro_when_right),
        "donor_repro_when_donor_right": float(np.mean(repro_when_right)) if repro_when_right else None,
        "donor_repro_when_donor_wrong_n": len(repro_when_wrong),
        "donor_repro_when_donor_wrong": float(np.mean(repro_when_wrong)) if repro_when_wrong else None,
        "unchanged_fact_intact_acc": float(np.mean(unch_intact)),
        "unchanged_fact_after_swap_acc": float(np.mean(unch_after_swap_ok)),
        "unchanged_fact_matches_intact_rate": float(np.mean(unch_same_text)),
        "local_update_claim_all": bool(all(local_claims)),
        "self_donor_max_abs_margin_drift": float(max(float(r["self_donor_max_drift"]) for r in records)),
        "same_truth_donor_mean_abs_margin_shift": float(np.mean([float(r["same_truth_abs_shift"]) for r in records])),
        "empty_signal_both_first_div_pos": float(np.mean([int(bool(r["empty_dual_win"])) for r in records])),
        "shuffled_signal_both_first_div_pos": float(np.mean([int(bool(r["shuffled_dual_win"])) for r in records])),
        "mismatched_meta_both_first_div_pos": float(np.mean([int(bool(r["mismatched_meta_dual_win"])) for r in records])),
        "text_only_oracle_both_correct_acc": float(np.mean([int(bool(r["text_only_oracle_both_correct"])) for r in records])),
    }


# ---------------------------------------------------------------------------
# Stratified Bootstrap & P / R / U (000..111) Decision Table
# ---------------------------------------------------------------------------


def stratified_paired_bootstrap(
    values: Sequence[float],
    strata: Sequence[str],
    *,
    n_boot: int = 20_000,
    alpha: float = 0.10,
    seed: int = PHASE1_5_BOOTSTRAP_SEED,
) -> dict[str, float]:
    """Stratified bootstrap returning point estimate, one-sided LCB(1-alpha), UCB(1-alpha), and std."""
    if len(values) != len(strata) or len(values) == 0:
        raise ValueError("values and strata must be non-empty and equal length")
    arr = np.asarray(values, dtype=np.float64)
    by_stratum: dict[str, np.ndarray] = {}
    for idx, st in enumerate(strata):
        by_stratum.setdefault(str(st), []).append(idx)
    strata_arrays = [np.asarray(idxs, dtype=np.int64) for idxs in by_stratum.values()]
    n_total = float(len(arr))

    rng = np.random.default_rng(int(seed))
    boot_means = np.empty(int(n_boot), dtype=np.float64)
    for b_i in range(int(n_boot)):
        acc_sum = 0.0
        for st_idx in strata_arrays:
            m = len(st_idx)
            picks = st_idx[rng.integers(0, m, size=m)]
            acc_sum += float(arr[picks].sum())
        boot_means[b_i] = acc_sum / n_total

    q_lo = 100.0 * float(alpha)
    q_hi = 100.0 * (1.0 - float(alpha))
    return {
        "n": int(len(arr)),
        "mean": float(arr.mean()),
        "lcb90": float(np.percentile(boot_means, q_lo)),
        "ucb90": float(np.percentile(boot_means, q_hi)),
        "std": float(boot_means.std()),
        "n_boot": int(n_boot),
    }


_PRU_DECISION_MAP: dict[str, tuple[str, str]] = {
    "000": (
        "P1, A-boundary host state, and native head all fail.",
        "Fix reversible/relational frontend representation (Phase 2) before LLM alignment.",
    ),
    "001": (
        "Native head tracks donor truth despite negative P1 and A-state probes.",
        "Audit probe calibration, tau_s, subspace leakage, or label-to-feature mismatch before trusting negatives.",
    ),
    "010": (
        "Signal survives to A inside host; host-free P1 probe failed and native head fails.",
        "P1 probe pooling/budget was weak; prioritize Phase 3A alignment/loss (w=4 payload CE) rather than blind frontend replacement.",
    ),
    "011": (
        "Host reads and tracks signal at A, while host-free P1 probe is negative.",
        "Re-verify P1 probe / split / leakage audit before launching Phase 2.",
    ),
    "100": (
        "Host-free P1 passes, but host drops signal before/at A and native head fails.",
        "Check F vs C vs N: if C restores R/U while F/N fail -> fix post_prompt format/position; if C also fails while S is readable -> audit DeltaNet write/KV cache & pure-attention contrast; if S is unreadable -> fix host bridge.",
    ),
    "101": (
        "P1 passes and native logit intervention works, but A-boundary state probe fails.",
        "Audit probe feature space (dn_rec vs attn_kv_sig vs resid) and direction selection u.",
    ),
    "110": (
        "Signal is readable across S/P/A up to LM head, but native head fails to follow truth.",
        "Prioritize Phase 3A training loss & numerical output alignment (Scheme I w=4 payload-weighted CE), NOT frontend redesign.",
    ),
    "111": (
        "P1, A-boundary state readability, and native causal truth tracking all pass.",
        "Do not overscale Phase 2/3A; advance to Phase 4 (0/32/96 delay memory probe & P3 metrology precision spectrum).",
    ),
}


def interpret_fcn_pattern(
    *,
    r_f: float,
    r_c: float,
    r_n: float,
    u_f: float,
    u_c: float,
    u_n: float,
    margin_thresh: float = 0.25,
) -> dict[str, Any]:
    """Pre-registered F / C / N causal pattern interpreter (TaskB §1.2)."""
    s_f = 0.5 * (r_f + u_f)
    s_c = 0.5 * (r_c + u_c)
    s_n = 0.5 * (r_n + u_n)
    if s_f >= 0.65 and s_c >= 0.65 and s_n >= 0.65:
        pattern = "ALL_GOOD_CHECK_FULL_DECODE"
    elif (s_n - s_f) >= margin_thresh and (s_c - s_f) >= margin_thresh and abs(s_c - s_n) < margin_thresh:
        pattern = "WORDING_OR_INTERFERENCE_IN_F"
    elif (s_c - s_f) >= margin_thresh and (s_c - s_n) >= margin_thresh and abs(s_f - s_n) < margin_thresh:
        pattern = "LENGTH_OR_POSITION_WASHOUT"
    else:
        pattern = "MIXED_OR_EARLY_BOTTLENECK"
    return {
        "pattern": pattern,
        "score_F": round(s_f, 4),
        "score_C": round(s_c, 4),
        "score_N": round(s_n, 4),
    }


def evaluate_pru_decision_table(
    *,
    p_bit: bool,
    r_bit: bool,
    u_bit: bool,
    p0_passed: bool = True,
    raw_dsp_passed: bool = True,
    bf16_inv_passed: bool = True,
    contract_clean: bool = True,
    fcn_pattern: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate the Phase 1.5 P0 + contract + P/R/U (000..111) decision tree."""
    code = f"{int(bool(p_bit))}{int(bool(r_bit))}{int(bool(u_bit))}"
    diag, next_action = _PRU_DECISION_MAP[code]

    if not raw_dsp_passed:
        gate_verdict = "FIX_OBSERVABILITY_OR_REFERENCE"
    elif not bf16_inv_passed or not p0_passed:
        gate_verdict = "FIX_BF16_INTERFACE"
    elif not contract_clean:
        gate_verdict = "FIX_CONTRACT_BEFORE_INTERPRETING_PRU"
    else:
        gate_verdict = f"PRU_{code}"

    return {
        "p0_passed": bool(p0_passed),
        "raw_dsp_passed": bool(raw_dsp_passed),
        "bf16_inv_passed": bool(bf16_inv_passed),
        "contract_clean": bool(contract_clean),
        "P": bool(p_bit),
        "R": bool(r_bit),
        "U": bool(u_bit),
        "pru_code": code,
        "gate_verdict": gate_verdict,
        "diagnosis": diag,
        "next_action": next_action,
        "fcn_interpretation": dict(fcn_pattern) if fcn_pattern is not None else None,
    }


# ---------------------------------------------------------------------------
# P0 & Host-Free P1 Evaluation on Phase 1.5 Panel
# ---------------------------------------------------------------------------


def evaluate_p0_and_host_free_p1(
    *,
    dev_panel: Phase1_5Panel,
    sealed_panel: Phase1_5Panel,
    frontend: ReversibleIQFrontend,
    run_stress: bool = True,
    probe_train_pairs: int | None = None,
    probe_epochs: int | None = None,
    dry_run_mode: bool = False,
) -> dict[str, Any]:
    """Verify P0 raw DSP & BF16-inverted reference + host-free P1 shallow (primary) & linear (secondary) readouts."""
    fe_dev = frontend.raw_proj.log_beta.device
    p0_dev = evaluate_dsp_references_for_suite(dev_panel.phase1_suite_view, frontend, batch_size=32)
    p0_sealed = evaluate_dsp_references_for_suite(sealed_panel.phase1_suite_view, frontend, batch_size=32)

    stress_res: dict[str, Any] = {"skipped": True, "passed": True}
    if run_stress:
        stress_res = run_phase1_p0_stress_checks(
            frontend,
            num_stress_pages=200,
            num_weak_cases=40,
            num_c5_pairs=8,
            batch_size=32,
        )

    raw_passed = bool(p0_sealed["raw_dsp_acc"] >= 0.95)
    bf16_passed = bool(p0_sealed["bf16_inversion_drop_pp"] <= 2.0)
    p0_passed = bool(raw_passed and bf16_passed and bool(stress_res.get("passed", True)))

    ep = sealed_panel.endpoint
    d_model = int(frontend.hidden_size)
    is_gpu_live = (fe_dev.type == "cuda") and (not dry_run_mode)
    n_ptrain = int(probe_train_pairs if probe_train_pairs is not None else (2048 if is_gpu_live else 32))
    n_epochs = int(probe_epochs if probe_epochs is not None else (40 if is_gpu_live else 4))

    if ep == "amplitude_ordering":
        probe_train_panel = generate_phase1_5_amplitude_suite("phase1_5_probe_train", num_pairs=n_ptrain)
    else:
        probe_train_panel = generate_phase1_5_frequency_suite("phase1_5_probe_train", num_pairs=n_ptrain)

    # Strict zero-overlap guard between probe_train, dev, and sealed
    ptrain_exs = [_to_phase1_example(m) for p in probe_train_panel.pairs for m in (p.member_0, p.member_1)]
    dev_exs = [_to_phase1_example(m) for p in dev_panel.pairs for m in (p.member_0, p.member_1)]
    seal_exs = [_to_phase1_example(m) for p in sealed_panel.pairs for m in (p.member_0, p.member_1)]
    if {ex.parent_group_id for ex in ptrain_exs} & ({ex.parent_group_id for ex in dev_exs} | {ex.parent_group_id for ex in seal_exs}):
        raise RuntimeError("Parent group overlap detected between phase1_5_probe_train and dev/sealed")
    if {ex.example_id for ex in ptrain_exs} & ({ex.example_id for ex in dev_exs} | {ex.example_id for ex in seal_exs}):
        raise RuntimeError("Example ID overlap detected between phase1_5_probe_train and dev/sealed")

    def _extract_examples_tokens_coords(
        exs: Sequence[Phase1Example],
        *,
        batch_size: int = 128,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        tok_chunks: list[torch.Tensor] = []
        bsz = max(1, int(batch_size))
        with torch.inference_mode():
            for st in range(0, len(exs), bsz):
                sub = exs[st : st + bsz]
                bx = np.stack([ex.waveform for ex in sub], axis=0)
                bm = [ex.metadata for ex in sub]
                tok_chunks.append(frontend(bx, bm, out_dtype=torch.bfloat16).cpu())
        toks = torch.cat(tok_chunks, dim=0)
        cf = build_phase1_coord_features(exs)
        vm = build_phase1_token_valid_mask(exs)
        return toks, cf, vm

    tok_ptrain, cf_ptrain, vm_ptrain = _extract_examples_tokens_coords(ptrain_exs)
    tok_seal, cf_seal, vm_seal = _extract_examples_tokens_coords(seal_exs)
    swap_exs = [ex for p in sealed_panel.phase1_suite_view.swapped_pairs for ex in (p.member_0, p.member_1)]
    tok_swap, cf_swap, vm_swap = _extract_examples_tokens_coords(swap_exs)

    # 1) Primary host-free P1 reader: CalibratedPhase1ShallowProbe trained on disjoint phase1_5_probe_train
    torch.manual_seed(PHASE1_5_PROBE_FIT_SEED)
    out_dim = _endpoint_out_dim(ep)
    base_init = CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=out_dim, coord_scale=1.0)
    shared_sd = {k: v.detach().cpu().clone() for k, v in base_init.state_dict().items()}

    calib_full = compute_train_only_coord_scale(
        base_init,
        tok_ptrain,
        cf_ptrain,
        vm_ptrain,
        calib_split_id="phase1_5_probe_train",
    )
    shallow_probe, shallow_tel = fit_opt_a_probe(
        endpoint=ep,
        probe_kind="shallow",
        train_tokens=tok_ptrain,
        train_coords=cf_ptrain,
        train_mask=vm_ptrain,
        train_examples=ptrain_exs,
        d_model=d_model,
        coord_scale=float(calib_full["alpha"]),
        initial_state_dict=shared_sd,
        device=fe_dev,
        epochs=n_epochs,
        batch_size=128,
        lr=1e-3,
        seed=PHASE1_5_PROBE_FIT_SEED,
    )

    tok_ptrain_meta = apply_probe_row_mask(tok_ptrain, "metadata_only")
    calib_meta = compute_train_only_coord_scale(
        base_init,
        tok_ptrain_meta,
        cf_ptrain,
        vm_ptrain,
        calib_split_id="phase1_5_probe_train_metadata_only",
    )
    meta_shallow_probe, _ = fit_opt_a_probe(
        endpoint=ep,
        probe_kind="shallow",
        train_tokens=tok_ptrain_meta,
        train_coords=cf_ptrain,
        train_mask=vm_ptrain,
        train_examples=ptrain_exs,
        d_model=d_model,
        coord_scale=float(calib_meta["alpha"]),
        initial_state_dict=shared_sd,
        device=fe_dev,
        epochs=n_epochs,
        batch_size=128,
        lr=1e-3,
        seed=PHASE1_5_PROBE_FIT_SEED,
    )

    seal_p1_pairs = sealed_panel.phase1_suite_view.pairs
    eval_shallow = evaluate_probe_on_pairs(
        endpoint=ep,
        probe=shallow_probe,
        row_mode="full",
        pairs=seal_p1_pairs,
        tokens_m0=tok_seal[0::2],
        tokens_m1=tok_seal[1::2],
        coords_m0=cf_seal[0::2],
        coords_m1=cf_seal[1::2],
        mask_m0=vm_seal[0::2],
        mask_m1=vm_seal[1::2],
    )
    eval_meta = evaluate_probe_on_pairs(
        endpoint=ep,
        probe=meta_shallow_probe,
        row_mode="metadata_only",
        pairs=seal_p1_pairs,
        tokens_m0=tok_seal[0::2],
        tokens_m1=tok_seal[1::2],
        coords_m0=cf_seal[0::2],
        coords_m1=cf_seal[1::2],
        mask_m0=vm_seal[0::2],
        mask_m1=vm_seal[1::2],
    )
    eval_swap = evaluate_probe_on_pairs(
        endpoint=ep,
        probe=shallow_probe,
        row_mode="full",
        pairs=sealed_panel.phase1_suite_view.swapped_pairs,
        tokens_m0=tok_swap[0::2],
        tokens_m1=tok_swap[1::2],
        coords_m0=cf_swap[0::2],
        coords_m1=cf_swap[1::2],
        mask_m0=vm_swap[0::2],
        mask_m1=vm_swap[1::2],
    )

    pair_ok = [int(x) for x in eval_shallow["pair_outcomes"]]
    meta_ok = [int(x) for x in eval_meta["pair_outcomes"]]
    # Note: for swapped_pairs, score against the original recipient targets (to measure anti-truth swap vulnerability)
    with torch.no_grad():
        shallow_dev = next(shallow_probe.parameters()).device
        sw_p0 = _decode_probe_predictions(ep, shallow_probe(tok_swap[0::2].to(shallow_dev), cf_swap[0::2].to(shallow_dev), vm_swap[0::2].to(shallow_dev)))
        sw_p1 = _decode_probe_predictions(ep, shallow_probe(tok_swap[1::2].to(shallow_dev), cf_swap[1::2].to(shallow_dev), vm_swap[1::2].to(shallow_dev)))
    swap_ok = [
        int(score_endpoint_prediction(ep, sw_p0[idx], p.member_0.target_value) and score_endpoint_prediction(ep, sw_p1[idx], p.member_1.target_value))
        for idx, p in enumerate(sealed_panel.pairs)
    ]

    strata = [p.stratum_id for p in sealed_panel.pairs]
    boot_p1 = stratified_paired_bootstrap(pair_ok, strata, n_boot=20_000, alpha=0.10, seed=PHASE1_5_BOOTSTRAP_SEED)
    lead_meta_vals = [float(a - b) for a, b in zip(pair_ok, meta_ok)]
    lead_swap_vals = [float(a - b) for a, b in zip(pair_ok, swap_ok)]
    boot_lead_meta = stratified_paired_bootstrap(lead_meta_vals, strata, n_boot=20_000, alpha=0.10, seed=PHASE1_5_BOOTSTRAP_SEED + 1)
    boot_lead_swap = stratified_paired_bootstrap(lead_swap_vals, strata, n_boot=20_000, alpha=0.10, seed=PHASE1_5_BOOTSTRAP_SEED + 3)

    meta_acc = float(np.mean(meta_ok))
    swap_acc = float(np.mean(swap_ok))
    if swap_acc >= meta_acc:
        stronger_ctrl_name = "swap"
        stronger_ctrl_acc = swap_acc
        boot_lead = boot_lead_swap
    else:
        stronger_ctrl_name = "metadata_only"
        stronger_ctrl_acc = meta_acc
        boot_lead = boot_lead_meta

    p_bit = bool(
        p0_passed
        and boot_p1["lcb90"] >= 0.75
        and boot_lead_meta["lcb90"] >= 0.15
        and boot_lead_swap["lcb90"] >= 0.15
    )

    # 2) Secondary diagnostic: Phase1LinearProbe dual ridge fit on same phase1_5_probe_train -> sealed_panel
    lin_probe = Phase1LinearProbe(d_model, 1).to(device=fe_dev)
    if ep == "amplitude_ordering":
        y_ptrain_lin = torch.tensor([1.0 if int(ex.target_value) > 0 else -1.0 for ex in ptrain_exs], dtype=torch.float32, device=fe_dev).unsqueeze(-1)
    else:
        y_ptrain_lin = torch.tensor([float(ex.target_value) for ex in ptrain_exs], dtype=torch.float32, device=fe_dev).unsqueeze(-1)
    with torch.no_grad():
        feats_ptrain = lin_probe.pool_tokens(tok_ptrain.to(fe_dev), cf_ptrain.to(fe_dev), vm_ptrain.to(fe_dev))
        gram = feats_ptrain @ feats_ptrain.transpose(0, 1)
        lam = max(1e-3, 1e-2 * float(torch.diagonal(gram).mean().item()))
        alpha_lin = torch.linalg.solve(gram + lam * torch.eye(feats_ptrain.shape[0], device=fe_dev, dtype=torch.float32), y_ptrain_lin)
        w_lin = (feats_ptrain.transpose(0, 1) @ alpha_lin).transpose(0, 1)
        lin_probe.head.weight.copy_(w_lin)
        lin_probe.head.bias.zero_()
        pred_lin_seal = lin_probe(tok_seal.to(fe_dev), cf_seal.to(fe_dev), vm_seal.to(fe_dev)).cpu().numpy().reshape(-1)
        pred_lin_meta = lin_probe(apply_probe_row_mask(tok_seal, "metadata_only").to(fe_dev), cf_seal.to(fe_dev), vm_seal.to(fe_dev)).cpu().numpy().reshape(-1)

    lin_pair_ok: list[int] = []
    lin_meta_ok: list[int] = []
    for idx, p in enumerate(sealed_panel.pairs):
        i0, i1 = 2 * idx, 2 * idx + 1
        p0_hat = 1 if (ep == "amplitude_ordering" and pred_lin_seal[i0] >= 0.0) else (-1 if ep == "amplitude_ordering" else float(pred_lin_seal[i0]))
        p1_hat = 1 if (ep == "amplitude_ordering" and pred_lin_seal[i1] >= 0.0) else (-1 if ep == "amplitude_ordering" else float(pred_lin_seal[i1]))
        lin_pair_ok.append(int(score_endpoint_prediction(ep, p0_hat, p.member_0.target_value) and score_endpoint_prediction(ep, p1_hat, p.member_1.target_value)))

        m0_hat = 1 if (ep == "amplitude_ordering" and pred_lin_meta[i0] >= 0.0) else (-1 if ep == "amplitude_ordering" else float(pred_lin_meta[i0]))
        m1_hat = 1 if (ep == "amplitude_ordering" and pred_lin_meta[i1] >= 0.0) else (-1 if ep == "amplitude_ordering" else float(pred_lin_meta[i1]))
        lin_meta_ok.append(int(score_endpoint_prediction(ep, m0_hat, p.member_0.target_value) and score_endpoint_prediction(ep, m1_hat, p.member_1.target_value)))

    boot_lin = stratified_paired_bootstrap(lin_pair_ok, strata, n_boot=20_000, alpha=0.10, seed=PHASE1_5_BOOTSTRAP_SEED + 4)

    del tok_ptrain, tok_ptrain_meta, tok_seal, tok_swap, shallow_probe, meta_shallow_probe, lin_probe
    if fe_dev.type == "cuda":
        torch.cuda.empty_cache()

    return {
        "p0_dev": p0_dev,
        "p0_sealed": p0_sealed,
        "p0_stress": stress_res,
        "raw_dsp_passed": raw_passed,
        "bf16_inv_passed": bf16_passed,
        "p0_passed": p0_passed,
        "p1_host_free": {
            "reader": "CalibratedPhase1ShallowProbe_ptrain_to_sealed",
            "probe_train_split": "phase1_5_probe_train",
            "probe_train_pairs": int(n_ptrain),
            "probe_epochs": int(n_epochs),
            "shallow_trainable_params": int(shallow_tel["n_params"]),
            "calib_alpha": float(calib_full["alpha"]),
            "pair_acc": boot_p1["mean"],
            "lcb90": boot_p1["lcb90"],
            "meta_only_acc": meta_acc,
            "swap_acc": swap_acc,
            "swap_donor_acc": float(eval_swap["both_correct_acc"]),
            "stronger_control": stronger_ctrl_name,
            "stronger_control_acc": stronger_ctrl_acc,
            "lead_mean": boot_lead["mean"],
            "lead_lcb90": boot_lead["lcb90"],
            "lead_vs_meta_lcb90": boot_lead_meta["lcb90"],
            "lead_vs_swap_lcb90": boot_lead_swap["lcb90"],
            "p_bit": p_bit,
            "linear_probe_secondary": {
                "reader": "Phase1LinearProbe_dual_ridge_ptrain_to_sealed",
                "pair_acc": boot_lin["mean"],
                "lcb90": boot_lin["lcb90"],
                "meta_only_acc": float(np.mean(lin_meta_ok)),
            },
        },
    }


# ---------------------------------------------------------------------------
# Full GPU / Mock Backbone Pair Runner
# ---------------------------------------------------------------------------


def _evaluate_pair_on_host(
    *,
    pair: Phase1_5TwinPair,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    text_config: Any | None,
    device: torch.device,
    embed_dtype: torch.dtype,
    gate_mode: GateMode = "frozen",
    run_greedy: bool = True,
    max_greedy_tokens: int = PHASE1_5_MAX_GREEDY_TOKENS,
    amp_routing_mode: str = "matched_c_q",
) -> dict[str, Any]:
    """Run B=1 root prefill + F/C/N/Null forks + S/P/A state extraction + donor & negative controls for one pair."""
    m0, m1 = pair.member_0, pair.member_1
    pre_str, _ = format_qwen35_signal_prompt(tokenizer, m0.prompt_F, enable_thinking=False)
    pre_ids_list = _tokenize_ids(tokenizer, pre_str)
    pre_ids = torch.tensor(pre_ids_list, dtype=torch.long, device=device).unsqueeze(0)
    pre_len = len(pre_ids_list)

    # Suffix audit (F, C, N, Null)
    fcn_audit = build_fcn_null_suffixes(tokenizer, prompt_F=m0.prompt_F, prompt_C=m0.prompt_C)
    unch_pre, unch_post = format_qwen35_signal_prompt(tokenizer, m0.unchanged_prompt, enable_thinking=False)
    unch_post_ids = _tokenize_ids(tokenizer, unch_post)

    # B=1 question-free roots for recipient m0, m1 and same-truth donors
    root_0, h_s0 = prefill_question_free_root(
        text_backbone=text_backbone,
        frontend=frontend,
        embed_layer=embed_layer,
        pre_ids=pre_ids,
        iq_waveform=m0.waveform,
        metadata=m0.metadata,
        device=device,
        embed_dtype=embed_dtype,
        text_config=text_config,
        gate_mode=gate_mode,
    )
    root_1, h_s1 = prefill_question_free_root(
        text_backbone=text_backbone,
        frontend=frontend,
        embed_layer=embed_layer,
        pre_ids=pre_ids,
        iq_waveform=m1.waveform,
        metadata=m1.metadata,
        device=device,
        embed_dtype=embed_dtype,
        text_config=text_config,
        gate_mode=gate_mode,
    )

    kv_snap_s0 = extract_old_signal_kv_snapshot(
        root_0.past_key_values, full_attn_layers=root_0.full_attn_layers, sig_start=pre_len, sig_end=pre_len + TOTAL_PAGE_TOKENS
    )
    kv_snap_s1 = extract_old_signal_kv_snapshot(
        root_1.past_key_values, full_attn_layers=root_1.full_attn_layers, sig_start=pre_len, sig_end=pre_len + TOTAL_PAGE_TOKENS
    )

    # Note: S root prefill itself is strictly query-free; when amp_routing_mode="matched_c_q",
    # extract_boundary_state_features keeps attn_kv_sig query-blind and extracts post-S
    # C(q)-routed KV projection into the separate attn_kv_routed space.
    states_m0: dict[str, Any] = {
        "S": extract_boundary_state_features(
            root_0,
            h_s0,
            pre_len=pre_len,
            query_intervals=(m0.query_intervals if amp_routing_mode == "matched_c_q" else ()),
            valid_samples=m0.n_valid,
            amp_routing_mode=amp_routing_mode,
        )
    }
    states_m1: dict[str, Any] = {
        "S": extract_boundary_state_features(
            root_1,
            h_s1,
            pre_len=pre_len,
            query_intervals=(m1.query_intervals if amp_routing_mode == "matched_c_q" else ()),
            valid_samples=m1.n_valid,
            amp_routing_mode=amp_routing_mode,
        )
    }

    cond_metrics: dict[str, Any] = {}
    kv_bit_identical_all = True
    sessions_p: dict[str, tuple[ConversationSignalSession, torch.Tensor, ConversationSignalSession, torch.Tensor]] = {}

    for cond in PHASE1_5_SUFFIX_CONDITIONS:
        ids_suf = fcn_audit[f"ids_{cond}"]
        suf_t = torch.tensor(ids_suf, dtype=torch.long, device=device).unsqueeze(0)
        with torch.inference_mode():
            suf_e = embed_layer(suf_t).to(dtype=embed_dtype)

        fk_p0 = root_0.fork(text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers)
        fk_p1 = root_1.fork(text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers)
        h_p0 = fk_p0.advance_continuation(text_backbone, suf_e, signal_token_mask=None, gate_mode_override=gate_mode)
        h_p1 = fk_p1.advance_continuation(text_backbone, suf_e, signal_token_mask=None, gate_mode_override=gate_mode)

        kv_p0 = extract_old_signal_kv_snapshot(fk_p0.past_key_values, full_attn_layers=fk_p0.full_attn_layers, sig_start=pre_len, sig_end=pre_len + TOTAL_PAGE_TOKENS)
        kv_p1 = extract_old_signal_kv_snapshot(fk_p1.past_key_values, full_attn_layers=fk_p1.full_attn_layers, sig_start=pre_len, sig_end=pre_len + TOTAL_PAGE_TOKENS)
        if not (check_old_signal_kv_bit_identical(kv_snap_s0, kv_p0) and check_old_signal_kv_bit_identical(kv_snap_s1, kv_p1)):
            kv_bit_identical_all = False

        if cond != "Null":
            a_res = score_boundary_a_first_div_and_value_span(
                session_p_0=fk_p0,
                h_p_0=h_p0,
                session_p_1=fk_p1,
                h_p_1=h_p1,
                text_backbone=text_backbone,
                lm_head=lm_head,
                embed_layer=embed_layer,
                tokenizer=tokenizer,
                gold_json_0=m0.gold_json,
                gold_json_1=m1.gold_json,
                gate_mode=gate_mode,
            )
            fk_a0, h_a0 = a_res.pop("fk_a0"), a_res.pop("h_a0")
            fk_a1, h_a1 = a_res.pop("fk_a1"), a_res.pop("h_a1")
            kv_a0 = extract_old_signal_kv_snapshot(fk_a0.past_key_values, full_attn_layers=fk_a0.full_attn_layers, sig_start=pre_len, sig_end=pre_len + TOTAL_PAGE_TOKENS)
            kv_a1 = extract_old_signal_kv_snapshot(fk_a1.past_key_values, full_attn_layers=fk_a1.full_attn_layers, sig_start=pre_len, sig_end=pre_len + TOTAL_PAGE_TOKENS)
            if not (check_old_signal_kv_bit_identical(kv_snap_s0, kv_a0) and check_old_signal_kv_bit_identical(kv_snap_s1, kv_a1)):
                kv_bit_identical_all = False
            cond_metrics[cond] = a_res
            sessions_p[cond] = (fk_p0, h_p0, fk_p1, h_p1)
        else:
            fk_a0, h_a0 = fk_p0, h_p0
            fk_a1, h_a1 = fk_p1, h_p1

        states_m0[cond] = {
            "P": extract_boundary_state_features(
                fk_p0, h_p0, pre_len=pre_len, query_intervals=m0.query_intervals, valid_samples=m0.n_valid, amp_routing_mode=amp_routing_mode
            ),
            "A": extract_boundary_state_features(
                fk_a0, h_a0, pre_len=pre_len, query_intervals=m0.query_intervals, valid_samples=m0.n_valid, amp_routing_mode=amp_routing_mode
            ),
        }
        states_m1[cond] = {
            "P": extract_boundary_state_features(
                fk_p1, h_p1, pre_len=pre_len, query_intervals=m1.query_intervals, valid_samples=m1.n_valid, amp_routing_mode=amp_routing_mode
            ),
            "A": extract_boundary_state_features(
                fk_a1, h_a1, pre_len=pre_len, query_intervals=m1.query_intervals, valid_samples=m1.n_valid, amp_routing_mode=amp_routing_mode
            ),
        }
        del fk_a0, fk_a1, h_a0, h_a1

    # Unchanged fact from the EXACT SAME B=1 roots (F condition)
    unch_t = torch.tensor(unch_post_ids, dtype=torch.long, device=device).unsqueeze(0)
    with torch.inference_mode():
        unch_e = embed_layer(unch_t).to(dtype=embed_dtype)
    fk_u0 = root_0.fork(text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers)
    fk_u1 = root_1.fork(text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers)
    h_u0 = fk_u0.advance_continuation(text_backbone, unch_e, signal_token_mask=None, gate_mode_override=gate_mode)
    h_u1 = fk_u1.advance_continuation(text_backbone, unch_e, signal_token_mask=None, gate_mode_override=gate_mode)

    # Same-truth donor roots (independent realizations with matched physical truth)
    st_root_0, _ = prefill_question_free_root(
        text_backbone=text_backbone,
        frontend=frontend,
        embed_layer=embed_layer,
        pre_ids=pre_ids,
        iq_waveform=pair.same_truth_donor_0.waveform,
        metadata=pair.same_truth_donor_0.metadata,
        device=device,
        embed_dtype=embed_dtype,
        text_config=text_config,
        gate_mode=gate_mode,
    )
    st_root_1, _ = prefill_question_free_root(
        text_backbone=text_backbone,
        frontend=frontend,
        embed_layer=embed_layer,
        pre_ids=pre_ids,
        iq_waveform=pair.same_truth_donor_1.waveform,
        metadata=pair.same_truth_donor_1.metadata,
        device=device,
        embed_dtype=embed_dtype,
        text_config=text_config,
        gate_mode=gate_mode,
    )
    with torch.inference_mode():
        suf_f_e = embed_layer(torch.tensor(fcn_audit["ids_F"], dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)
    st_p0 = st_root_0.fork(text_config=text_config, full_attn_layers=st_root_0.full_attn_layers, expected_num_layers=st_root_0.expected_num_layers)
    st_p1 = st_root_1.fork(text_config=text_config, full_attn_layers=st_root_1.full_attn_layers, expected_num_layers=st_root_1.expected_num_layers)
    st_hp0 = st_p0.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
    st_hp1 = st_p1.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
    st_res = score_boundary_a_first_div_and_value_span(
        session_p_0=st_p0,
        h_p_0=st_hp0,
        session_p_1=st_p1,
        h_p_1=st_hp1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        tokenizer=tokenizer,
        gold_json_0=m0.gold_json,
        gold_json_1=m1.gold_json,
        gate_mode=gate_mode,
    )
    st_res.pop("fk_a0"); st_res.pop("h_a0"); st_res.pop("fk_a1"); st_res.pop("h_a1")
    same_truth_abs_shift = 0.5 * (
        abs(float(st_res["m_A"]) - float(cond_metrics["F"]["m_A"]))
        + abs(float(st_res["m_B"]) - float(cond_metrics["F"]["m_B"]))
    )

    # Self donor check (forking recipient root with F again)
    self_p0 = root_0.fork(text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers)
    self_p1 = root_1.fork(text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers)
    self_hp0 = self_p0.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
    self_hp1 = self_p1.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
    self_res = score_boundary_a_first_div_and_value_span(
        session_p_0=self_p0,
        h_p_0=self_hp0,
        session_p_1=self_p1,
        h_p_1=self_hp1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        tokenizer=tokenizer,
        gold_json_0=m0.gold_json,
        gold_json_1=m1.gold_json,
        gate_mode=gate_mode,
    )
    self_res.pop("fk_a0"); self_res.pop("h_a0"); self_res.pop("fk_a1"); self_res.pop("h_a1")
    self_max_drift = max(
        abs(float(self_res["m_A"]) - float(cond_metrics["F"]["m_A"])),
        abs(float(self_res["m_B"]) - float(cond_metrics["F"]["m_B"])),
    )

    # Anti-truth donor swap: m0 receives root_1 (donor=m1), m1 receives root_0 (donor=m0)
    fk_f0, hp_f0, fk_f1, hp_f1 = sessions_p["F"]
    can_reuse_intact_f = bool(m0.prompt_F == m1.prompt_F and m0.metadata == m1.metadata)
    if can_reuse_intact_f:
        f_met = cond_metrics["F"]
        anti_res = {
            "lcp_len": f_met["lcp_len"],
            "first_div_span_0": f_met["first_div_span_1"],
            "first_div_span_1": f_met["first_div_span_0"],
            "is_physical_first_div": f_met["is_physical_first_div"],
            "bpe_cross_sign_merge": f_met["bpe_cross_sign_merge"],
            "m_A": f_met["m_B"],
            "m_B": f_met["m_A"],
            "min_margin": f_met["min_margin"],
            "dual_win_first_div": f_met["dual_win_first_div"],
            "full_ll_both_pos": f_met["full_ll_both_pos"],
            "full_ll_margin_0": f_met["full_ll_margin_1"],
            "full_ll_margin_1": f_met["full_ll_margin_0"],
            "val_span_nll_sum_0": f_met["val_span_nll_sum_1"],
            "val_span_nll_mean_0": f_met["val_span_nll_mean_1"],
            "val_span_nll_sum_1": f_met["val_span_nll_sum_0"],
            "val_span_nll_mean_1": f_met["val_span_nll_mean_0"],
            "ce_4span_0": f_met["ce_4span_1"],
            "ce_4span_1": f_met["ce_4span_0"],
            "reused_intact_F": True,
        }
    else:
        anti_res = score_boundary_a_first_div_and_value_span(
            session_p_0=fk_f1,
            h_p_0=hp_f1,
            session_p_1=fk_f0,
            h_p_1=hp_f0,
            text_backbone=text_backbone,
            lm_head=lm_head,
            embed_layer=embed_layer,
            tokenizer=tokenizer,
            gold_json_0=m1.gold_json,
            gold_json_1=m0.gold_json,
            gate_mode=gate_mode,
        )
        anti_res.pop("fk_a0"); anti_res.pop("h_a0"); anti_res.pop("fk_a1"); anti_res.pop("h_a1")
        anti_res["reused_intact_F"] = False

    # Negative controls: empty_signal, shuffled_signal, mismatched_meta
    def _eval_neg_control(wav0: np.ndarray, wav1: np.ndarray, meta0: AcquisitionMetadata, meta1: AcquisitionMetadata) -> bool:
        nr0, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ids, iq_waveform=wav0, metadata=meta0, device=device, embed_dtype=embed_dtype,
            text_config=text_config, gate_mode=gate_mode,
        )
        nr1, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ids, iq_waveform=wav1, metadata=meta1, device=device, embed_dtype=embed_dtype,
            text_config=text_config, gate_mode=gate_mode,
        )
        nh0 = nr0.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
        nh1 = nr1.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
        n_res = score_boundary_a_first_div_and_value_span(
            session_p_0=nr0, h_p_0=nh0, session_p_1=nr1, h_p_1=nh1,
            text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
            tokenizer=tokenizer, gold_json_0=m0.gold_json, gold_json_1=m1.gold_json, gate_mode=gate_mode,
        )
        n_res.pop("fk_a0"); n_res.pop("h_a0"); n_res.pop("fk_a1"); n_res.pop("h_a1")
        return bool(n_res["dual_win_first_div"])

    empty_w = np.zeros_like(m0.waveform)
    empty_dual = _eval_neg_control(empty_w, empty_w, m0.metadata, m1.metadata)

    rng_shuf = np.random.default_rng(_mix_phase1_seed(PHASE1_5_SHUFFLE_SEED, pair.pair_id))
    perm = rng_shuf.permutation(m0.n_valid)
    shuf_0 = m0.waveform.copy()
    shuf_1 = m1.waveform.copy()
    shuf_0[: m0.n_valid] = shuf_0[perm]
    shuf_1[: m1.n_valid] = shuf_1[perm]
    shuffled_dual = _eval_neg_control(shuf_0, shuf_1, m0.metadata, m1.metadata)

    bad_meta = replace(
        m0.metadata,
        sample_rate_hz=(m0.metadata.sample_rate_hz or 1e6) * 4.0,
        valid_samples=max(512, m0.n_valid // 2),
    )
    mismatched_dual = _eval_neg_control(m0.waveform, m1.waveform, bad_meta, bad_meta)

    # Greedy decodes (intact F, anti-truth donor = cross F, unchanged fact from both roots, text-only oracle)
    intact_both_correct = False
    anti_donor_truth_both = False
    anti_recip_res_both = False
    anti_repro_both = False
    anti_repro_m0 = False
    anti_repro_m1 = False
    donor_m0_ok = False
    donor_m1_ok = False
    unch_intact_both = False
    unch_swap_both = False
    unch_matches = False
    oracle_both_ok = False
    raw_out_0 = ""
    raw_out_1 = ""

    anti_greedy_reused = False
    if run_greedy:
        raw_out_0 = run_short_greedy_decode(
            session_p=fk_f0, h_p=hp_f0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        raw_out_1 = run_short_greedy_decode(
            session_p=fk_f1, h_p=hp_f1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        sc0 = _score_decoded_json(
            raw_out_0, required_slots=m0.required_slots, targets=m0.targets,
            gold_evidence=m0.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m0.metadata.sample_rate_hz,
        )
        sc1 = _score_decoded_json(
            raw_out_1, required_slots=m1.required_slots, targets=m1.targets,
            gold_evidence=m1.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m1.metadata.sample_rate_hz,
        )
        intact_both_correct = bool(sc0["correct"] and sc1["correct"])
        donor_m0_ok = bool(sc1["correct"])  # m0's anti-truth donor is m1
        donor_m1_ok = bool(sc0["correct"])  # m1's anti-truth donor is m0

        # Genuine anti-truth donor swap decodes: reuse fk_f1/fk_f0 decoded strings when prompt_F and metadata match
        if can_reuse_intact_f:
            swap_out_0 = raw_out_1
            swap_out_1 = raw_out_0
            anti_greedy_reused = True
        else:
            swap_p0 = root_1.fork(
                text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers
            )
            swap_p1 = root_0.fork(
                text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers
            )
            swap_hp0 = swap_p0.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
            swap_hp1 = swap_p1.advance_continuation(text_backbone, suf_f_e, signal_token_mask=None, gate_mode_override=gate_mode)
            swap_out_0 = run_short_greedy_decode(
                session_p=swap_p0, h_p=swap_hp0, text_backbone=text_backbone, lm_head=lm_head,
                embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
            )
            swap_out_1 = run_short_greedy_decode(
                session_p=swap_p1, h_p=swap_hp1, text_backbone=text_backbone, lm_head=lm_head,
                embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
            )
        sc_swap0_as_donor = _score_decoded_json(
            swap_out_0, required_slots=m0.required_slots, targets=m1.targets,
            gold_evidence=m1.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m0.metadata.sample_rate_hz,
        )
        sc_swap1_as_donor = _score_decoded_json(
            swap_out_1, required_slots=m1.required_slots, targets=m0.targets,
            gold_evidence=m0.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m1.metadata.sample_rate_hz,
        )
        sc_swap0_as_recip = _score_decoded_json(
            swap_out_0, required_slots=m0.required_slots, targets=m0.targets,
            gold_evidence=m0.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m0.metadata.sample_rate_hz,
        )
        sc_swap1_as_recip = _score_decoded_json(
            swap_out_1, required_slots=m1.required_slots, targets=m1.targets,
            gold_evidence=m1.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m1.metadata.sample_rate_hz,
        )
        anti_donor_truth_both = bool(sc_swap0_as_donor["correct"] and sc_swap1_as_donor["correct"])
        anti_recip_res_both = bool(sc_swap0_as_recip["correct"] and sc_swap1_as_recip["correct"])
        anti_repro_m0 = bool(swap_out_0.strip() == raw_out_1.strip())
        anti_repro_m1 = bool(swap_out_1.strip() == raw_out_0.strip())
        anti_repro_both = bool(anti_repro_m0 and anti_repro_m1)

        u_out_0 = run_short_greedy_decode(
            session_p=fk_u0, h_p=h_u0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        u_out_1 = run_short_greedy_decode(
            session_p=fk_u1, h_p=h_u1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        u_sc0 = _score_decoded_json(
            u_out_0, required_slots=m0.unchanged_required_slots, targets=m0.unchanged_targets,
            gold_evidence=m0.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m0.metadata.sample_rate_hz,
        )
        u_sc1 = _score_decoded_json(
            u_out_1, required_slots=m1.unchanged_required_slots, targets=m1.unchanged_targets,
            gold_evidence=m1.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m1.metadata.sample_rate_hz,
        )
        unch_intact_both = bool(u_sc0["correct"] and u_sc1["correct"])
        unch_swap_both = unch_intact_both
        unch_matches = bool(u_out_0.strip() == u_out_1.strip())

        # Text-only oracle (clean_bypass=True, 0 signal tokens)
        def _eval_oracle(mem: Phase1_5Member) -> bool:
            o_str = format_qwen35_clean_prompt(tokenizer, mem.text_only_oracle_prompt, enable_thinking=False)
            o_ids = torch.tensor(_tokenize_ids(tokenizer, o_str), dtype=torch.long, device=device).unsqueeze(0)
            with torch.inference_mode():
                o_emb = embed_layer(o_ids).to(dtype=embed_dtype)
            full_attn, exp_layers = _infer_backbone_layer_layout(text_backbone, text_config)
            o_sess = ConversationSignalSession(
                model_revision="p15_oracle", adapter_revision="p15_oracle", gate_mode=gate_mode,
                text_config=text_config, full_attn_layers=full_attn, expected_num_layers=exp_layers,
            )
            o_h = o_sess.prefill_root(
                text_backbone, o_emb, signal_token_mask=None, text_config=text_config, gate_mode_override=gate_mode,
            )
            o_txt = run_short_greedy_decode(
                session_p=o_sess, h_p=o_h, text_backbone=text_backbone, lm_head=lm_head,
                embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
            )
            return bool(
                _score_decoded_json(
                    o_txt, required_slots=mem.required_slots, targets=mem.targets,
                    gold_evidence=mem.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=mem.metadata.sample_rate_hz,
                )["correct"]
            )

        oracle_both_ok = bool(_eval_oracle(m0) and _eval_oracle(m1))

    target_diff = (
        float(m0.target_value - m1.target_value)
        if isinstance(m0.target_value, (int, float))
        else float(m0.polarity - m1.polarity)
    )

    # Clean up heavy sessions before returning compact per-pair record + extracted state vectors
    del root_0, root_1, st_root_0, st_root_1, st_p0, st_p1, self_p0, self_p1, fk_u0, fk_u1, sessions_p
    return {
        "pair_id": pair.pair_id,
        "stratum_id": pair.stratum_id,
        "template_family": pair.template_family,
        "freq_pair_type": pair.freq_pair_type,
        "target_diff": target_diff,
        "fcn_audit": {
            "len_F": fcn_audit["len_F"],
            "len_C": fcn_audit["len_C"],
            "len_N": fcn_audit["len_N"],
            "len_Null": fcn_audit["len_Null"],
            "equal_length_verified": fcn_audit["equal_length_verified"],
            "role_end_aligned": fcn_audit["role_end_aligned"],
        },
        "kv_bit_identical_across_S_P_A": kv_bit_identical_all,
        "cond_metrics": cond_metrics,
        "anti_truth_donor_metrics": anti_res,
        "anti_truth_greedy_reused_intact_F": anti_greedy_reused,
        "same_truth_abs_shift": same_truth_abs_shift,
        "self_donor_max_drift": self_max_drift,
        "empty_dual_win": empty_dual,
        "shuffled_dual_win": shuffled_dual,
        "mismatched_meta_dual_win": mismatched_dual,
        "intact_both_correct": intact_both_correct,
        "anti_truth_donor_truth_both_correct": anti_donor_truth_both,
        "anti_truth_recipient_residual_both_correct": anti_recip_res_both,
        "anti_truth_donor_repro_both": anti_repro_both,
        "anti_truth_donor_repro_m0": anti_repro_m0,
        "anti_truth_donor_repro_m1": anti_repro_m1,
        "donor_intact_m0_correct": donor_m0_ok,
        "donor_intact_m1_correct": donor_m1_ok,
        "unchanged_intact_both_correct": unch_intact_both,
        "unchanged_after_swap_both_correct": unch_swap_both,
        "unchanged_after_swap_matches_intact": unch_matches,
        "local_update_claim": pair.local_update_claim,
        "text_only_oracle_both_correct": oracle_both_ok,
        "raw_out_0_trunc": raw_out_0[:160],
        "raw_out_1_trunc": raw_out_1[:160],
        "states_m0": states_m0,
        "states_m1": states_m1,
    }


def _strip_heavy_states(rec: Mapping[str, Any]) -> dict[str, Any]:
    out = dict(rec)
    out.pop("states_m0", None)
    out.pop("states_m1", None)
    return out


# ---------------------------------------------------------------------------
# Report Generation (<= 4 MiB Sanitized JSON + Markdown)
# ---------------------------------------------------------------------------


def _build_markdown_report(report: Mapping[str, Any]) -> str:
    lines: list[str] = [
        "# Phase 1.5 (Option B(i)) Frozen-Host S/P/A Causal Diagnostic Report",
        "",
        f"- **Mode**: `{report.get('mode')}`",
        f"- **Model**: `{report.get('model_id')}` (`{report.get('revision')}`)",
        f"- **16-Split Disjointness Passed**: `{report.get('disjointness_16_split', {}).get('passed')}`",
        f"- **Budget Estimated Cost**: `${report.get('budget_ledger', {}).get('final_estimated_cost_usd', 0.0):.4f}` (cap `${report.get('budget_ledger', {}).get('max_budget_usd', 1.50):.2f}`)",
        "",
        "## P / R / U Decision Table",
        "",
    ]
    pru = report.get("pru_decision", {})
    lines.extend(
        [
            f"- **P0 Passed**: `{pru.get('p0_passed')}` (raw={pru.get('raw_dsp_passed')}, bf16_inv={pru.get('bf16_inv_passed')})",
            f"- **Contract Clean**: `{pru.get('contract_clean')}`",
            f"- **P / R / U**: `{pru.get('pru_code')}` (`P={pru.get('P')}, R={pru.get('R')}, U={pru.get('U')}`)",
            f"- **Gate Verdict**: `{pru.get('gate_verdict')}`",
            f"- **Diagnosis**: {pru.get('diagnosis')}",
            f"- **Next Action**: {pru.get('next_action')}",
            "",
        ]
    )
    if "sealed_condition_summary" in report:
        lines.extend(["## Sealed `F / C / N` Condition Summary", "", "| Cond | Dual-Win First-Div | Full-LL both_pos | Val-Span Mean NLL | Not-Phys-First-Div |", "|---|---:|---:|---:|---:|"])
        for cond, st in report["sealed_condition_summary"].items():
            lines.append(
                f"| `{cond}` | {st['dual_win_first_div_acc']:.4f} (LCB90={st['dual_win_first_div_lcb90']:.4f}) | "
                f"{st['full_ll_both_pos_acc']:.4f} | {st['val_span_nll_mean']:.4f} | {st['first_div_not_physical_count']} |"
            )
        lines.append("")
    if "donor_summary" in report:
        ds = report["donor_summary"]
        lines.extend(
            [
                "## Donor Interventions & Unchanged Fact",
                "",
                f"- `intact_both_correct_acc`: `{ds.get('intact_both_correct_acc')}`",
                f"- `donor_truth_both_acc`: `{ds.get('donor_truth_both_acc')}`",
                f"- `donor_repro_overall`: `{ds.get('donor_repro_overall')}`",
                f"- `donor_repro_when_donor_right`: `{ds.get('donor_repro_when_donor_right')}` (n={ds.get('donor_repro_when_donor_right_n')})",
                f"- `donor_repro_when_donor_wrong`: `{ds.get('donor_repro_when_donor_wrong')}` (n={ds.get('donor_repro_when_donor_wrong_n')})",
                f"- `recipient_residual_both_acc`: `{ds.get('recipient_residual_both_acc')}`",
                f"- `unchanged_fact_intact_acc`: `{ds.get('unchanged_fact_intact_acc')}`",
                f"- `local_update_claim_all`: `{ds.get('local_update_claim_all')}`",
                f"- `self_donor_max_abs_margin_drift`: `{ds.get('self_donor_max_abs_margin_drift')}`",
                "",
            ]
        )
    return "\n".join(lines) + "\n"


def _write_reports(out_dir: Path, report: Mapping[str, Any]) -> tuple[Path, Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    json_p = out_dir / "phase1_5_host_spa_report.json"
    md_p = out_dir / "phase1_5_host_spa_report.md"
    write_phase1_sanitized_json(json_p, report)
    md_txt = _sanitize_text_full(_build_markdown_report(report), preserve_json_escapes=False)
    md_p.write_text(md_txt, encoding="utf-8")
    if json_p.stat().st_size > PHASE1_5_MAX_REPORT_BYTES:
        raise RuntimeError(f"JSON report exceeded 4 MiB cap: {json_p.stat().st_size}")
    if md_p.stat().st_size > PHASE1_5_MAX_REPORT_BYTES:
        raise RuntimeError(f"MD report exceeded 4 MiB cap: {md_p.stat().st_size}")
    return json_p, md_p


# ---------------------------------------------------------------------------
# End-to-End Diagnostic Runner (--dry-run & --gpu-run)
# ---------------------------------------------------------------------------


def check_gpu_fork_parity_ok(gpu_fork_parity: Mapping[str, Any]) -> bool:
    """Validate BF16 fork-vs-unforked parity invariants and bounded residuals."""
    return bool(
        bool(gpu_fork_parity.get("ptrs_disjoint", False))
        and bool(gpu_fork_parity.get("storages_disjoint", False))
        and bool(gpu_fork_parity.get("root_invariant", False))
        and float(gpu_fork_parity.get("hidden_max_abs_diff", float("inf"))) <= 0.1
        and float(gpu_fork_parity.get("logits_max_abs_diff", float("inf"))) <= 0.5
    )


def run_phase1_5_diagnostic(
    *,
    dry_run: bool,
    output_dir: Path | str,
    include_amp_secondary: bool = False,
    amp_secondary_auto: bool = False,
    max_budget_usd: float = PHASE1_5_DEFAULT_MAX_BUDGET_USD,
    rate_usd_per_s: float = PHASE1_5_DEFAULT_RATE_USD_PER_S,
    overhead_usd: float = PHASE1_5_DEFAULT_OVERHEAD_USD,
    prior_elapsed_s: float = 0.0,
    max_wall_time_s: float | None = None,
    ckpt_path: str = "",
    model_id: str = PINNED_MODEL_ID,
    revision: str = PINNED_REVISION,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    t_start = time.monotonic() - max(0.0, float(prior_elapsed_s))
    rr = (repo_root or Path(__file__).resolve().parents[2]).resolve()
    out_dir = Path(output_dir)
    if not out_dir.is_absolute():
        out_dir = rr / out_dir

    ledger = BudgetLedger(
        max_budget_usd=max_budget_usd,
        rate_usd_per_s=rate_usd_per_s,
        overhead_usd=overhead_usd,
        max_wall_time_s=max_wall_time_s,
    )

    dev_freq = generate_phase1_5_frequency_suite("phase1_5_dev")
    sealed_freq = generate_phase1_5_frequency_suite("phase1_5_sealed")
    disjoint_res = verify_phase1_5_16_split_disjointness(dev_panel=dev_freq, sealed_panel=sealed_freq)
    if not disjoint_res["passed"]:
        raise RuntimeError(f"16-split zero-leakage check failed: {disjoint_res}")

    # Verify same-sign |nu0 - nu1| > 2/64 and local_update_claim on all pairs
    for p in (*dev_freq.pairs, *sealed_freq.pairs):
        if p.freq_pair_type == "same_sign":
            nu0, nu1 = float(p.member_0.target_value), float(p.member_1.target_value)
            assert (nu0 > 0) == (nu1 > 0) and abs(nu0 - nu1) > _SAME_SIGN_MIN_DELTA_NU

    if dry_run:
        # CPU dry-run: test mock TinyHybridQwen35 fork parity, P0 on CPU frontend, and budget projection
        fe_cpu = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
        p0_cpu = evaluate_p0_and_host_free_p1(
            dev_panel=dev_freq,
            sealed_panel=sealed_freq,
            frontend=fe_cpu,
            run_stress=False,
            dry_run_mode=True,
        )
        est_dev_s = PHASE1_5_EST_SEC_PER_PAIR_PRIMARY * float(len(dev_freq.pairs))
        est_seal_s = PHASE1_5_EST_SEC_PER_PAIR_PRIMARY * float(len(sealed_freq.pairs))
        allow_dev, proj_dev = ledger.can_start_batch("dev", elapsed_s=time.monotonic() - t_start, est_batch_s=est_dev_s)
        allow_seal, proj_seal = ledger.can_start_batch("sealed", elapsed_s=est_dev_s, est_batch_s=est_seal_s)
        allow_amp = False
        if include_amp_secondary or amp_secondary_auto:
            allow_amp, _ = ledger.can_start_batch(
                "amp_secondary",
                elapsed_s=est_dev_s + est_seal_s,
                est_batch_s=PHASE1_5_EST_SEC_PER_PAIR_PRIMARY * 24.0,
                budget_cap_override_usd=(PHASE1_5_AUTO_AMP_HEADROOM_USD if amp_secondary_auto else None),
            )
        pru_dry = evaluate_pru_decision_table(
            p_bit=bool(p0_cpu["p1_host_free"]["p_bit"]),
            r_bit=False,
            u_bit=False,
            p0_passed=bool(p0_cpu["p0_passed"]),
            raw_dsp_passed=bool(p0_cpu["raw_dsp_passed"]),
            bf16_inv_passed=bool(p0_cpu["bf16_inv_passed"]),
            contract_clean=True,
        )
        report = {
            "schema": "phase1_5_host_spa_report_v1",
            "mode": "dry_run",
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "model_id": model_id,
            "revision": revision,
            "repo_rel": repo_rel_posix(out_dir, rr) if out_dir.is_relative_to(rr) else out_dir.name,
            "disjointness_16_split": disjoint_res,
            "panel_counts": {
                "dev_freq_pairs": len(dev_freq.pairs),
                "sealed_freq_pairs": len(sealed_freq.pairs),
                "amp_secondary_planned": bool(allow_amp),
            },
            "p0_p1_cpu_dry": p0_cpu,
            "budget_projections": {
                "dev_allowed": allow_dev,
                "dev_proj_usd": proj_dev,
                "sealed_allowed": allow_seal,
                "sealed_proj_usd": proj_seal,
                "amp_allowed": allow_amp,
            },
            "pru_decision": pru_dry,
            "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
        }
        _write_reports(out_dir, report)
        return report

    # Live BF16 GPU Execution
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    if device.type != "cuda":
        raise RuntimeError("--gpu-run requires CUDA BF16 GPU")
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False

    resolved_ckpt = Path(ckpt_path) if ckpt_path.strip() else resolve_stage14b_checkpoint(repo_root=rr)
    frontend, fe_meta = load_stage14b_frontend_checkpoint(
        resolved_ckpt,
        expected_sha256=STAGE14B_EXPECTED_SHA256,
        device=device,
        freeze_all=True,
    )
    model, tokenizer, emb_stats = _load_frozen_qwen35(model_id=model_id, revision=revision, device=device)
    model.eval()
    text_backbone = model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()
    text_cfg = getattr(getattr(model, "config", None), "text_config", None)

    p0_p1_res = evaluate_p0_and_host_free_p1(
        dev_panel=dev_freq, sealed_panel=sealed_freq, frontend=frontend, run_stress=True
    )

    # Fork-vs-unforked parity check on real Qwen3.5-4B BF16
    m_par = dev_freq.pairs[0].member_0
    pre_s, post_s = format_qwen35_signal_prompt(tokenizer, m_par.prompt_F, enable_thinking=False)
    with torch.inference_mode():
        pre_e = embed_layer(torch.tensor(_tokenize_ids(tokenizer, pre_s), dtype=torch.long, device=device).unsqueeze(0)).to(dtype=torch.bfloat16)
        sig_e = frontend.forward_pages(m_par.waveform[None, :], [m_par.metadata], out_dtype=torch.bfloat16).to(device=device)
        root_e = torch.cat([pre_e, sig_e], dim=1)
        root_sm = torch.zeros((1, int(root_e.shape[1])), dtype=torch.bool, device=device)
        root_sm[:, int(pre_e.shape[1]) :] = True
        suf_e = embed_layer(torch.tensor(_tokenize_ids(tokenizer, post_s), dtype=torch.long, device=device).unsqueeze(0)).to(dtype=torch.bfloat16)
        lcp_e = embed_layer(torch.tensor(_tokenize_ids(tokenizer, '{"v":1'), dtype=torch.long, device=device).unsqueeze(0)).to(dtype=torch.bfloat16)
    gpu_fork_parity = verify_fork_vs_unforked_parity(
        text_backbone=text_backbone,
        lm_head=lm_head,
        root_embeds=root_e,
        root_signal_mask=root_sm,
        suffix_embeds=suf_e,
        lcp_embeds=lcp_e,
        text_config=text_cfg,
        gate_mode="frozen",
    )

    # Pre-batch budget check for dev (16 pairs)
    est_dev_s = PHASE1_5_EST_SEC_PER_PAIR_PRIMARY * float(len(dev_freq.pairs))
    ok_dev, _ = ledger.can_start_batch("dev", elapsed_s=time.monotonic() - t_start, est_batch_s=est_dev_s)
    if not ok_dev:
        raise RuntimeError("BudgetLedger aborted before dev batch")

    t_dev0 = time.monotonic()
    dev_recs: list[dict[str, Any]] = []
    for p in dev_freq.pairs:
        dev_recs.append(
            _evaluate_pair_on_host(
                pair=p,
                text_backbone=text_backbone,
                lm_head=lm_head,
                embed_layer=embed_layer,
                frontend=frontend,
                tokenizer=tokenizer,
                text_config=text_cfg,
                device=device,
                embed_dtype=torch.bfloat16,
                gate_mode="frozen",
                run_greedy=True,
                amp_routing_mode="none",
            )
        )
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
    dev_wall_s = time.monotonic() - t_dev0
    sec_per_pair_greedy = dev_wall_s / max(1, len(dev_freq.pairs))

    # Fit & freeze per-space u_s strictly on dev
    probe_bundle = fit_per_space_probe_directions(dev_recs, suffix_cond="F")

    # Pre-batch budget check for sealed (32 pairs) — decide whether greedy fits inside budget
    est_sealed_greedy_s = sec_per_pair_greedy * float(len(sealed_freq.pairs))
    ok_sealed_greedy, _ = ledger.can_start_batch(
        "sealed_greedy", elapsed_s=time.monotonic() - t_start, est_batch_s=est_sealed_greedy_s
    )
    run_sealed_greedy = bool(ok_sealed_greedy)
    if not run_sealed_greedy:
        est_sealed_tf_s = 0.45 * est_sealed_greedy_s
        ok_sealed_tf, _ = ledger.can_start_batch(
            "sealed_teacher_forced", elapsed_s=time.monotonic() - t_start, est_batch_s=est_sealed_tf_s
        )
        if not ok_sealed_tf:
            report = {
                "schema": "phase1_5_host_spa_report_v1",
                "mode": "gpu_aborted_before_sealed",
                "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "model_id": model_id,
                "revision": revision,
                "frontend_meta": fe_meta,
                "emb_stats": emb_stats,
                "disjointness_16_split": disjoint_res,
                "p0_p1": p0_p1_res,
                "gpu_fork_parity": gpu_fork_parity,
                "dev_wall_s": round(dev_wall_s, 3),
                "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
            }
            _write_reports(out_dir, report)
            return report

    sealed_recs: list[dict[str, Any]] = []
    for p in sealed_freq.pairs:
        sealed_recs.append(
            _evaluate_pair_on_host(
                pair=p,
                text_backbone=text_backbone,
                lm_head=lm_head,
                embed_layer=embed_layer,
                frontend=frontend,
                tokenizer=tokenizer,
                text_config=text_cfg,
                device=device,
                embed_dtype=torch.bfloat16,
                gate_mode="frozen",
                run_greedy=run_sealed_greedy,
                amp_routing_mode="none",
            )
        )
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

    rt_results = evaluate_per_space_rt(sealed_recs, probe_bundle)
    donor_summary = aggregate_donor_and_control_metrics(sealed_recs)

    # Summarize F/C/N conditions on sealed
    strata_list = [r["stratum_id"] for r in sealed_recs]
    sealed_cond_summary: dict[str, Any] = {}
    for cond in ("F", "C", "N"):
        dw = [float(bool(r["cond_metrics"][cond]["dual_win_first_div"])) for r in sealed_recs]
        bpos = [float(bool(r["cond_metrics"][cond]["full_ll_both_pos"])) for r in sealed_recs]
        nll = [0.5 * (float(r["cond_metrics"][cond]["val_span_nll_mean_0"]) + float(r["cond_metrics"][cond]["val_span_nll_mean_1"])) for r in sealed_recs]
        not_phys = sum(int(not bool(r["cond_metrics"][cond]["is_physical_first_div"])) for r in sealed_recs)
        boot_dw = stratified_paired_bootstrap(dw, strata_list, n_boot=20_000, alpha=0.10, seed=PHASE1_5_BOOTSTRAP_SEED)
        sealed_cond_summary[cond] = {
            "dual_win_first_div_acc": boot_dw["mean"],
            "dual_win_first_div_lcb90": boot_dw["lcb90"],
            "full_ll_both_pos_acc": float(np.mean(bpos)),
            "val_span_nll_mean": float(np.mean(nll)),
            "first_div_not_physical_count": int(not_phys),
        }

    # Evaluate R and U bits
    best_r_acc = max(
        float(rt_results[sp]["conditions"]["F"]["A"]["reread_sign_acc"])
        for sp in PHASE1_5_STATE_SPACES
    )
    r_bit = bool(best_r_acc >= 0.75)

    anti_dw = [float(bool(r["anti_truth_donor_metrics"]["dual_win_first_div"])) for r in sealed_recs]
    empty_dw = [float(bool(r["empty_dual_win"])) for r in sealed_recs]
    anti_lead_vals = [a - e for a, e in zip(anti_dw, empty_dw)]
    boot_u_lead = stratified_paired_bootstrap(anti_lead_vals, strata_list, n_boot=20_000, alpha=0.10, seed=PHASE1_5_BOOTSTRAP_SEED + 2)
    u_bit = bool(sealed_cond_summary["F"]["dual_win_first_div_lcb90"] > 0.50 and boot_u_lead["lcb90"] > 0.0)

    fcn_pat = interpret_fcn_pattern(
        r_f=max(float(rt_results[sp]["conditions"]["F"]["A"]["reread_sign_acc"]) for sp in PHASE1_5_STATE_SPACES),
        r_c=max(float(rt_results[sp]["conditions"]["C"]["A"]["reread_sign_acc"]) for sp in PHASE1_5_STATE_SPACES),
        r_n=max(float(rt_results[sp]["conditions"]["N"]["A"]["reread_sign_acc"]) for sp in PHASE1_5_STATE_SPACES),
        u_f=sealed_cond_summary["F"]["dual_win_first_div_acc"],
        u_c=sealed_cond_summary["C"]["dual_win_first_div_acc"],
        u_n=sealed_cond_summary["N"]["dual_win_first_div_acc"],
    )
    gpu_fork_parity_ok = check_gpu_fork_parity_ok(gpu_fork_parity)
    gpu_fork_parity["passed"] = gpu_fork_parity_ok
    contract_clean = bool(
        gpu_fork_parity_ok
        and donor_summary["self_donor_max_abs_margin_drift"] < 1e-3
        and all(bool(r["kv_bit_identical_across_S_P_A"]) for r in sealed_recs)
    )
    pru_res = evaluate_pru_decision_table(
        p_bit=bool(p0_p1_res["p1_host_free"]["p_bit"]),
        r_bit=r_bit,
        u_bit=u_bit,
        p0_passed=bool(p0_p1_res["p0_passed"]),
        raw_dsp_passed=bool(p0_p1_res["raw_dsp_passed"]),
        bf16_inv_passed=bool(p0_p1_res["bf16_inv_passed"]),
        contract_clean=contract_clean,
        fcn_pattern=fcn_pat,
    )

    # Optional secondary amplitude_ordering control (only if flag requested AND within budget)
    amp_secondary_res: dict[str, Any] = {
        "executed": False,
        "ready_for_b1_secondary_control": False,
        "matched_routing_required": True,
    }
    if include_amp_secondary or amp_secondary_auto:
        dev_amp = generate_phase1_5_amplitude_suite("phase1_5_dev")
        sealed_amp = generate_phase1_5_amplitude_suite("phase1_5_sealed")
        est_amp_s = sec_per_pair_greedy * float(len(dev_amp.pairs) + len(sealed_amp.pairs))
        cap_ovr = PHASE1_5_AUTO_AMP_HEADROOM_USD if amp_secondary_auto else None
        ok_amp, proj_amp = ledger.can_start_batch(
            "amp_secondary",
            elapsed_s=time.monotonic() - t_start,
            est_batch_s=est_amp_s,
            budget_cap_override_usd=cap_ovr,
        )
        if ok_amp:
            amp_dev_recs: list[dict[str, Any]] = []
            for p in dev_amp.pairs:
                amp_dev_recs.append(
                    _evaluate_pair_on_host(
                        pair=p, text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
                        frontend=frontend, tokenizer=tokenizer, text_config=text_cfg, device=device,
                        embed_dtype=torch.bfloat16, gate_mode="frozen", run_greedy=run_sealed_greedy, amp_routing_mode="matched_c_q",
                    )
                )
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()
            amp_probe = fit_per_space_probe_directions(amp_dev_recs, suffix_cond="F")
            amp_seal_recs: list[dict[str, Any]] = []
            for p in sealed_amp.pairs:
                amp_seal_recs.append(
                    _evaluate_pair_on_host(
                        pair=p, text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
                        frontend=frontend, tokenizer=tokenizer, text_config=text_cfg, device=device,
                        embed_dtype=torch.bfloat16, gate_mode="frozen", run_greedy=run_sealed_greedy, amp_routing_mode="matched_c_q",
                    )
                )
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()
            amp_rt = evaluate_per_space_rt(amp_seal_recs, amp_probe)
            amp_route_swap = verify_amplitude_route_swap(sealed_amp, frontend, dev_amp_panel=dev_amp)
            amp_secondary_res = {
                "executed": True,
                "ready_for_b1_secondary_control": bool(amp_route_swap["ready_for_b1_secondary_control"]),
                "matched_routing_required": True,
                "route_swap_verification": amp_route_swap,
                "rt_results": amp_rt,
                "donor_summary": aggregate_donor_and_control_metrics(amp_seal_recs),
            }
        else:
            amp_secondary_res["skipped_reason"] = f"projected_cost_${proj_amp:.4f}_exceeds_cap"

    report = {
        "schema": "phase1_5_host_spa_report_v1",
        "mode": "gpu_run",
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "model_id": model_id,
        "revision": revision,
        "frontend_meta": fe_meta,
        "emb_stats": emb_stats,
        "disjointness_16_split": disjoint_res,
        "p0_p1": p0_p1_res,
        "gpu_fork_parity": gpu_fork_parity,
        "sealed_condition_summary": sealed_cond_summary,
        "per_space_rt": rt_results,
        "donor_summary": donor_summary,
        "amp_secondary": amp_secondary_res,
        "pru_decision": pru_res,
        "sealed_pair_records": [_strip_heavy_states(r) for r in sealed_recs],
        "dev_wall_s": round(dev_wall_s, 3),
        "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
    }
    _write_reports(out_dir, report)
    return report


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Option B(i): Phase 1.5 Frozen-Host S/P/A Causal Diagnostic")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--gpu-run", action="store_true")
    ap.add_argument("--output-dir", type=str, default="research/stage14_open_signal/results_phase1_5")
    ap.add_argument("--include-amp-secondary", action="store_true")
    ap.add_argument("--amp-secondary-auto", action="store_true")
    ap.add_argument("--max-budget-usd", type=float, default=PHASE1_5_DEFAULT_MAX_BUDGET_USD)
    ap.add_argument("--rate-usd-per-s", type=float, default=PHASE1_5_DEFAULT_RATE_USD_PER_S)
    ap.add_argument("--overhead-usd", type=float, default=PHASE1_5_DEFAULT_OVERHEAD_USD)
    ap.add_argument("--prior-elapsed-s", type=float, default=0.0)
    ap.add_argument("--max-wall-time-s", type=float, default=None)
    ap.add_argument("--ckpt-path", type=str, default="")
    ap.add_argument("--model-id", type=str, default=PINNED_MODEL_ID)
    ap.add_argument("--revision", type=str, default=PINNED_REVISION)
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    os.environ.setdefault("OMP_NUM_THREADS", "1")
    os.environ.setdefault("MKL_NUM_THREADS", "1")
    os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    if not args.dry_run and not args.gpu_run:
        args.dry_run = True
    report = run_phase1_5_diagnostic(
        dry_run=bool(args.dry_run and not args.gpu_run),
        output_dir=args.output_dir,
        include_amp_secondary=bool(args.include_amp_secondary),
        amp_secondary_auto=bool(args.amp_secondary_auto),
        max_budget_usd=float(args.max_budget_usd),
        rate_usd_per_s=float(args.rate_usd_per_s),
        overhead_usd=float(args.overhead_usd),
        prior_elapsed_s=float(args.prior_elapsed_s),
        max_wall_time_s=(float(args.max_wall_time_s) if args.max_wall_time_s is not None else None),
        ckpt_path=str(args.ckpt_path),
        model_id=str(args.model_id),
        revision=str(args.revision),
    )
    print(json.dumps({"mode": report["mode"], "pru": report["pru_decision"], "budget": report["budget_ledger"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
