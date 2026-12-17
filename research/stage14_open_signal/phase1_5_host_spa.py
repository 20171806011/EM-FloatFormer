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
import re
import subprocess
import sys
import time
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Mapping, Sequence

if __package__ in (None, ""):
    _repo_root_boot = str(Path(__file__).resolve().parents[2])
    if _repo_root_boot not in sys.path:
        sys.path.insert(0, _repo_root_boot)
    __package__ = "research.stage14_open_signal"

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
    FREQ_UNIT_SCALES_HZ,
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

PHASE1_5_V2_PROBE_TRAIN_SEED_BASE: int = 2_041_000
PHASE1_5_V2_DEV_SEED_BASE: int = 2_141_000
PHASE1_5_V2_DEV_MICRO_SEED_BASE: int = 2_241_000
PHASE1_5_V2_SEALED_SEED_BASE: int = 2_341_000
PHASE1_5_V2_FILLER_SEED: int = 2_141_800
PHASE1_5_V2_PROBE_FIT_SEED: int = 2_041_900
PHASE1_5_V2_DONOR_SEED: int = 2_341_999
PHASE1_5_V2_BOOTSTRAP_SEED: int = 2_342_000
PHASE1_5_V2_SHUFFLE_SEED: int = 2_343_000

PHASE1_5_MODES: tuple[str, ...] = ("legacy", "dev-micro", "clean-rerun")
PHASE1_5_DEV_MICRO_MAX_BUDGET_USD: float = 0.40
PHASE1_5_DEV_MICRO_MAX_WALL_S: float = 600.0
PHASE1_5_DEV_MICRO_PAIRS: int = 4

PHASE1_5_DEFAULT_MAX_BUDGET_USD: float = 1.50
PHASE1_5_AUTO_AMP_HEADROOM_USD: float = 1.25
PHASE1_5_DEFAULT_RATE_USD_PER_S: float = 0.00030324
PHASE1_5_DEFAULT_OVERHEAD_USD: float = 0.15
PHASE1_5_MAX_REPORT_BYTES: int = 4 * 1024 * 1024
PHASE1_5_MAX_GREEDY_TOKENS: int = 64
PHASE1_5_EST_SEC_PER_PAIR_PRIMARY: float = 45.0
PHASE1_5_EST_SEC_PER_PAIR_CAL: float = 12.0
PHASE1_5_CLEAN_RERUN_WALL_CAP_S: float = 4080.0
PHASE1_5_DEFAULT_RECEIPT_FILENAME: str = "dev_micro_ready_receipt.json"
PHASE1_5_PROVENANCE_FILES: tuple[str, ...] = (
    "phase1_5_host_spa.py",
    "launch_modal_phase1_5.py",
    "gated_lora.py",
    "atomic_suite.py",
    "structured_eval.py",
    "stage14b_align.py",
)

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

PHASE1_5_CLEAN_V2_NAMESPACES: dict[str, dict[str, Any]] = {
    "phase1_5_v2_probe_train": {
        "seed_base": PHASE1_5_V2_PROBE_TRAIN_SEED_BASE,
        "pg_prefix": "syn_p15v2_ptrain",
        "pid_prefix": "p15v2_ptrain_pair",
        "fs_pool": (84_000.0, 310_000.0, 1_150_000.0, 3_900_000.0),
        "fc_pool": (143_900_000.0, 412_300_000.0, 878_100_000.0, 2_409_500_000.0),
        "n_valid_choices": (2176, 3712, 5248, 6784),
        "default_freq_pairs": 2048,
        "default_amp_pairs": 512,
    },
    "phase1_5_v2_dev": {
        "seed_base": PHASE1_5_V2_DEV_SEED_BASE,
        "pg_prefix": "syn_p15v2_dev",
        "pid_prefix": "p15v2_dev_pair",
        "fs_pool": (112_000.0, 430_000.0, 1_720_000.0, 5_300_000.0),
        "fc_pool": (179_400_000.0, 461_800_000.0, 949_200_000.0, 2_503_000_000.0),
        "n_valid_choices": (2432, 3968, 5504, 7040),
        "default_freq_pairs": 16,
        "default_amp_pairs": 8,
    },
    "phase1_5_v2_dev_micro": {
        "seed_base": PHASE1_5_V2_DEV_MICRO_SEED_BASE,
        "pg_prefix": "syn_p15v2_devmicro",
        "pid_prefix": "p15v2_devmicro_pair",
        "fs_pool": (128_000.0, 495_000.0, 1_950_000.0, 5_900_000.0),
        "fc_pool": (188_200_000.0, 471_600_000.0, 961_400_000.0, 2_521_000_000.0),
        "n_valid_choices": (3200, 4736, 6272, 7808),
        "default_freq_pairs": 8,
        "default_amp_pairs": 4,
    },
    "phase1_5_v2_sealed": {
        "seed_base": PHASE1_5_V2_SEALED_SEED_BASE,
        "pg_prefix": "syn_p15v2_sealed",
        "pid_prefix": "p15v2_sealed_pair",
        "fs_pool": (148_000.0, 575_000.0, 2_250_000.0, 6_600_000.0),
        "fc_pool": (218_500_000.0, 504_200_000.0, 1_012_600_000.0, 2_597_000_000.0),
        "n_valid_choices": (3456, 4992, 6528, 8064),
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
_AMP_PRIMARY_TEMPLATES_V2_DEV: tuple[tuple[int, int, int, int], ...] = (
    (192, 192 + 704, 4032, 4032 + 704),
    (352, 352 + 832, 4224, 4224 + 832),
    (544, 544 + 960, 4416, 4416 + 960),
    (800, 800 + 1088, 4608, 4608 + 1088),
)
_AMP_FRESH_TEMPLATES_V2_DEV: tuple[tuple[int, int, int, int], ...] = (
    (4288, 4288 + 608, 224, 224 + 608),
    (4544, 4544 + 896, 416, 416 + 896),
    (4800, 4800 + 1088, 672, 672 + 1088),
    (5056, 5056 + 1280, 928, 928 + 1280),
)
_AMP_PRIMARY_TEMPLATES_V2_SEALED: tuple[tuple[int, int, int, int], ...] = (
    (288, 288 + 1216, 4896, 4896 + 1216),
    (480, 480 + 1344, 5088, 5088 + 1344),
    (672, 672 + 1472, 5280, 5280 + 1472),
    (928, 928 + 1600, 5472, 5472 + 1600),
)
_AMP_FRESH_TEMPLATES_V2_SEALED: tuple[tuple[int, int, int, int], ...] = (
    (4448, 4448 + 704, 352, 352 + 704),
    (4704, 4704 + 960, 544, 544 + 960),
    (4960, 4960 + 1216, 800, 800 + 1216),
    (5280, 5280 + 1472, 1056, 1056 + 1472),
)


# ---------------------------------------------------------------------------
# Budget Ledger
# ---------------------------------------------------------------------------


def _require_finite_nonneg(val: float, name: str) -> float:
    try:
        v = float(val)
    except Exception as exc:
        raise ValueError(f"{name} must be a finite non-negative float, got {val!r}") from exc
    if (not math.isfinite(v)) or v < 0.0:
        raise ValueError(f"{name} must be finite and >= 0, got {val!r}")
    return v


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
        e = _require_finite_nonneg(elapsed_s, "elapsed_s")
        cost = self.rate_usd_per_s * e + self.overhead_usd
        if not math.isfinite(cost):
            raise ValueError(f"Computed non-finite cost {cost!r} for elapsed_s={elapsed_s!r}")
        return cost

    def can_start_batch(
        self,
        batch_name: str,
        *,
        elapsed_s: float,
        est_batch_s: float,
        budget_cap_override_usd: float | None = None,
    ) -> tuple[bool, float]:
        e = _require_finite_nonneg(elapsed_s, "elapsed_s")
        b = _require_finite_nonneg(est_batch_s, "est_batch_s")
        cap = float(self.max_budget_usd if budget_cap_override_usd is None else budget_cap_override_usd)
        if (not math.isfinite(cap)) or cap <= 0.0:
            raise ValueError(f"budget cap must be finite and > 0, got {cap!r}")
        proj_elapsed_s = e + b
        if not math.isfinite(proj_elapsed_s):
            raise ValueError(f"Projected elapsed time is non-finite: {proj_elapsed_s!r}")
        proj_total = self.current_cost(proj_elapsed_s)
        within_cost = bool(proj_total <= cap + 1e-12)
        within_wall = bool(self.max_wall_time_s is None or proj_elapsed_s <= self.max_wall_time_s + 1e-9)
        allowed = bool(within_cost and within_wall)
        self.events.append(
            {
                "batch": str(batch_name),
                "elapsed_s": round(e, 3),
                "est_batch_s": round(b, 3),
                "projected_elapsed_s": round(proj_elapsed_s, 3),
                "projected_total_usd": round(proj_total, 6),
                "cap_usd": round(cap, 6),
                "max_wall_time_s": self.max_wall_time_s,
                "allowed": allowed,
            }
        )
        return allowed, proj_total

    def to_dict(self, *, final_elapsed_s: float) -> dict[str, Any]:
        final_e = _require_finite_nonneg(final_elapsed_s, "final_elapsed_s")
        return {
            "max_budget_usd": self.max_budget_usd,
            "rate_usd_per_s": self.rate_usd_per_s,
            "overhead_usd": self.overhead_usd,
            "max_wall_time_s": self.max_wall_time_s,
            "final_elapsed_s": round(final_e, 3),
            "final_estimated_cost_usd": round(self.current_cost(final_e), 6),
            "events": list(self.events),
        }


# ---------------------------------------------------------------------------
# Provenance Freezing & Clean-Rerun Receipt Verification (§3.1.1 & §3.1.5)
# ---------------------------------------------------------------------------


def _sha256_file_bytes(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as rf:
        while True:
            chunk = rf.read(4 * 1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _safe_git_metadata(repo_root: Path) -> dict[str, Any]:
    head: str | None = None
    dirty: bool | None = None
    try:
        cp_head = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        if cp_head.returncode == 0 and (cp_head.stdout or "").strip():
            head = cp_head.stdout.strip()
        cp_st = subprocess.run(
            ["git", "status", "--porcelain", "--", "research/stage14_open_signal"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        if cp_st.returncode == 0:
            dirty = bool((cp_st.stdout or "").strip())
    except Exception:
        pass
    return {"git_head": head, "git_dirty": dirty}


def _collect_tokenizer_provenance(tokenizer: Any | None) -> dict[str, Any]:
    if tokenizer is None:
        return {
            "available": False,
            "vocab_size": None,
            "eos_token_id": None,
            "pad_token_id": None,
            "chat_template_sha256": None,
            "tokenizer_config_sha256": None,
        }
    vocab_size = getattr(tokenizer, "vocab_size", None)
    if vocab_size is None:
        try:
            vocab_size = len(tokenizer)
        except Exception:
            vocab_size = None
    eos_id = getattr(tokenizer, "eos_token_id", None)
    pad_id = getattr(tokenizer, "pad_token_id", None)

    chat_tpl = getattr(tokenizer, "chat_template", None)
    if chat_tpl is None and hasattr(tokenizer, "apply_chat_template"):
        try:
            chat_tpl = str(
                tokenizer.apply_chat_template(
                    [{"role": "user", "content": "__PROVENANCE_PROBE__"}],
                    tokenize=False,
                    add_generation_prompt=True,
                    enable_thinking=False,
                )
            )
        except Exception:
            chat_tpl = None
    chat_tpl_sha = (
        hashlib.sha256(str(chat_tpl).encode("utf-8")).hexdigest() if chat_tpl is not None else None
    )

    init_kwargs = getattr(tokenizer, "init_kwargs", None)
    special_map = getattr(tokenizer, "special_tokens_map", None)
    disk_hashes: dict[str, str] = {}
    name_or_path = getattr(tokenizer, "name_or_path", None)
    if isinstance(name_or_path, (str, Path)) and str(name_or_path).strip():
        tok_dir = Path(str(name_or_path))
        if tok_dir.is_dir():
            for fn in ("tokenizer_config.json", "tokenizer.json", "special_tokens_map.json"):
                fp = tok_dir / fn
                if fp.is_file():
                    disk_hashes[fn] = _sha256_file_bytes(fp)

    cfg_canonical = json.dumps(
        {
            "class": type(tokenizer).__name__,
            "vocab_size": int(vocab_size) if vocab_size is not None else None,
            "eos_token_id": int(eos_id) if eos_id is not None else None,
            "pad_token_id": int(pad_id) if pad_id is not None else None,
            "chat_template_sha256": chat_tpl_sha,
            "init_kwargs": init_kwargs if isinstance(init_kwargs, Mapping) else None,
            "special_tokens_map": special_map if isinstance(special_map, Mapping) else None,
            "disk_hashes": disk_hashes,
        },
        sort_keys=True,
        default=str,
    )
    return {
        "available": True,
        "vocab_size": int(vocab_size) if vocab_size is not None else None,
        "eos_token_id": int(eos_id) if eos_id is not None else None,
        "pad_token_id": int(pad_id) if pad_id is not None else None,
        "chat_template_sha256": chat_tpl_sha,
        "tokenizer_config_sha256": hashlib.sha256(cfg_canonical.encode("utf-8")).hexdigest(),
        "disk_hashes": disk_hashes,
    }


def _compute_panel_manifest_sha256(panels: Sequence[Phase1_5Panel | None]) -> str:
    entries: list[list[Any]] = []
    for pan in panels:
        if pan is None:
            continue
        for p in pan.pairs:
            entries.append(
                [
                    str(p.split),
                    str(p.pair_id),
                    str(p.stratum_id),
                    str(p.member_0.example_id),
                    str(p.member_1.example_id),
                    str(p.member_0.gold_json),
                    str(p.member_1.gold_json),
                ]
            )
    entries.sort()
    raw = json.dumps(entries, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def collect_phase1_5_provenance(
    *,
    repo_root: Path | None = None,
    model_id: str = PINNED_MODEL_ID,
    revision: str = PINNED_REVISION,
    frontend_meta: Mapping[str, Any] | None = None,
    emb_stats: Mapping[str, Any] | None = None,
    tokenizer: Any | None = None,
    model: nn.Module | None = None,
    split_namespace: str = "",
    dev_split: str | None = None,
    sealed_split: str | None = None,
    probe_train_split: str | None = None,
    shuffle_seed: int = PHASE1_5_V2_SHUFFLE_SEED,
    bootstrap_seed: int = PHASE1_5_V2_BOOTSTRAP_SEED,
    filler_seed: int = PHASE1_5_V2_FILLER_SEED,
    probe_fit_seed: int = PHASE1_5_V2_PROBE_FIT_SEED,
    donor_seed: int = PHASE1_5_V2_DONOR_SEED,
    panels: Sequence[Phase1_5Panel | None] = (),
    dispatch_summary: Mapping[str, Any] | None = None,
    dispatch_assertion_path: Path | str | None = None,
    declared_backend_pin: str = "partial_fla_only",
    dtype_name: str = "bfloat16",
    enforce_runtime_pins: bool = False,
    require_dispatch_observation: bool = False,
) -> dict[str, Any]:
    """Collect and optionally assert full Phase 1.5 provenance (code, ckpt, tokenizer, splits, kernels)."""
    rr = (repo_root or Path(__file__).resolve().parents[2]).resolve()
    s14_dir = Path(__file__).resolve().parent
    code_hashes: dict[str, str] = {}
    for fname in PHASE1_5_PROVENANCE_FILES:
        fp = s14_dir / fname
        if not fp.is_file():
            fp = rr / "research" / "stage14_open_signal" / fname
        if not fp.is_file():
            raise FileNotFoundError(f"Required Phase 1.5 provenance source file missing: {fname}")
        code_hashes[fname] = _sha256_file_bytes(fp)

    git_meta = _safe_git_metadata(rr)

    fe_meta_dict = dict(frontend_meta) if frontend_meta is not None else {}
    fe_sha = str(fe_meta_dict.get("sha256") or STAGE14B_EXPECTED_SHA256)

    tok_prov = _collect_tokenizer_provenance(tokenizer)
    pair_manifest_sha = _compute_panel_manifest_sha256(panels)

    disp_payload: Mapping[str, Any] | None = dispatch_summary
    if disp_payload is None and dispatch_assertion_path is not None and str(dispatch_assertion_path).strip():
        dp = Path(dispatch_assertion_path)
        if not dp.is_file():
            raise FileNotFoundError(f"Declared dispatch_assertion_path missing: {dp}")
        disp_payload = json.loads(dp.read_text(encoding="utf-8"))

    disp_eval: Mapping[str, Any] = {}
    trace_sum: Mapping[str, Any] = {}
    if isinstance(disp_payload, Mapping):
        disp_eval = disp_payload.get("dispatch_eval", disp_payload) if isinstance(disp_payload.get("dispatch_eval", disp_payload), Mapping) else {}
        trace_sum = disp_payload.get("trace_summary", {}) if isinstance(disp_payload.get("trace_summary", {}), Mapping) else {}

    active_kernels = dict(disp_eval.get("active_fast_kernels") or trace_sum.get("active_fast_kernels") or {})
    fast_stack_status = disp_eval.get("fast_stack_status") or trace_sum.get("fast_stack_status")
    has_dispatch = bool(disp_payload is not None and (active_kernels or fast_stack_status is not None))

    if has_dispatch:
        cc_fn_fast = bool(active_kernels.get("causal_conv1d_fn", False))
        cc_up_fast = bool(active_kernels.get("causal_conv1d_update", False))
        fla_chunk_fast = bool(active_kernels.get("torch_chunk_gated_delta_rule", False))
        fla_rec_fast = bool(active_kernels.get("torch_recurrent_gated_delta_rule", False))
        causal_conv1d_fallback_active: bool | None = bool((not cc_fn_fast) or (not cc_up_fast))
    else:
        fla_chunk_fast = None  # type: ignore[assignment]
        fla_rec_fast = None  # type: ignore[assignment]
        causal_conv1d_fallback_active = None

    try:
        import transformers as _tf_mod

        tf_ver = str(getattr(_tf_mod, "__version__", "unknown"))
    except Exception:
        tf_ver = "unavailable"

    cuda_tf32 = bool(torch.backends.cuda.matmul.allow_tf32)
    cudnn_tf32 = bool(torch.backends.cudnn.allow_tf32)
    model_cfg = getattr(model, "config", None) if model is not None else None
    attn_impl = (
        getattr(model_cfg, "_attn_implementation", None)
        or getattr(getattr(model_cfg, "text_config", None), "_attn_implementation", None)
        or "unknown"
    )

    kernel_cfg = {
        "torch_version": str(torch.__version__),
        "transformers_version": tf_ver,
        "dtype": str(dtype_name),
        "cuda_allow_tf32": cuda_tf32,
        "cudnn_allow_tf32": cudnn_tf32,
        "attn_implementation": str(attn_impl),
        "declared_backend_pin": str(declared_backend_pin),
        "dispatch_observed": has_dispatch,
        "fast_stack_status": fast_stack_status,
        "active_fast_kernels": active_kernels,
        "causal_conv1d_fallback_active": causal_conv1d_fallback_active,
        "fla_chunk_fast": fla_chunk_fast,
        "fla_recurrent_fast": fla_rec_fast,
        "model_use_kernels": trace_sum.get("model_use_kernels"),
    }

    if enforce_runtime_pins:
        if cuda_tf32 or cudnn_tf32:
            raise RuntimeError(
                f"TF32 must be disabled on live BF16 run (cuda_allow_tf32={cuda_tf32}, cudnn_allow_tf32={cudnn_tf32})"
            )
        if require_dispatch_observation and declared_backend_pin and not has_dispatch:
            raise RuntimeError(
                f"enforce_runtime_pins=True with declared_backend_pin={declared_backend_pin!r} "
                "requires dispatch_summary or dispatch_assertion_path (dispatch_observed=False)"
            )
        if has_dispatch:
            if declared_backend_pin and str(fast_stack_status) != str(declared_backend_pin):
                raise RuntimeError(
                    f"Kernel backend pin mismatch: declared {declared_backend_pin!r}, observed {fast_stack_status!r}"
                )
            if declared_backend_pin == "partial_fla_only":
                if not (fla_chunk_fast and fla_rec_fast):
                    raise RuntimeError(
                        f"Expected FLA chunk/recurrent fast kernels active under partial_fla_only, got {active_kernels}"
                    )
                if cc_fn_fast or cc_up_fast or causal_conv1d_fallback_active is not True:
                    raise RuntimeError(
                        f"Declared partial_fla_only pin forbids active causal_conv1d fast kernels, got {active_kernels}"
                    )
            elif declared_backend_pin == "full_fast_stack":
                if causal_conv1d_fallback_active or not (fla_chunk_fast and fla_rec_fast):
                    raise RuntimeError(
                        f"Declared full_fast_stack pin forbids fallback, got {active_kernels}"
                    )

    return {
        "schema": "phase1_5_provenance_v1",
        "provenance_ok": True,
        "code_sha256": code_hashes,
        "git_metadata": git_meta,
        "checkpoint_and_model": {
            "model_id": str(model_id),
            "revision": str(revision),
            "frontend_sha256": fe_sha,
            "frontend_meta": fe_meta_dict,
            "emb_stats": dict(emb_stats) if emb_stats is not None else None,
        },
        "tokenizer_provenance": tok_prov,
        "split_and_seed_manifest": {
            "split_namespace": str(split_namespace),
            "dev_split": dev_split,
            "sealed_split": sealed_split,
            "probe_train_split": probe_train_split,
            "shuffle_seed": int(shuffle_seed),
            "bootstrap_seed": int(bootstrap_seed),
            "filler_seed": int(filler_seed),
            "probe_fit_seed": int(probe_fit_seed),
            "donor_seed": int(donor_seed),
            "pair_manifest_sha256": pair_manifest_sha,
        },
        "kernel_backend_config": kernel_cfg,
    }


def verify_clean_rerun_receipt(
    receipt_path: Path | str,
    *,
    current_provenance: Mapping[str, Any] | None = None,
    require_kernel_dispatch_match: bool = False,
    check_current_tf32: bool = False,
    expected_receipt_split_namespace: str | None = None,
) -> dict[str, Any]:
    """Verify dev_micro_ready_receipt.json exists, passed, and matches current provenance hashes."""
    rp = Path(receipt_path)
    if not rp.is_file():
        return {
            "passed": False,
            "receipt_path": str(rp),
            "reason": f"receipt_missing: {rp}",
            "mismatches": ["receipt_missing"],
        }
    try:
        rec = json.loads(rp.read_text(encoding="utf-8"))
    except Exception as exc:
        return {
            "passed": False,
            "receipt_path": str(rp),
            "reason": f"receipt_unreadable_json: {exc}",
            "mismatches": ["receipt_unreadable_json"],
        }
    if not isinstance(rec, Mapping):
        return {
            "passed": False,
            "receipt_path": str(rp),
            "reason": "receipt_not_mapping",
            "mismatches": ["receipt_not_mapping"],
        }

    mismatches: list[str] = []
    if rec.get("schema") != "phase1_5_clean_rerun_receipt_v1":
        mismatches.append(f"schema:{rec.get('schema')!r}")
    if rec.get("mode") != "gpu_run":
        mismatches.append(f"mode:{rec.get('mode')!r}")
    if rec.get("ready_for_clean_rerun") is not True:
        mismatches.append("ready_for_clean_rerun_not_true")

    r_prov = rec.get("provenance")
    if not isinstance(r_prov, Mapping):
        mismatches.append("missing_provenance")
        return {
            "passed": False,
            "receipt_path": str(rp),
            "reason": "missing_provenance",
            "mismatches": mismatches,
        }

    r_ss_raw = r_prov.get("split_and_seed_manifest")
    r_ss = r_ss_raw if isinstance(r_ss_raw, Mapping) else {}
    if current_provenance is None and expected_receipt_split_namespace is not None:
        exp_ns_only = str(expected_receipt_split_namespace)
        if r_ss.get("split_namespace") != exp_ns_only:
            mismatches.append("split_namespace")
        if exp_ns_only == "phase1_5_v2_dev_micro" and r_ss.get("dev_split") != "phase1_5_v2_dev_micro":
            mismatches.append("dev_split")
        if r_ss.get("sealed_split") is not None:
            mismatches.append("sealed_split")

    if current_provenance is not None:
        r_code = r_prov.get("code_sha256") or {}
        c_code = current_provenance.get("code_sha256") or {}
        for fn in PHASE1_5_PROVENANCE_FILES:
            if not r_code.get(fn) or r_code.get(fn) != c_code.get(fn):
                mismatches.append(f"code_sha256:{fn}")

        r_cm = r_prov.get("checkpoint_and_model") or {}
        c_cm = current_provenance.get("checkpoint_and_model") or {}
        for key in ("model_id", "revision", "frontend_sha256"):
            if r_cm.get(key) != c_cm.get(key):
                mismatches.append(f"checkpoint_and_model:{key}")

        r_tok = r_prov.get("tokenizer_provenance") or {}
        c_tok = current_provenance.get("tokenizer_provenance") or {}
        if c_tok.get("available"):
            if r_tok.get("tokenizer_config_sha256") != c_tok.get("tokenizer_config_sha256"):
                mismatches.append("tokenizer_config_sha256")
            if r_tok.get("chat_template_sha256") != c_tok.get("chat_template_sha256"):
                mismatches.append("chat_template_sha256")

        r_k = r_prov.get("kernel_backend_config") or {}
        c_k = current_provenance.get("kernel_backend_config") or {}
        c_ss_raw = current_provenance.get("split_and_seed_manifest")
        c_ss = c_ss_raw if isinstance(c_ss_raw, Mapping) else {}
        if expected_receipt_split_namespace is not None:
            exp_r_ns: Any = str(expected_receipt_split_namespace)
            exp_r_dev: Any = (
                "phase1_5_v2_dev_micro"
                if exp_r_ns == "phase1_5_v2_dev_micro"
                else c_ss.get("dev_split")
            )
        elif c_ss.get("split_namespace") == "phase1_5_clean_v2":
            exp_r_ns = "phase1_5_v2_dev_micro"
            exp_r_dev = "phase1_5_v2_dev_micro"
        else:
            exp_r_ns = c_ss.get("split_namespace")
            exp_r_dev = c_ss.get("dev_split")
        if r_ss.get("split_namespace") != exp_r_ns:
            mismatches.append("split_namespace")
        if r_ss.get("dev_split") != exp_r_dev:
            mismatches.append("dev_split")
        if r_ss.get("sealed_split") is not None:
            mismatches.append("sealed_split")
        for sk in ("shuffle_seed", "bootstrap_seed", "filler_seed", "probe_fit_seed", "donor_seed"):
            if r_ss.get(sk) != c_ss.get(sk):
                mismatches.append(f"split_seed:{sk}")
        if r_k.get("declared_backend_pin") != c_k.get("declared_backend_pin"):
            mismatches.append("declared_backend_pin")
        if r_k.get("cuda_allow_tf32") or r_k.get("cudnn_allow_tf32"):
            mismatches.append("receipt_tf32_enabled")
        if check_current_tf32 and (c_k.get("cuda_allow_tf32") or c_k.get("cudnn_allow_tf32")):
            mismatches.append("current_tf32_enabled")
        if r_k.get("dispatch_observed") and c_k.get("dispatch_observed"):
            for key in ("fast_stack_status", "causal_conv1d_fallback_active", "torch_version", "transformers_version"):
                if r_k.get(key) != c_k.get(key):
                    mismatches.append(f"kernel_backend:{key}")
        elif require_kernel_dispatch_match and not r_k.get("dispatch_observed"):
            mismatches.append("receipt_missing_dispatch_observed")

    passed = len(mismatches) == 0
    return {
        "passed": passed,
        "receipt_path": str(rp),
        "reason": "ok" if passed else "; ".join(mismatches),
        "mismatches": mismatches,
        "receipt_timestamp_utc": rec.get("timestamp_utc"),
        "measured_timings": rec.get("measured_timings"),
    }


def write_dev_micro_ready_receipt(
    out_dir_or_path: Path,
    *,
    mode: str,
    ready_for_clean_rerun: bool,
    gate_verdict: str,
    dev_micro_gates: Mapping[str, Any],
    provenance: Mapping[str, Any],
    measured_timings: Mapping[str, Any],
) -> Path:
    """Write versioned dev_micro_ready_receipt.json for clean-rerun preflight gating."""
    receipt = {
        "schema": "phase1_5_clean_rerun_receipt_v1",
        "mode": str(mode),
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "ready_for_clean_rerun": bool(ready_for_clean_rerun),
        "gate_verdict": str(gate_verdict),
        "dev_micro_gates": dict(dev_micro_gates),
        "provenance": dict(provenance),
        "measured_timings": dict(measured_timings),
    }
    target = Path(out_dir_or_path)
    p = target if target.suffix.lower() == ".json" else (target / PHASE1_5_DEFAULT_RECEIPT_FILENAME)
    p.parent.mkdir(parents=True, exist_ok=True)
    write_phase1_sanitized_json(p, receipt)
    return p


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
    text_anchor_pre_prefix: str = ""
    text_anchor_prompt: str = ""
    text_anchor_gold_json: str = ""
    text_anchor_targets: tuple[AtomicSlotTarget, ...] = ()
    text_anchor_required_slots: tuple[str, ...] = ()
    text_anchor_evidence: tuple[tuple[int, int], ...] = ()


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


def _serialize_phase1_5_gold_json(
    targets: Sequence[AtomicSlotTarget],
    evidence: Sequence[tuple[int, int]],
    *,
    fs_hz: float | None = None,
    canonical_labels: bool = True,
) -> str:
    """Serialize Phase 1.5 gold JSON with ': ' separator to prevent BPE ':-' cross-sign merge."""
    compact = _serialize_gold_json(targets, evidence, fs_hz=fs_hz, canonical_labels=canonical_labels)
    obj = json.loads(compact)
    return json.dumps(obj, separators=(", ", ": "))


def _format_phase1_5_json_prompt(
    task_instruction: str,
    slot_specs: Sequence[tuple[str, str]],
    *,
    example_json: str,
) -> str:
    """Format Phase 1.5 JSON v1 prompt with exactly one valid legal JSON example (non-colliding)."""
    slots_desc = ", ".join(f"{name} ({desc})" for name, desc in slot_specs)
    return (
        f"{task_instruction}\n"
        f'Return exactly one raw JSON v1 object (no markdown, no extra text) with keys '
        f'"v": 1, "items": [...], "evidence": [[start_sample, end_sample], ...] '
        f"containing ordered slots: {slots_desc}. "
        f'Use {{"slot": "<slot_name>", ...}} objects inside "items" (do NOT use the slot name as a dict key).\n'
        f"Example valid JSON: {example_json}\n"
        f'If physically unidentifiable, emit kind "abstain" with one frozen reason from '
        f"{list(FROZEN_ABSTENTION_REASONS)}."
    )


def _freq_example_json(unit_choice: str) -> str:
    ex_val: int | float = 1.2 if unit_choice == "kHz" else 1234
    return json.dumps(
        {
            "v": 1,
            "items": [{"slot": "freq_offset", "kind": "scalar", "value": ex_val, "unit": str(unit_choice)}],
            "evidence": [[0, 1024]],
        },
        separators=(", ", ": "),
    )


def _make_freq_prompts(
    *,
    template_family: str,
    n_valid: int,
    unit_choice: str,
) -> tuple[str, str]:
    ex_json = _freq_example_json(unit_choice)
    if template_family == "orig":
        prompt_f = _format_phase1_5_json_prompt(
            f"Estimate the signed baseband frequency offset of the active complex signal on [0,{n_valid}) in {unit_choice}.",
            [("freq_offset", f'kind "scalar", unit "{unit_choice}"')],
            example_json=ex_json,
        )
    else:
        prompt_f = (
            f"Determine the signed baseband carrier offset of the waveform active across samples 0 to {n_valid} in {unit_choice}.\n"
            f'Return exactly one raw JSON v1 object (no markdown, no extra text) with keys '
            f'"v": 1, "items": [...], "evidence": [[start_sample, end_sample], ...] '
            f'containing ordered slots: freq_offset (kind "scalar", unit "{unit_choice}"). '
            f'Use {{"slot": "freq_offset", ...}} inside "items" (never use the slot name as a dict key).\n'
            f"Example valid JSON: {ex_json}\n"
            f'If physically unidentifiable, emit kind "abstain" with one frozen reason from '
            f"{list(FROZEN_ABSTENTION_REASONS)}."
        )
    prompt_c = (
        f"Signed frequency offset on [0,{n_valid}) in {unit_choice}. "
        f'Emit raw JSON v1 ({{"v": 1, "items": [{{"slot": "freq_offset", "kind": "scalar", "value": ..., "unit": "{unit_choice}"}}], "evidence": [[0, {n_valid}]]}} or abstain).'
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
    ex_json = json.dumps(
        {
            "v": 1,
            "items": [{"slot": "stronger", "kind": "choice", "value": "A"}],
            "evidence": [[0, 512], [1024, 1536]],
        },
        separators=(", ", ": "),
    )
    if template_family == "orig":
        prompt_f = _format_phase1_5_json_prompt(
            f"Compare RMS amplitude of burst A [{on_a},{off_a}) and burst B [{on_b},{off_b}). "
            f"Which interval has larger RMS amplitude ('A' or 'B')?",
            [("stronger", 'kind "choice", value "A" or "B"')],
            example_json=ex_json,
        )
    else:
        prompt_f = (
            f"Evaluate bursts at [{on_a},{off_a}) (A) and [{on_b},{off_b}) (B); state which burst carries greater RMS amplitude ('A' or 'B').\n"
            f'Return exactly one raw JSON v1 object (no markdown, no extra text) with keys '
            f'"v": 1, "items": [...], "evidence": [[start_sample, end_sample], ...] '
            f'containing ordered slots: stronger (kind "choice", value "A" or "B"). '
            f'Use {{"slot": "stronger", ...}} inside "items".\n'
            f"Example valid JSON: {ex_json}\n"
            f'If physically unidentifiable, emit kind "abstain" with one frozen reason from '
            f"{list(FROZEN_ABSTENTION_REASONS)}."
        )
    prompt_c = (
        f"Compare RMS on [{on_a},{off_a}) vs [{on_b},{off_b}). "
        f'Emit raw JSON v1 ({{"v": 1, "items": [{{"slot": "stronger", "kind": "choice", "value": "A"|"B"}}], "evidence": [[{on_a}, {off_a}], [{on_b}, {off_b}]]}}).'
    )
    return prompt_f, prompt_c


def _make_unchanged_fact_prompt(n_valid: int) -> tuple[str, str, tuple[AtomicSlotTarget, ...], tuple[str, ...]]:
    ex_json = json.dumps(
        {
            "v": 1,
            "items": [{"slot": "active_samples", "kind": "count", "value": 1024}],
            "evidence": [[0, 1024]],
        },
        separators=(", ", ": "),
    )
    prompt = _format_phase1_5_json_prompt(
        f"Report the active sample count of the attached signal recording in samples (expected interval [0,{n_valid})).",
        [("active_samples", 'kind "count", non-negative integer')],
        example_json=ex_json,
    )
    target = (AtomicSlotTarget(slot="active_samples", kind="count", value=int(n_valid)),)
    ev = ((0, int(n_valid)),)
    gold = _serialize_phase1_5_gold_json(target, ev, canonical_labels=True)
    return prompt, gold, target, ("active_samples",)


def _make_unchanged_text_anchor_bundle(
    pair_num: int, n_valid: int
) -> tuple[str, str, str, tuple[AtomicSlotTarget, ...], tuple[str, ...], tuple[tuple[int, int], ...]]:
    """Dev-set text-anchored invariant query solvable by intact frozen host pre- and post-swap."""
    tag = f"CH_DEV_{(pair_num % 16) + 1:02d}"
    pre_prefix = f"Session channel_tag: {tag}. Preserve this session channel_tag across any signal updates.\n"
    ex_json = json.dumps(
        {
            "v": 1,
            "items": [{"slot": "channel_tag", "kind": "choice", "value": "CH_EX_00"}],
            "evidence": [[0, 1024]],
        },
        separators=(", ", ": "),
    )
    prompt = _format_phase1_5_json_prompt(
        f"Report the exact session channel_tag string stated before the signal recording, using evidence [[0,{n_valid}]].",
        [("channel_tag", 'kind "choice", exact string tag')],
        example_json=ex_json,
    )
    target = (AtomicSlotTarget(slot="channel_tag", kind="choice", value=tag),)
    ev = ((0, int(n_valid)),)
    gold = _serialize_phase1_5_gold_json(target, ev, canonical_labels=True)
    return pre_prefix, prompt, gold, target, ("channel_tag",), ev


def _unchanged_gold_evidence(mem: Phase1_5Member) -> tuple[tuple[int, int], ...]:
    """Extract the ((0, n_valid),) evidence intervals from mem.unchanged_gold_json."""
    try:
        parsed = json.loads(mem.unchanged_gold_json)
        ev_list = parsed.get("evidence", ())
        if isinstance(ev_list, list) and ev_list:
            return tuple((int(iv[0]), int(iv[1])) for iv in ev_list)
    except Exception:
        pass
    return ((0, int(mem.n_valid)),)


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
    if split in PHASE1_5_CLEAN_V2_NAMESPACES:
        return PHASE1_5_CLEAN_V2_NAMESPACES[split]
    raise ValueError(
        f"split must be in {(*PHASE1_5_SPLIT_NAMESPACES, 'phase1_5_probe_train', *PHASE1_5_CLEAN_V2_NAMESPACES)}, got {split!r}"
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
                # Donor-compatible same-sign pair: |nu0 - nu1| > 2/64 AND equal canonical digit width
                fs_scale = fs_hz * scale
                nu_min, nu_max = 0.05, 0.39
                v_mid = 0.20 * fs_scale
                d_cand = math.floor(math.log10(max(v_mid, 1e-9)))
                best_bounds = (nu_min, nu_max)
                best_width = 0.0
                for dec_exp in (d_cand - 1, d_cand, d_cand + 1):
                    lo_b = max(nu_min, (10.0**dec_exp) / fs_scale)
                    hi_b = min(nu_max, (10.0 ** (dec_exp + 1) - 1e-6) / fs_scale)
                    if hi_b - lo_b > best_width:
                        best_width = hi_b - lo_b
                        best_bounds = (lo_b, hi_b)
                b_lo, b_hi = best_bounds
                span = b_hi - b_lo
                if span > _SAME_SIGN_MIN_DELTA_NU + 0.04:
                    lo_hi = b_lo + 0.35 * span
                    hi_lo = b_hi - 0.35 * span
                    if hi_lo - lo_hi <= _SAME_SIGN_MIN_DELTA_NU + 0.01:
                        lo_hi = b_lo + 0.25 * span
                        hi_lo = b_hi - 0.25 * span
                    nu_lo = float(rng.uniform(b_lo, lo_hi))
                    nu_hi = float(rng.uniform(hi_lo, b_hi))
                    for _attempt in range(24):
                        t_lo = AtomicSlotTarget(
                            slot="freq_offset",
                            kind="scalar",
                            value=(float(pol_sign) * nu_lo * fs_hz) * scale,
                            unit=unit_choice,
                            quantity="signed_freq_offset",
                            tol_abs=tol_hz,
                            require_sign=True,
                        )
                        t_hi = AtomicSlotTarget(
                            slot="freq_offset",
                            kind="scalar",
                            value=(float(pol_sign) * nu_hi * fs_hz) * scale,
                            unit=unit_choice,
                            quantity="signed_freq_offset",
                            tol_abs=tol_hz,
                            require_sign=True,
                        )
                        s_lo_str = str(_format_canonical_scalar(float(t_lo.value), t_lo, fs_hz=fs_hz))
                        s_hi_str = str(_format_canonical_scalar(float(t_hi.value), t_hi, fs_hz=fs_hz))
                        if len(s_lo_str) == len(s_hi_str) and abs(nu_hi - nu_lo) > _SAME_SIGN_MIN_DELTA_NU + 0.005:
                            break
                        nu_lo = float(rng.uniform(b_lo, lo_hi))
                        nu_hi = float(rng.uniform(hi_lo, b_hi))
                else:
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
            ta_prefix, ta_prompt, ta_gold, ta_targets, ta_slots, ta_ev = _make_unchanged_text_anchor_bundle(
                pair_num, n_valid
            )
            ev = ((0, n_valid),)
            pid = f"{pid_prefix}_freq_{pair_num:05d}"
            pg_id = f"{pg_prefix}_freq_{pair_num:05d}"
            freq_ex_json = _freq_example_json(unit_choice)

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
                gold = _serialize_phase1_5_gold_json(targ, ev, fs_hz=fs_hz, canonical_labels=True)
                s_val_fmt = _format_canonical_scalar(val_unit, targ[0], fs_hz=fs_hz)
                oracle_prompt = _format_phase1_5_json_prompt(
                    f"Given measured signed baseband frequency offset {s_val_fmt} {unit_choice} on [0,{n_valid}), "
                    f"report the exact signed offset in {unit_choice} with evidence [[0,{n_valid}]].",
                    [("freq_offset", f'kind "scalar", unit "{unit_choice}"')],
                    example_json=freq_ex_json,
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
                    text_anchor_pre_prefix=ta_prefix,
                    text_anchor_prompt=ta_prompt,
                    text_anchor_gold_json=ta_gold,
                    text_anchor_targets=ta_targets,
                    text_anchor_required_slots=ta_slots,
                    text_anchor_evidence=ta_ev,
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

    if split == "phase1_5_dev":
        orig_tpls, fresh_tpls = _AMP_PRIMARY_TEMPLATES_DEV, _AMP_FRESH_TEMPLATES_DEV
    elif split in ("phase1_5_v2_dev", "phase1_5_v2_dev_micro", "phase1_5_v2_probe_train"):
        orig_tpls, fresh_tpls = _AMP_PRIMARY_TEMPLATES_V2_DEV, _AMP_FRESH_TEMPLATES_V2_DEV
    elif split.startswith("phase1_5_v2_"):
        orig_tpls, fresh_tpls = _AMP_PRIMARY_TEMPLATES_V2_SEALED, _AMP_FRESH_TEMPLATES_V2_SEALED
    else:
        orig_tpls, fresh_tpls = _AMP_PRIMARY_TEMPLATES_SEALED, _AMP_FRESH_TEMPLATES_SEALED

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
            ta_prefix, ta_prompt, ta_gold, ta_targets, ta_slots, ta_ev = _make_unchanged_text_anchor_bundle(
                pair_num, n
            )
            ev = ((on_a, off_a), (on_b, off_b))
            pid = f"{pid_prefix}_amp_{pair_num:05d}"
            pg_id = f"{pg_prefix}_amp_{pair_num:05d}"
            amp_ex_json = json.dumps(
                {
                    "v": 1,
                    "items": [{"slot": "stronger", "kind": "choice", "value": "A"}],
                    "evidence": [[0, 512], [1024, 1536]],
                },
                separators=(", ", ": "),
            )

            def _build_amp_member(
                m_idx: int,
                pol_val: int,
                wav: np.ndarray,
                pg_override: str | None = None,
                ex_suffix: str = "",
            ) -> Phase1_5Member:
                choice_str = "A" if pol_val > 0 else "B"
                targ = (AtomicSlotTarget(slot="stronger", kind="choice", value=choice_str),)
                gold = _serialize_phase1_5_gold_json(targ, ev, canonical_labels=True)
                oracle_prompt = _format_phase1_5_json_prompt(
                    f"Given measured RMS amplitude ordering stronger={choice_str} between [{on_a},{off_a}) and [{on_b},{off_b}), report stronger ('A' or 'B').",
                    [("stronger", 'kind "choice", value "A" or "B"')],
                    example_json=amp_ex_json,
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
                    text_anchor_pre_prefix=ta_prefix,
                    text_anchor_prompt=ta_prompt,
                    text_anchor_gold_json=ta_gold,
                    text_anchor_targets=ta_targets,
                    text_anchor_required_slots=ta_slots,
                    text_anchor_evidence=ta_ev,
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


def verify_phase1_5_all_split_disjointness(
    *,
    dev_panel: Phase1_5Panel | None = None,
    sealed_panel: Phase1_5Panel | None = None,
    v2_dev_panel: Phase1_5Panel | None = None,
    v2_dev_micro_panel: Phase1_5Panel | None = None,
    v2_sealed_panel: Phase1_5Panel | None = None,
) -> dict[str, Any]:
    """Verify zero pool and example leakage across all 21 splits (210 pairwise checks)."""
    from .atomic_suite import generate_atomic_family_batch
    from .phase1_legibility_probe import generate_phase1_endpoint_suite

    combined_ns: dict[str, Mapping[str, Any]] = {}
    combined_ns.update(SPLIT_NAMESPACES)
    combined_ns.update(PHASE1_SPLIT_NAMESPACES)
    combined_ns.update(OPT_A_SPLIT_NAMESPACES)
    combined_ns.update(PHASE1_5_SPLIT_NAMESPACES)
    combined_ns["phase1_5_probe_train"] = PHASE1_5_PROBE_TRAIN_NAMESPACE
    combined_ns.update(PHASE1_5_CLEAN_V2_NAMESPACES)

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
        + [nv for v2ns in PHASE1_5_CLEAN_V2_NAMESPACES.values() for nv in v2ns["n_valid_choices"]]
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
    ptrain_p = generate_phase1_5_frequency_suite("phase1_5_probe_train", num_pairs=16)
    v2_ptrain_p = generate_phase1_5_frequency_suite("phase1_5_v2_probe_train", num_pairs=16)
    v2_dev_p = v2_dev_panel if v2_dev_panel is not None else generate_phase1_5_frequency_suite("phase1_5_v2_dev")
    v2_dm_p = v2_dev_micro_panel if v2_dev_micro_panel is not None else generate_phase1_5_frequency_suite("phase1_5_v2_dev_micro")
    v2_seal_p = v2_sealed_panel if v2_sealed_panel is not None else generate_phase1_5_frequency_suite("phase1_5_v2_sealed")

    for name, pan in (
        ("phase1_5_dev", dev_p),
        ("phase1_5_sealed", sealed_p),
        ("phase1_5_probe_train", ptrain_p),
        ("phase1_5_v2_probe_train", v2_ptrain_p),
        ("phase1_5_v2_dev", v2_dev_p),
        ("phase1_5_v2_dev_micro", v2_dm_p),
        ("phase1_5_v2_sealed", v2_seal_p),
    ):
        split_map[name] = [
            _to_atomic_shim(ex) for ex in (_to_phase1_example(m) for p in pan.pairs for m in (p.member_0, p.member_1))
        ]

    multi = verify_multi_split_zero_leakage(split_map)
    n_sp = len(split_map)
    return {
        "namespace_pools_disjoint": bool(pool_ok),
        "total_splits": n_sp,
        "total_pair_checks": (n_sp * (n_sp - 1)) // 2,
        "multi_split_audit": multi,
        "passed": bool(pool_ok and multi["passed"]),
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
    if not torch.isfinite(pred_hidden).all():
        raise ValueError("pred_hidden contains non-finite values in compute_4span_ce_breakdown")

    dev = pred_hidden.device
    tgt_t = torch.tensor(list(ans_ids), dtype=torch.long, device=dev)
    per_tok_ce: list[float] = []
    c_sz = max(1, int(chunk_size))
    with torch.inference_mode():
        for st in range(0, n_tok, c_sz):
            en = min(st + c_sz, n_tok)
            logits_c = lm_head(pred_hidden[:, st:en, :]).float().squeeze(0)
            if not torch.isfinite(logits_c).all():
                raise ValueError("logits_c contains non-finite values in compute_4span_ce_breakdown")
            ce_c = F.cross_entropy(logits_c, tgt_t[st:en], reduction="none")
            if not torch.isfinite(ce_c).all():
                raise ValueError("ce_c contains non-finite values in compute_4span_ce_breakdown")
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
    if (not math.isfinite(total_ce_sum)) or (not math.isfinite(span_ce_sum)):
        raise ValueError(f"Non-finite 4-span CE sums: span={span_ce_sum!r}, total={total_ce_sum!r}")
    if not (abs(span_ce_sum - total_ce_sum) < 1e-4):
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
                if torch.is_tensor(tens):
                    ptrs.append((int(tens.data_ptr()), int(tens.untyped_storage().data_ptr())))
        else:
            c0 = layer.conv_states[0] if getattr(layer, "conv_states", None) else None
            r0 = layer.recurrent_states[0] if getattr(layer, "recurrent_states", None) else None
            if torch.is_tensor(c0):
                ptrs.append((int(c0.data_ptr()), int(c0.untyped_storage().data_ptr())))
            if torch.is_tensor(r0):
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


def _canonicalize_conv_kernel_size(cks_raw: Any) -> Any:
    """Canonicalize conv_kernel_size across dict/Mapping, list/tuple, tensor, int, and None losslessly for JSON."""
    if cks_raw is None:
        return None
    if isinstance(cks_raw, Mapping):
        def _sort_key(item: tuple[Any, Any]) -> tuple[int, Any]:
            k_str = str(item[0])
            try:
                return (0, int(k_str))
            except Exception:
                return (1, k_str)

        return {
            str(k): _canonicalize_conv_kernel_size(v)
            for k, v in sorted(cks_raw.items(), key=_sort_key)
        }
    if isinstance(cks_raw, (list, tuple)):
        return [_canonicalize_conv_kernel_size(x) for x in cks_raw]
    if torch.is_tensor(cks_raw):
        if cks_raw.ndim == 0:
            return int(cks_raw.item())
        return [int(x) for x in cks_raw.reshape(-1).tolist()]
    return int(cks_raw)


def _extract_slot0_tensor_cpu(container: Any) -> torch.Tensor | None:
    t: Any = None
    if isinstance(container, Mapping):
        t = container.get(0)
    elif isinstance(container, (list, tuple)):
        t = container[0] if len(container) > 0 else None
    elif torch.is_tensor(container):
        t = container
    return t.detach().cpu().clone() if torch.is_tensor(t) else None


def _coerce_slot0_bool(raw: Any) -> bool:
    if callable(raw):
        try:
            res = raw()
        except TypeError:
            res = raw(0)
        return bool(res) if callable(res) else _coerce_slot0_bool(res)
    if isinstance(raw, Mapping):
        if 0 in raw:
            val = raw[0]
        elif "0" in raw:
            val = raw["0"]
        else:
            return False
        return _coerce_slot0_bool(val) if torch.is_tensor(val) else bool(val)
    if isinstance(raw, (list, tuple)):
        if len(raw) == 0:
            return False
        val = raw[0]
        return _coerce_slot0_bool(val) if torch.is_tensor(val) else bool(val)
    if torch.is_tensor(raw):
        return bool(raw.reshape(-1)[0].item()) if raw.numel() > 0 else False
    return bool(raw) if raw is not None else False


def _extract_has_previous_state_flag(layer: Any) -> bool:
    return _coerce_slot0_bool(getattr(layer, "has_previous_state", None))


def _finite_or_none(val: Any) -> float | None:
    if val is None:
        return None
    f_val = float(val)
    return f_val if math.isfinite(f_val) else None


def _nan_max(*vals: float) -> float:
    if not vals:
        return 0.0
    return float("nan") if any(math.isnan(v) for v in vals) else max(vals)


def extract_full_cache_snapshot(
    cache: Any,
    *,
    full_attn_layers: frozenset[int],
    sig_start: int = 0,
    sig_end: int = 0,
) -> dict[str, Any]:
    """Snapshot Full-Attn (pre/old/new/full KV) + ALL DeltaNet conv/recurrent states & flags."""
    full_attn: dict[int, dict[str, torch.Tensor | None]] = {}
    deltanet: dict[int, dict[str, Any]] = {}
    if hasattr(cache, "get_seq_length"):
        seq_raw = cache.get_seq_length()
        if torch.is_tensor(seq_raw):
            seq_len: int | None = int(seq_raw.item()) if seq_raw is not None else None
        elif seq_raw is not None:
            seq_len = int(seq_raw)
        else:
            seq_len = None
    else:
        seq_len = None

    if isinstance(cache, (list, tuple)):
        layout = "list"
        for idx, (t0, t1) in enumerate(cache):
            if idx in full_attn_layers:
                k_c = t0.detach().cpu().clone() if torch.is_tensor(t0) else None
                v_c = t1.detach().cpu().clone() if torch.is_tensor(t1) else None
                if seq_len is None and k_c is not None and k_c.ndim >= 3:
                    seq_len = int(k_c.shape[2])
                full_attn[idx] = {"keys": k_c, "values": v_c}
            else:
                c_c = t0.detach().cpu().clone() if torch.is_tensor(t0) else None
                r_c = t1.detach().cpu().clone() if torch.is_tensor(t1) else None
                deltanet[idx] = {
                    "conv_state": c_c,
                    "recurrent_state": r_c,
                    "has_previous_state": True,
                    "record_past": False,
                    "conv_kernel_size": int(c_c.shape[-1] + 1) if (c_c is not None and c_c.ndim >= 1) else None,
                }
    else:
        layout = "dynamic_cache"
        for idx, layer in enumerate(getattr(cache, "layers", ())):
            if idx in full_attn_layers:
                k_raw = getattr(layer, "keys", None)
                v_raw = getattr(layer, "values", None)
                k_c = k_raw.detach().cpu().clone() if torch.is_tensor(k_raw) else None
                v_c = v_raw.detach().cpu().clone() if torch.is_tensor(v_raw) else None
                if seq_len is None and k_c is not None and k_c.ndim >= 3:
                    seq_len = int(k_c.shape[2])
                full_attn[idx] = {"keys": k_c, "values": v_c}
            else:
                rec_past_raw = getattr(layer, "record_past", False)
                rec_past_val = bool(rec_past_raw()) if callable(rec_past_raw) else bool(rec_past_raw)
                deltanet[idx] = {
                    "conv_state": _extract_slot0_tensor_cpu(getattr(layer, "conv_states", None)),
                    "recurrent_state": _extract_slot0_tensor_cpu(getattr(layer, "recurrent_states", None)),
                    "has_previous_state": _extract_has_previous_state_flag(layer),
                    "record_past": rec_past_val,
                    "conv_kernel_size": _canonicalize_conv_kernel_size(getattr(layer, "conv_kernel_size", None)),
                }

    return {
        "layout": layout,
        "seq_length": seq_len,
        "sig_start": int(sig_start),
        "sig_end": int(sig_end),
        "full_attn": full_attn,
        "deltanet": deltanet,
    }


def compare_full_cache_snapshots(
    snap_a: Mapping[str, Any],
    snap_b: Mapping[str, Any],
    *,
    sig_start: int | None = None,
    sig_end: int | None = None,
) -> dict[str, Any]:
    """Compare Full-Attn (pre_signal, old_signal, new_text, full) & DeltaNet (conv, rec, flags)."""
    s0 = int(snap_a.get("sig_start", 0) if sig_start is None else sig_start)
    s1 = int(snap_a.get("sig_end", 0) if sig_end is None else sig_end)
    seq_a = snap_a.get("seq_length")
    seq_b = snap_b.get("seq_length")
    seq_len_equal = (seq_a == seq_b)

    fa_a: Mapping[int, Mapping[str, torch.Tensor | None]] = snap_a["full_attn"]
    fa_b: Mapping[int, Mapping[str, torch.Tensor | None]] = snap_b["full_attn"]
    dn_a: Mapping[int, Mapping[str, Any]] = snap_a["deltanet"]
    dn_b: Mapping[int, Mapping[str, Any]] = snap_b["deltanet"]

    if set(fa_a.keys()) != set(fa_b.keys()) or set(dn_a.keys()) != set(dn_b.keys()):
        return {
            "full_cache_equal": False,
            "required_cache_fields_present": False,
            "all_caches_finite": False,
            "seq_length_equal": False,
            "layers_equal": False,
            "pre_signal_kv_equal": False,
            "old_signal_kv_equal": False,
            "new_text_kv_equal": False,
            "full_kv_equal": False,
            "deltanet_conv_equal": False,
            "deltanet_rec_equal": False,
            "deltanet_flags_equal": False,
            "pre_signal_kv_max_abs": None,
            "old_signal_kv_max_abs": None,
            "new_text_kv_max_abs": None,
            "full_kv_max_abs": None,
            "deltanet_conv_max_abs": None,
            "deltanet_rec_max_abs": None,
            "first_diverging_cache_layer": 0,
            "per_layer_max_abs": {},
        }

    required_fields_present = bool(fa_a or dn_a)
    all_caches_finite = True

    def _pair_diff(ta: torch.Tensor | None, tb: torch.Tensor | None, *, required: bool = True) -> tuple[bool, float]:
        nonlocal required_fields_present, all_caches_finite
        if ta is None or tb is None:
            if required:
                required_fields_present = False
                return False, float("inf")
            return (True, 0.0) if (ta is None and tb is None) else (False, float("inf"))
        if ta.shape != tb.shape:
            return False, float("inf")
        if ta.numel() == 0:
            return True, 0.0
        if not (bool(torch.isfinite(ta).all().item()) and bool(torch.isfinite(tb).all().item())):
            all_caches_finite = False
            return False, float("nan")
        eq = bool(torch.equal(ta, tb))
        mx = float((ta.float() - tb.float()).abs().max().item())
        if not math.isfinite(mx):
            all_caches_finite = False
            return False, float("nan")
        return eq, mx

    pre_eq, old_eq, new_eq, full_eq = True, True, True, True
    pre_max, old_max, new_max, full_max = 0.0, 0.0, 0.0, 0.0
    dn_conv_eq, dn_rec_eq, dn_flags_eq = True, True, True
    dn_conv_max, dn_rec_max = 0.0, 0.0
    per_layer_max: dict[int, float | None] = {}
    diverged_layers: list[int] = []

    for idx in sorted(fa_a.keys()):
        ka, va = fa_a[idx]["keys"], fa_a[idx]["values"]
        kb, vb = fa_b[idx]["keys"], fa_b[idx]["values"]
        eq_k, mx_k = _pair_diff(ka, kb, required=True)
        eq_v, mx_v = _pair_diff(va, vb, required=True)
        layer_eq = eq_k and eq_v
        layer_mx = _nan_max(mx_k, mx_v)
        full_eq = full_eq and layer_eq
        full_max = _nan_max(full_max, layer_mx)

        k_3d = ka is not None and kb is not None and ka.ndim >= 3 and kb.ndim >= 3
        v_3d = va is not None and vb is not None and va.ndim >= 3 and vb.ndim >= 3
        kv_3d = k_3d and v_3d
        t_a = int(ka.shape[2]) if (ka is not None and ka.ndim >= 3) else 0
        t_b = int(kb.shape[2]) if (kb is not None and kb.ndim >= 3) else 0
        if s0 > 0:
            if kv_3d:
                eq_pk, mx_pk = _pair_diff(ka[:, :, :s0, :], kb[:, :, :s0, :], required=True)
                eq_pv, mx_pv = _pair_diff(va[:, :, :s0, :], vb[:, :, :s0, :], required=True)
                pre_eq = pre_eq and eq_pk and eq_pv
                pre_max = _nan_max(pre_max, mx_pk, mx_pv)
            elif not layer_eq:
                pre_eq = False
                pre_max = _nan_max(pre_max, float("inf"))
        if s1 > s0:
            if kv_3d:
                eq_ok, mx_ok = _pair_diff(ka[:, :, s0:s1, :], kb[:, :, s0:s1, :], required=True)
                eq_ov, mx_ov = _pair_diff(va[:, :, s0:s1, :], vb[:, :, s0:s1, :], required=True)
                old_eq = old_eq and eq_ok and eq_ov
                old_max = _nan_max(old_max, mx_ok, mx_ov)
            elif not layer_eq:
                old_eq = False
                old_max = _nan_max(old_max, float("inf"))
        if max(t_a, t_b) > s1:
            if kv_3d:
                eq_nk, mx_nk = _pair_diff(ka[:, :, s1:, :], kb[:, :, s1:, :], required=True)
                eq_nv, mx_nv = _pair_diff(va[:, :, s1:, :], vb[:, :, s1:, :], required=True)
                new_eq = new_eq and eq_nk and eq_nv
                new_max = _nan_max(new_max, mx_nk, mx_nv)
            elif not layer_eq:
                new_eq = False
                new_max = _nan_max(new_max, float("inf"))

        per_layer_max[int(idx)] = _finite_or_none(layer_mx)
        if not layer_eq:
            diverged_layers.append(int(idx))

    for idx in sorted(dn_a.keys()):
        da, db = dn_a[idx], dn_b[idx]
        eq_c, mx_c = _pair_diff(da["conv_state"], db["conv_state"], required=True)
        eq_r, mx_r = _pair_diff(da["recurrent_state"], db["recurrent_state"], required=True)
        f_eq = (
            _coerce_slot0_bool(da.get("has_previous_state")) == _coerce_slot0_bool(db.get("has_previous_state"))
            and bool(da.get("record_past", False)) == bool(db.get("record_past", False))
            and _canonicalize_conv_kernel_size(da.get("conv_kernel_size"))
            == _canonicalize_conv_kernel_size(db.get("conv_kernel_size"))
        )
        dn_conv_eq = dn_conv_eq and eq_c
        dn_rec_eq = dn_rec_eq and eq_r
        dn_flags_eq = dn_flags_eq and f_eq
        dn_conv_max = _nan_max(dn_conv_max, mx_c)
        dn_rec_max = _nan_max(dn_rec_max, mx_r)
        layer_mx = _nan_max(mx_c, mx_r)
        per_layer_max[int(idx)] = _finite_or_none(layer_mx)
        if not (eq_c and eq_r and f_eq):
            diverged_layers.append(int(idx))

    full_cache_equal = bool(
        required_fields_present
        and all_caches_finite
        and seq_len_equal
        and full_eq
        and pre_eq
        and old_eq
        and new_eq
        and dn_conv_eq
        and dn_rec_eq
        and dn_flags_eq
    )
    return {
        "full_cache_equal": full_cache_equal,
        "required_cache_fields_present": bool(required_fields_present),
        "all_caches_finite": bool(all_caches_finite),
        "seq_length_equal": bool(seq_len_equal),
        "layers_equal": True,
        "pre_signal_kv_equal": bool(pre_eq),
        "old_signal_kv_equal": bool(old_eq),
        "new_text_kv_equal": bool(new_eq),
        "full_kv_equal": bool(full_eq),
        "deltanet_conv_equal": bool(dn_conv_eq),
        "deltanet_rec_equal": bool(dn_rec_eq),
        "deltanet_flags_equal": bool(dn_flags_eq),
        "pre_signal_kv_max_abs": _finite_or_none(pre_max),
        "old_signal_kv_max_abs": _finite_or_none(old_max),
        "new_text_kv_max_abs": _finite_or_none(new_max),
        "full_kv_max_abs": _finite_or_none(full_max),
        "deltanet_conv_max_abs": _finite_or_none(dn_conv_max),
        "deltanet_rec_max_abs": _finite_or_none(dn_rec_max),
        "first_diverging_cache_layer": min(diverged_layers) if diverged_layers else None,
        "per_layer_max_abs": per_layer_max,
    }


def _resolve_backbone_layers_and_norm(text_backbone: nn.Module) -> tuple[Any | None, nn.Module | None]:
    for direct_owner in (
        text_backbone,
        getattr(text_backbone, "language_model", None),
        getattr(text_backbone, "model", None),
        getattr(getattr(text_backbone, "model", None), "language_model", None),
    ):
        if direct_owner is not None and hasattr(direct_owner, "layers"):
            return direct_owner.layers, getattr(direct_owner, "norm", None)
    root = getattr(text_backbone, "tiny", text_backbone)
    for owner in (
        getattr(getattr(root, "model", None), "language_model", None),
        getattr(root, "language_model", None),
        getattr(root, "model", None),
        root,
    ):
        if owner is not None and hasattr(owner, "layers"):
            return owner.layers, getattr(owner, "norm", None)
    return None, None


def _build_fresh_cache_for_backbone(text_backbone: nn.Module, text_config: Any | None) -> Any:
    if text_config is not None and _module_accepts_kwarg(text_backbone, "cache"):
        try:
            from transformers.cache_utils import DynamicCache

            return DynamicCache(config=text_config, offloading=False)
        except ModuleNotFoundError:
            cache_cls = getattr(text_config, "cache_class", None)
            if cache_cls is not None:
                return cache_cls(config=text_config, offloading=False)
    return None


def _extract_session_meta_snapshot(sess: ConversationSignalSession) -> dict[str, Any]:
    seq_len = int(sess.past_key_values.get_seq_length()) if hasattr(sess.past_key_values, "get_seq_length") else None
    return {
        "consumed_tokens": int(sess.consumed_tokens),
        "latched": bool(sess.latched),
        "prefix_signal_mask": (
            None if sess.prefix_signal_mask is None else sess.prefix_signal_mask.detach().cpu().clone()
        ),
        "pending_token_id": sess.pending_token_id,
        "seq_length": seq_len,
        "full_attn_layers": sorted(int(x) for x in sess.full_attn_layers),
        "expected_num_layers": sess.expected_num_layers,
    }


def _compare_session_meta(meta_a: Mapping[str, Any], meta_b: Mapping[str, Any]) -> bool:
    for k in ("consumed_tokens", "latched", "pending_token_id", "seq_length", "full_attn_layers", "expected_num_layers"):
        if meta_a.get(k) != meta_b.get(k):
            return False
    ma = meta_a.get("prefix_signal_mask")
    mb = meta_b.get("prefix_signal_mask")
    if (ma is None) != (mb is None):
        return False
    if ma is not None and not torch.equal(ma, mb):
        return False
    return True


def _normalize_1d_pos_matches(pos_t: torch.Tensor, cp_1d: torch.Tensor) -> bool:
    """Verify 1D/2D/3D (mRoPE) position_ids match 1D cache_position exactly along sequence axis."""
    cp_flat = cp_1d.detach().cpu().to(dtype=torch.int64).reshape(-1)
    pos_cpu = pos_t.detach().cpu().to(dtype=torch.int64)
    n = int(cp_flat.numel())
    if n == 0 or pos_cpu.shape[-1] != n:
        return False
    rows = pos_cpu.reshape(-1, n)
    return all(bool(torch.equal(rows[i], cp_flat)) for i in range(int(rows.shape[0])))


def _verify_4way_trace_positions_and_masks(
    trace: Mapping[str, Any],
    *,
    expected_ranges: Sequence[tuple[int, int]],
    total_len: int,
) -> dict[str, Any]:
    """Validate backbone + decoder-layer cache_position, position_ids, and mask geometry."""
    calls = list(trace.get("calls") or [])
    layer_calls_map: Mapping[int, list[dict[str, Any]]] = trace.get("layer_calls") or {}
    expected_full = torch.arange(0, total_len, dtype=torch.int64)

    bb_pos = trace.get("position_ids")
    bb_pos_ok = True if bb_pos is None else _normalize_1d_pos_matches(bb_pos, expected_full)

    # Backbone 2D attention_mask check across calls (cumulative length on segmented paths)
    bb_mask_ok = True
    if calls:
        if len(calls) != len(expected_ranges):
            bb_mask_ok = False
        else:
            for c_obj, (_s, e_idx) in zip(calls, expected_ranges):
                am_sh = c_obj.get("attention_mask_shape")
                am_sum = c_obj.get("attention_mask_sum")
                if am_sh is not None and (tuple(am_sh) != (1, int(e_idx)) or am_sum != int(e_idx)):
                    bb_mask_ok = False
                    break

    bb_cp_observed = bool(calls) and all(bool(c.get("cache_position_present", False)) for c in calls)
    layer_cp_observed = False
    layer_cp_exact = True
    layer_pos_matches_cp = True
    layer_mask_ok = True
    layer_signatures: dict[int, list[tuple[Any, ...]]] = {}

    if layer_calls_map:
        layer_cp_observed = True
        for li in sorted(layer_calls_map.keys()):
            l_calls = layer_calls_map[li]
            sigs: list[tuple[Any, ...]] = []
            if len(l_calls) != len(expected_ranges):
                layer_cp_exact = False
                layer_mask_ok = False
            cp_parts: list[torch.Tensor] = []
            for idx_c, lc in enumerate(l_calls):
                cp_t = lc.get("cache_position")
                pos_t = lc.get("position_ids")
                if cp_t is None:
                    layer_cp_observed = False
                    layer_cp_exact = False
                else:
                    cp_1d = cp_t.reshape(-1).to(dtype=torch.int64)
                    cp_parts.append(cp_1d)
                    if idx_c < len(expected_ranges):
                        s_exp, e_exp = expected_ranges[idx_c]
                        exp_seg = torch.arange(s_exp, e_exp, dtype=torch.int64)
                        if not bool(torch.equal(cp_1d, exp_seg)):
                            layer_cp_exact = False
                    if pos_t is not None and not _normalize_1d_pos_matches(pos_t, cp_1d):
                        layer_pos_matches_cp = False

                # Expected attention/causal mask checks at layer forward
                if idx_c < len(expected_ranges):
                    s_exp, e_exp = expected_ranges[idx_c]
                    seg_len = int(e_exp - s_exp)
                    am_sh = lc.get("attention_mask_shape")
                    am_sum = lc.get("attention_mask_sum")
                    if am_sh is not None:
                        if len(am_sh) == 2:
                            if tuple(am_sh) != (1, int(e_exp)) or am_sum != int(e_exp):
                                layer_mask_ok = False
                        elif len(am_sh) == 4 and tuple(am_sh[-2:]) != (seg_len, int(e_exp)):
                            layer_mask_ok = False
                    cm_sh = lc.get("causal_mask_shape")
                    if cm_sh is not None and len(cm_sh) == 4 and tuple(cm_sh[-2:]) != (seg_len, int(e_exp)):
                        layer_mask_ok = False

                sigs.append(
                    (
                        lc.get("seq_len"),
                        lc.get("attention_mask_shape"),
                        lc.get("attention_mask_sum"),
                        lc.get("causal_mask_shape"),
                        lc.get("causal_mask_dtype"),
                        lc.get("causal_mask_sum"),
                        bool(lc.get("has_causal_mask", False)),
                    )
                )
            layer_signatures[int(li)] = sigs
            if cp_parts:
                cp_cat = torch.cat(cp_parts, dim=0)
                if not bool(torch.equal(cp_cat, expected_full)):
                    layer_cp_exact = False
            else:
                layer_cp_exact = False
    else:
        layer_cp_exact = bb_cp_observed

    cache_position_observed = bool(layer_cp_observed or bb_cp_observed)
    positions_ok = bool(
        bb_pos_ok
        and (layer_cp_exact if layer_calls_map else True)
        and (layer_pos_matches_cp if layer_calls_map else True)
    )
    return {
        "cache_position_observed": cache_position_observed,
        "layer_cache_position_observed": bool(layer_cp_observed),
        "layer_cache_position_exact": bool(layer_cp_exact),
        "layer_pos_matches_cache_pos": bool(layer_pos_matches_cp),
        "backbone_mask_ok": bool(bb_mask_ok),
        "layer_mask_ok": bool(layer_mask_ok),
        "positions_ok": positions_ok,
        "layer_signatures": layer_signatures,
    }


def _cache_snapshot_integrity(snap: Mapping[str, Any] | None) -> tuple[bool, bool]:
    """Check (required_fields_present, all_finite) on a single extract_full_cache_snapshot dict."""
    if snap is None:
        return False, False
    fa = snap.get("full_attn") or {}
    dn = snap.get("deltanet") or {}
    if not fa and not dn:
        return False, False
    req_ok = True
    fin_ok = True
    for entry in fa.values():
        k_t = entry.get("keys")
        v_t = entry.get("values")
        if k_t is None or v_t is None:
            req_ok = False
        else:
            if not (bool(torch.isfinite(k_t).all().item()) and bool(torch.isfinite(v_t).all().item())):
                fin_ok = False
    for entry in dn.values():
        c_t = entry.get("conv_state")
        r_t = entry.get("recurrent_state")
        if c_t is None or r_t is None:
            req_ok = False
        else:
            if not (bool(torch.isfinite(c_t).all().item()) and bool(torch.isfinite(r_t).all().item())):
                fin_ok = False
    return req_ok, fin_ok


def _safe_mask_sum(m: Any) -> int | float | None:
    if not torch.is_tensor(m):
        return None
    if m.dtype == torch.bool or not m.is_floating_point():
        return int(m.sum().item())
    if not bool(torch.isfinite(m).all().item()):
        return None
    s = float(m.float().sum().item())
    return int(s) if s.is_integer() else s


def _run_4way_single_case(
    *,
    case_name: str,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    root_embeds: torch.Tensor,
    root_signal_mask: torch.Tensor,
    suffix_embeds: torch.Tensor,
    lcp_embeds: torch.Tensor | None,
    text_config: Any | None,
    gate_mode: GateMode,
    order: str,
    tok_a: int | None,
    tok_b: int | None,
    ans_ids_0: Sequence[int] | None,
    ans_ids_1: Sequence[int] | None,
    embed_layer: nn.Module | None,
) -> dict[str, Any]:
    full_attn_layers, exp_num_layers = _infer_backbone_layer_layout(text_backbone, text_config)
    layers_mod, norm_mod = _resolve_backbone_layers_and_norm(text_backbone)
    dev = root_embeds.device
    s_len = int(root_embeds.shape[1])
    p_len = int(suffix_embeds.shape[1])
    a_len = int(lcp_embeds.shape[1]) if (lcp_embeds is not None and int(lcp_embeds.shape[1]) > 0) else 0
    has_lcp = a_len > 0

    sm_bool = root_signal_mask.to(dtype=torch.bool).reshape(-1)
    true_idx = torch.nonzero(sm_bool, as_tuple=False).reshape(-1)
    sig_start = int(true_idx[0].item()) if true_idx.numel() > 0 else 0
    sig_end = int(true_idx[-1].item()) + 1 if true_idx.numel() > 0 else 0

    parts = [root_embeds, suffix_embeds] + ([lcp_embeds] if has_lcp and lcp_embeds is not None else [])
    full_emb = torch.cat(parts, dim=1)
    total_len = int(full_emb.shape[1])
    full_smask = torch.zeros((1, total_len), dtype=torch.bool, device=dev)
    full_smask[:, :s_len] = root_signal_mask.to(device=dev, dtype=torch.bool)
    st_full, _ = build_causal_gate_mask(
        gate_mode, batch_size=1, seq_len=total_len, signal_token_mask=full_smask, prev_latched=None, device=dev
    )

    def _run_with_hooks(fn: Any) -> tuple[Any, dict[str, Any]]:
        trace: dict[str, Any] = {
            "active": True,
            "calls": [],
            "layer_calls": {},
            "layers": {},
            "pre_norm": [],
            "post_norm": [],
            "causal_masks": [],
        }
        handles: list[Any] = []
        try:
            def _bb_pre_hook(_mod: Any, _args: Any, kw: Mapping[str, Any]) -> None:
                if not trace["active"]:
                    return
                pos = kw.get("position_ids")
                am = kw.get("attention_mask")
                cp = kw.get("cache_position")
                trace["calls"].append(
                    {
                        "position_ids": pos.detach().cpu().clone() if torch.is_tensor(pos) else None,
                        "attention_mask_shape": tuple(am.shape) if torch.is_tensor(am) else None,
                        "attention_mask_sum": _safe_mask_sum(am),
                        "cache_position_present": cp is not None,
                        "cache_position": cp.detach().cpu().clone() if torch.is_tensor(cp) else None,
                    }
                )

            handles.append(text_backbone.register_forward_pre_hook(_bb_pre_hook, with_kwargs=True))

            if layers_mod is not None and len(layers_mod) > 0:
                for l_idx, l_mod in enumerate(layers_mod):
                    def _mk_lhook(li: int):
                        def _lhook(_mod: Any, _inp: Any, out: Any) -> None:
                            if not trace["active"]:
                                return
                            t = out[0] if isinstance(out, (tuple, list)) else out
                            if torch.is_tensor(t):
                                trace["layers"].setdefault(li, []).append(t.detach().float().cpu())
                        return _lhook
                    handles.append(l_mod.register_forward_hook(_mk_lhook(l_idx)))

                first_fa = min(full_attn_layers) if full_attn_layers else None
                hooked_pre_layers: set[int] = {0}
                if first_fa is not None and 0 <= first_fa < len(layers_mod):
                    hooked_pre_layers.add(first_fa)
                for pre_li in sorted(hooked_pre_layers):
                    def _mk_lpre(li: int):
                        def _lpre(_mod: Any, args: Any, kw: Mapping[str, Any]) -> None:
                            if not trace["active"]:
                                return
                            hs = kw.get("hidden_states", args[0] if args else None)
                            seq_l = int(hs.shape[1]) if torch.is_tensor(hs) and hs.ndim >= 2 else None
                            cp = kw.get("cache_position")
                            pos = kw.get("position_ids")
                            am = kw.get("attention_mask")
                            cm = kw.get("causal_mask", am)
                            trace["layer_calls"].setdefault(li, []).append(
                                {
                                    "layer_idx": int(li),
                                    "seq_len": seq_l,
                                    "cache_position": cp.detach().cpu().clone() if torch.is_tensor(cp) else None,
                                    "position_ids": pos.detach().cpu().clone() if torch.is_tensor(pos) else None,
                                    "attention_mask_shape": tuple(am.shape) if torch.is_tensor(am) else None,
                                    "attention_mask_sum": _safe_mask_sum(am),
                                    "has_causal_mask": bool(torch.is_tensor(cm)),
                                    "causal_mask_shape": tuple(cm.shape) if torch.is_tensor(cm) else None,
                                    "causal_mask_dtype": str(cm.dtype) if torch.is_tensor(cm) else None,
                                    "causal_mask_sum": float(cm.float().sum().item()) if (torch.is_tensor(cm) and (not cm.is_floating_point() or bool(torch.isfinite(cm).all().item()))) else None,
                                }
                            )
                            if (first_fa is not None and li == first_fa) or (first_fa is None and li == 0):
                                if torch.is_tensor(cm):
                                    trace["causal_masks"].append(
                                        {
                                            "shape": tuple(cm.shape),
                                            "dtype": str(cm.dtype),
                                            "sum": float(cm.float().sum().item()) if (not cm.is_floating_point() or bool(torch.isfinite(cm).all().item())) else None,
                                        }
                                    )
                        return _lpre
                    handles.append(layers_mod[pre_li].register_forward_pre_hook(_mk_lpre(pre_li), with_kwargs=True))

            if norm_mod is not None:
                def _nhook(_mod: Any, args: Any, out: Any) -> None:
                    if not trace["active"]:
                        return
                    if args and torch.is_tensor(args[0]):
                        trace["pre_norm"].append(args[0].detach().float().cpu())
                    if torch.is_tensor(out):
                        trace["post_norm"].append(out.detach().float().cpu())
                handles.append(norm_mod.register_forward_hook(_nhook))

            res = fn(trace)
        finally:
            for hd in handles:
                hd.remove()

        pos_list = [c["position_ids"] for c in trace["calls"] if c["position_ids"] is not None]
        pos_cat = torch.cat(pos_list, dim=1) if pos_list else None
        layer_cats = {li: torch.cat(ts, dim=1) for li, ts in trace["layers"].items() if ts}
        pre_norm_cat = torch.cat(trace["pre_norm"], dim=1) if trace["pre_norm"] else None
        post_norm_cat = torch.cat(trace["post_norm"], dim=1) if trace["post_norm"] else None
        return res, {
            "calls": trace["calls"],
            "layer_calls": trace["layer_calls"],
            "position_ids": pos_cat,
            "layers": layer_cats,
            "pre_norm": pre_norm_cat,
            "post_norm": post_norm_cat,
            "causal_masks": trace["causal_masks"],
        }

    def _exec_full(use_cache_flag: bool) -> tuple[dict[str, Any], dict[str, Any]]:
        def _fn(_tr: dict[str, Any]) -> dict[str, Any]:
            kw: dict[str, Any] = {"inputs_embeds": full_emb, "use_cache": bool(use_cache_flag)}
            if _module_accepts_kwarg(text_backbone, "attention_mask"):
                kw["attention_mask"] = torch.ones((1, total_len), dtype=torch.int64, device=dev)
            if _module_accepts_kwarg(text_backbone, "position_ids"):
                kw["position_ids"] = torch.arange(0, total_len, dtype=torch.int64, device=dev).unsqueeze(0)
            if use_cache_flag:
                fresh_c = _build_fresh_cache_for_backbone(text_backbone, text_config)
                if _module_accepts_kwarg(text_backbone, "cache"):
                    kw["cache"] = fresh_c
                elif _module_accepts_kwarg(text_backbone, "past_key_values"):
                    kw["past_key_values"] = fresh_c
            with torch.inference_mode(), modality_gate_context(st_full):
                out = text_backbone(**kw)
                h_out, c_out = _backbone_hidden_and_cache(out)
                logits_last = lm_head(h_out[:, -1:, :]).float()[0, 0, :].detach().cpu()
                logits_all = lm_head(h_out).float().detach().cpu()
            cache_snap = (
                extract_full_cache_snapshot(c_out, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end)
                if (use_cache_flag and c_out is not None)
                else None
            )
            return {
                "h_all": h_out.detach().float().cpu(),
                "logits_last": logits_last,
                "logits_all": logits_all,
                "cache_snap": cache_snap,
            }
        return _run_with_hooks(_fn)

    def _exec_seg_unforked() -> tuple[dict[str, Any], dict[str, Any]]:
        def _fn(_tr: dict[str, Any]) -> dict[str, Any]:
            sess = ConversationSignalSession(
                model_revision="p15_ladder_p3",
                adapter_revision="p15_ladder_p3",
                gate_mode=gate_mode,
                text_config=text_config,
                full_attn_layers=full_attn_layers,
                expected_num_layers=exp_num_layers,
            )
            h_s = sess.prefill_root(
                text_backbone,
                root_embeds,
                signal_token_mask=root_signal_mask,
                text_config=text_config,
                gate_mode_override=gate_mode,
                full_attn_layers=full_attn_layers,
                expected_num_layers=exp_num_layers,
            )
            h_p = sess.advance_continuation(text_backbone, suffix_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
            h_segs = [h_s, h_p]
            if has_lcp and lcp_embeds is not None:
                h_a = sess.advance_continuation(text_backbone, lcp_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
                h_segs.append(h_a)
            else:
                h_a = h_p
            h_all = torch.cat(h_segs, dim=1)
            with torch.inference_mode():
                logits_last = lm_head(h_a[:, -1:, :]).float()[0, 0, :].detach().cpu()
                logits_all = lm_head(h_all).float().detach().cpu()
            cache_snap = extract_full_cache_snapshot(
                sess.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            return {
                "h_all": h_all.detach().float().cpu(),
                "logits_last": logits_last,
                "logits_all": logits_all,
                "cache_snap": cache_snap,
                "meta": _extract_session_meta_snapshot(sess),
                "session": sess,
            }
        return _run_with_hooks(_fn)

    def _exec_seg_forked() -> tuple[dict[str, Any], dict[str, Any]]:
        def _fn(tr: dict[str, Any]) -> dict[str, Any]:
            root = ConversationSignalSession(
                model_revision="p15_ladder_p4",
                adapter_revision="p15_ladder_p4",
                gate_mode=gate_mode,
                text_config=text_config,
                full_attn_layers=full_attn_layers,
                expected_num_layers=exp_num_layers,
            )
            h_s = root.prefill_root(
                text_backbone,
                root_embeds,
                signal_token_mask=root_signal_mask,
                text_config=text_config,
                gate_mode_override=gate_mode,
                full_attn_layers=full_attn_layers,
                expected_num_layers=exp_num_layers,
            )
            pre_s_cache = extract_full_cache_snapshot(
                root.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            pre_s_meta = _extract_session_meta_snapshot(root)

            fork_p = root.fork(text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers)
            fork_c = root.fork(text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers)
            post_fp_cache = extract_full_cache_snapshot(
                fork_p.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            post_fc_cache = extract_full_cache_snapshot(
                fork_c.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            post_fp_meta = _extract_session_meta_snapshot(fork_p)
            post_fc_meta = _extract_session_meta_snapshot(fork_c)

            all_ptrs_s = (
                _collect_cache_ptrs_and_storages(root.past_key_values, full_attn_layers=full_attn_layers)
                + _collect_cache_ptrs_and_storages(fork_p.past_key_values, full_attn_layers=full_attn_layers)
                + _collect_cache_ptrs_and_storages(fork_c.past_key_values, full_attn_layers=full_attn_layers)
            )
            h_p = fork_p.advance_continuation(text_backbone, suffix_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
            pre_p_cache = extract_full_cache_snapshot(
                fork_p.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            pre_p_meta = _extract_session_meta_snapshot(fork_p)

            fork_a = fork_p.fork(text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers)
            post_fa_cache = extract_full_cache_snapshot(
                fork_a.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            post_fa_meta = _extract_session_meta_snapshot(fork_a)
            all_ptrs_p = (
                _collect_cache_ptrs_and_storages(fork_p.past_key_values, full_attn_layers=full_attn_layers)
                + _collect_cache_ptrs_and_storages(fork_a.past_key_values, full_attn_layers=full_attn_layers)
            )

            h_segs = [h_s, h_p]
            if has_lcp and lcp_embeds is not None:
                h_a = fork_a.advance_continuation(text_backbone, lcp_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
                h_segs.append(h_a)
            else:
                h_a = h_p

            # Sibling mutation with trace paused so sibling tokens do not pollute (4)'s trace
            tr["active"] = False
            _ = fork_c.advance_continuation(text_backbone, suffix_embeds[:, :1, :], signal_token_mask=None, gate_mode_override=gate_mode)
            tr["active"] = True

            after_s_cache = extract_full_cache_snapshot(
                root.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            after_s_meta = _extract_session_meta_snapshot(root)
            after_p_cache = extract_full_cache_snapshot(
                fork_p.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )
            after_p_meta = _extract_session_meta_snapshot(fork_p)

            h_all = torch.cat(h_segs, dim=1)
            with torch.inference_mode():
                logits_last = lm_head(h_a[:, -1:, :]).float()[0, 0, :].detach().cpu()
                logits_all = lm_head(h_all).float().detach().cpu()
            final_snap = extract_full_cache_snapshot(
                fork_a.past_key_values, full_attn_layers=full_attn_layers, sig_start=sig_start, sig_end=sig_end
            )

            data_ptrs = [p[0] for p in all_ptrs_s] + [p[0] for p in all_ptrs_p]
            stor_ptrs = [p[1] for p in all_ptrs_s] + [p[1] for p in all_ptrs_p]
            # Note: fork_p appears in both S-ptrs and P-ptrs (advancing fork_p may replace/grow KV tensor),
            # so test disjointness cleanly at S-clone time and P-clone time separately!
            ptrs_disjoint = (
                len([p[0] for p in all_ptrs_s]) == len({p[0] for p in all_ptrs_s})
                and len([p[0] for p in all_ptrs_p]) == len({p[0] for p in all_ptrs_p})
            )
            storages_disjoint = (
                len([p[1] for p in all_ptrs_s]) == len({p[1] for p in all_ptrs_s})
                and len([p[1] for p in all_ptrs_p]) == len({p[1] for p in all_ptrs_p})
            )
            cmp_fp = compare_full_cache_snapshots(pre_s_cache, post_fp_cache, sig_start=sig_start, sig_end=sig_end)
            cmp_fc = compare_full_cache_snapshots(pre_s_cache, post_fc_cache, sig_start=sig_start, sig_end=sig_end)
            cmp_fa = compare_full_cache_snapshots(pre_p_cache, post_fa_cache, sig_start=sig_start, sig_end=sig_end)
            cmp_root = compare_full_cache_snapshots(pre_s_cache, after_s_cache, sig_start=sig_start, sig_end=sig_end)
            cmp_fp_inv = compare_full_cache_snapshots(pre_p_cache, after_p_cache, sig_start=sig_start, sig_end=sig_end)
            pre_clone_eq_post_clone = bool(
                cmp_fp["full_cache_equal"]
                and cmp_fc["full_cache_equal"]
                and cmp_fa["full_cache_equal"]
                and _compare_session_meta(pre_s_meta, post_fp_meta)
                and _compare_session_meta(pre_s_meta, post_fc_meta)
                and _compare_session_meta(pre_p_meta, post_fa_meta)
            )
            root_invariant = bool(
                cmp_root["full_cache_equal"]
                and _compare_session_meta(pre_s_meta, after_s_meta)
            )
            fork_p_invariant = bool(
                cmp_fp_inv["full_cache_equal"]
                and _compare_session_meta(pre_p_meta, after_p_meta)
            )
            intermediate_req_ok = bool(
                cmp_fp.get("required_cache_fields_present", False)
                and cmp_fc.get("required_cache_fields_present", False)
                and cmp_fa.get("required_cache_fields_present", False)
                and cmp_root.get("required_cache_fields_present", False)
                and cmp_fp_inv.get("required_cache_fields_present", False)
            )
            intermediate_finite_ok = bool(
                cmp_fp.get("all_caches_finite", False)
                and cmp_fc.get("all_caches_finite", False)
                and cmp_fa.get("all_caches_finite", False)
                and cmp_root.get("all_caches_finite", False)
                and cmp_fp_inv.get("all_caches_finite", False)
            )
            return {
                "h_all": h_all.detach().float().cpu(),
                "logits_last": logits_last,
                "logits_all": logits_all,
                "cache_snap": final_snap,
                "meta": _extract_session_meta_snapshot(fork_a),
                "ptrs_disjoint": ptrs_disjoint and len(data_ptrs) > 0,
                "storages_disjoint": storages_disjoint and len(stor_ptrs) > 0,
                "pre_clone_eq_post_clone": pre_clone_eq_post_clone,
                "root_invariant": root_invariant,
                "fork_p_invariant": fork_p_invariant,
                "intermediate_req_ok": intermediate_req_ok,
                "intermediate_finite_ok": intermediate_finite_ok,
                "session": fork_a,
            }
        return _run_with_hooks(_fn)

    p1, t1 = _exec_full(False)
    p2, t2 = _exec_full(True)
    if order == "4_then_3":
        p4, t4 = _exec_seg_forked()
        p3, t3 = _exec_seg_unforked()
    else:
        p3, t3 = _exec_seg_unforked()
        p4, t4 = _exec_seg_forked()

    # Optional full LL check across (1), (2), (3), (4) from boundary P
    full_ll_margins: dict[int, float] = {}
    if ans_ids_0 is not None and ans_ids_1 is not None and embed_layer is not None and len(ans_ids_0) > 0 and len(ans_ids_1) > 0:
        def _score_ans_ll(ans_ids: Sequence[int]) -> dict[int, float]:
            a_list = [int(x) for x in ans_ids]
            tgt_t = torch.tensor(a_list, dtype=torch.long, device=dev)
            with torch.inference_mode():
                inp_e = embed_layer(torch.tensor(a_list[:-1], dtype=torch.long, device=dev).unsqueeze(0)).to(dtype=root_embeds.dtype) if len(a_list) > 1 else None
                base_emb = torch.cat([root_embeds, suffix_embeds] + ([inp_e] if inp_e is not None else []), dim=1)
                b_len = int(base_emb.shape[1])
                b_smask = torch.zeros((1, b_len), dtype=torch.bool, device=dev)
                b_smask[:, :s_len] = root_signal_mask.to(device=dev, dtype=torch.bool)
                st_b, _ = build_causal_gate_mask(gate_mode, batch_size=1, seq_len=b_len, signal_token_mask=b_smask, prev_latched=None, device=dev)
                ll_by_path: dict[int, float] = {}
                for pid_num, use_c in ((1, False), (2, True)):
                    kw_b: dict[str, Any] = {"inputs_embeds": base_emb, "use_cache": use_c}
                    if _module_accepts_kwarg(text_backbone, "attention_mask"):
                        kw_b["attention_mask"] = torch.ones((1, b_len), dtype=torch.int64, device=dev)
                    if _module_accepts_kwarg(text_backbone, "position_ids"):
                        kw_b["position_ids"] = torch.arange(0, b_len, dtype=torch.int64, device=dev).unsqueeze(0)
                    if use_c:
                        fc = _build_fresh_cache_for_backbone(text_backbone, text_config)
                        if _module_accepts_kwarg(text_backbone, "cache"):
                            kw_b["cache"] = fc
                        elif _module_accepts_kwarg(text_backbone, "past_key_values"):
                            kw_b["past_key_values"] = fc
                    with modality_gate_context(st_b):
                        hb, _ = _backbone_hidden_and_cache(text_backbone(**kw_b))
                    h_pred = hb[:, s_len + p_len - 1 : s_len + p_len - 1 + len(a_list), :]
                    lg = lm_head(h_pred).float().squeeze(0)
                    ll_by_path[pid_num] = -float(F.cross_entropy(lg, tgt_t, reduction="sum").item())

                # Path 3 (unforked)
                s3 = ConversationSignalSession(
                    model_revision="ll3", adapter_revision="ll3", gate_mode=gate_mode,
                    text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers,
                )
                s3.prefill_root(text_backbone, root_embeds, signal_token_mask=root_signal_mask, text_config=text_config, gate_mode_override=gate_mode, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers)
                hp3 = s3.advance_continuation(text_backbone, suffix_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
                if inp_e is not None:
                    ha3 = s3.advance_continuation(text_backbone, inp_e, signal_token_mask=None, gate_mode_override=gate_mode)
                    h_pred3 = torch.cat([hp3[:, -1:, :], ha3], dim=1)
                else:
                    h_pred3 = hp3[:, -1:, :]
                ll_by_path[3] = -float(F.cross_entropy(lm_head(h_pred3).float().squeeze(0), tgt_t, reduction="sum").item())

                # Path 4 (deep forked)
                s4 = ConversationSignalSession(
                    model_revision="ll4", adapter_revision="ll4", gate_mode=gate_mode,
                    text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers,
                )
                s4.prefill_root(text_backbone, root_embeds, signal_token_mask=root_signal_mask, text_config=text_config, gate_mode_override=gate_mode, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers)
                fp4 = s4.fork(text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers)
                hp4 = fp4.advance_continuation(text_backbone, suffix_embeds, signal_token_mask=None, gate_mode_override=gate_mode)
                fa4 = fp4.fork(text_config=text_config, full_attn_layers=full_attn_layers, expected_num_layers=exp_num_layers)
                if inp_e is not None:
                    ha4 = fa4.advance_continuation(text_backbone, inp_e, signal_token_mask=None, gate_mode_override=gate_mode)
                    h_pred4 = torch.cat([hp4[:, -1:, :], ha4], dim=1)
                else:
                    h_pred4 = hp4[:, -1:, :]
                ll_by_path[4] = -float(F.cross_entropy(lm_head(h_pred4).float().squeeze(0), tgt_t, reduction="sum").item())
                return ll_by_path

        ll0 = _score_ans_ll(ans_ids_0)
        ll1 = _score_ans_ll(ans_ids_1)
        for pid_num in (1, 2, 3, 4):
            full_ll_margins[pid_num] = float(ll0[pid_num] - ll1[pid_num])

    paths = {1: (p1, t1), 2: (p2, t2), 3: (p3, t3), 4: (p4, t4)}
    expected_pos = torch.arange(0, total_len, dtype=torch.int64).unsqueeze(0)
    expected_full_ranges = [(0, total_len)]
    expected_seg_ranges = [(0, s_len), (s_len, s_len + p_len)] + (
        [(s_len + p_len, total_len)] if has_lcp else []
    )
    trace_checks = {
        1: _verify_4way_trace_positions_and_masks(t1, expected_ranges=expected_full_ranges, total_len=total_len),
        2: _verify_4way_trace_positions_and_masks(t2, expected_ranges=expected_full_ranges, total_len=total_len),
        3: _verify_4way_trace_positions_and_masks(t3, expected_ranges=expected_seg_ranges, total_len=total_len),
        4: _verify_4way_trace_positions_and_masks(t4, expected_ranges=expected_seg_ranges, total_len=total_len),
    }
    resolved_pos_ok: dict[int, bool] = {}
    for pid_num, (_p, tr) in paths.items():
        pos_t = tr["position_ids"]
        bb_ok = True if pos_t is None else _normalize_1d_pos_matches(pos_t, expected_pos)
        resolved_pos_ok[pid_num] = bool(bb_ok and trace_checks[pid_num]["positions_ok"])
    pos_3_vs_4 = (
        True
        if (t3["position_ids"] is None and t4["position_ids"] is None)
        else (t3["position_ids"] is not None and t4["position_ids"] is not None and bool(torch.equal(t3["position_ids"], t4["position_ids"])))
    )
    if t3["layer_calls"] or t4["layer_calls"]:
        pos_3_vs_4 = bool(
            pos_3_vs_4
            and trace_checks[3]["layer_cache_position_observed"]
            and trace_checks[4]["layer_cache_position_observed"]
            and trace_checks[3]["layer_cache_position_exact"]
            and trace_checks[4]["layer_cache_position_exact"]
        )

    def _segment_of_pos(pos_idx: int | None) -> str | None:
        if pos_idx is None:
            return None
        if pos_idx < s_len:
            return "S"
        if pos_idx < s_len + p_len:
            return "P"
        return "A"

    def _compare_pair(i: int, j: int) -> dict[str, Any]:
        pi, ti = paths[i]
        pj, tj = paths[j]
        diff_h = (pi["h_all"] - pj["h_all"]).abs()
        h_max_all = float(diff_h.max().item())
        h_max_last = float(diff_h[:, -1, :].max().item())

        diff_l = (pi["logits_all"] - pj["logits_all"]).abs()
        l_max_all = float(diff_l.max().item())
        l_max_last = float((pi["logits_last"] - pj["logits_last"]).abs().max().item())

        if ti["pre_norm"] is not None and tj["pre_norm"] is not None:
            dn_pre = (ti["pre_norm"] - tj["pre_norm"]).abs()
            pre_rmsnorm_all = float(dn_pre.max().item())
            pre_rmsnorm_last = float(dn_pre[:, -1, :].max().item())
        else:
            pre_rmsnorm_all, pre_rmsnorm_last = h_max_all, h_max_last

        if ti["post_norm"] is not None and tj["post_norm"] is not None:
            post_rmsnorm_last = float((ti["post_norm"][:, -1, :] - tj["post_norm"][:, -1, :]).abs().max().item())
        else:
            post_rmsnorm_last = h_max_last

        first_layer_gt0 = None
        first_layer_gt1e3 = None
        first_layer_gt01 = None
        common_layers = sorted(set(ti["layers"].keys()) & set(tj["layers"].keys()))
        for li in common_layers:
            lmx = float((ti["layers"][li] - tj["layers"][li]).abs().max().item())
            if first_layer_gt0 is None and lmx > 0.0:
                first_layer_gt0 = int(li)
            if first_layer_gt1e3 is None and lmx > 1e-3:
                first_layer_gt1e3 = int(li)
            if first_layer_gt01 is None and lmx > 0.1:
                first_layer_gt01 = int(li)

        tok_max = diff_h.max(dim=2).values.squeeze(0)  # [T]
        div_tok = None
        for t_i in range(int(tok_max.numel())):
            if float(tok_max[t_i].item()) > 1e-6:
                div_tok = int(t_i)
                break
        if div_tok is None and h_max_all > 0.0:
            for t_i in range(int(tok_max.numel())):
                if float(tok_max[t_i].item()) > 0.0:
                    div_tok = int(t_i)
                    break

        top1_i = int(torch.argmax(pi["logits_last"]).item())
        top1_j = int(torch.argmax(pj["logits_last"]).item())
        flip_top1 = (top1_i != top1_j)
        margin_diff = 0.0
        flip_margin = False
        if tok_a is not None and tok_b is not None:
            mi = float((pi["logits_last"][int(tok_a)] - pi["logits_last"][int(tok_b)]).item())
            mj = float((pj["logits_last"][int(tok_a)] - pj["logits_last"][int(tok_b)]).item())
            margin_diff = abs(mi - mj)
            if int(tok_a) != int(tok_b):
                flip_margin = ((mi > 0.0) != (mj > 0.0))

        full_ll_diff = 0.0
        flip_ll = False
        if i in full_ll_margins and j in full_ll_margins:
            full_ll_diff = abs(full_ll_margins[i] - full_ll_margins[j])
            flip_ll = ((full_ll_margins[i] > 0.0) != (full_ll_margins[j] > 0.0))

        cache_cmp = None
        if pi["cache_snap"] is not None and pj["cache_snap"] is not None:
            cache_cmp = compare_full_cache_snapshots(pi["cache_snap"], pj["cache_snap"], sig_start=sig_start, sig_end=sig_end)
            if first_layer_gt0 is None and cache_cmp.get("first_diverging_cache_layer") is not None:
                first_layer_gt0 = int(cache_cmp["first_diverging_cache_layer"])

        return {
            "pair": f"({i},{j})",
            "hidden_max_abs_all_tokens": h_max_all,
            "hidden_max_abs_last_token": h_max_last,
            "pre_rmsnorm_max_abs_all_tokens": pre_rmsnorm_all,
            "pre_rmsnorm_max_abs_last_token": pre_rmsnorm_last,
            "post_rmsnorm_max_abs_last_token": post_rmsnorm_last,
            "logits_max_abs_all_tokens": l_max_all,
            "logits_max_abs_last_token": l_max_last,
            "first_diverging_layer_gt0": first_layer_gt0,
            "first_diverging_layer_gt1e3": first_layer_gt1e3,
            "first_diverging_layer_gt01": first_layer_gt01,
            "first_diverging_token_pos": div_tok,
            "first_diverging_segment": _segment_of_pos(div_tok),
            "margin_max_abs_diff": float(margin_diff),
            "full_ll_max_abs_diff": float(full_ll_diff),
            "top1_token_id_i": top1_i,
            "top1_token_id_j": top1_j,
            "decision_flip": bool(flip_top1 or flip_margin or flip_ll),
            "cache_comparison": cache_cmp,
        }

    def _path_outputs_finite(p_obj: Mapping[str, Any]) -> bool:
        return bool(
            torch.isfinite(p_obj["h_all"]).all().item()
            and torch.isfinite(p_obj["logits_all"]).all().item()
            and torch.isfinite(p_obj["logits_last"]).all().item()
        )

    def _agg_max(vals: Sequence[float]) -> float:
        out = 0.0
        for v in vals:
            vf = float(v)
            if not math.isfinite(vf):
                return float("nan") if math.isnan(vf) else float("inf")
            if vf > out:
                out = vf
        return out

    pair_comparisons = {f"{i}_vs_{j}": _compare_pair(i, j) for (i, j) in ((1, 2), (2, 3), (1, 3), (1, 4), (2, 4), (3, 4))}
    c34 = pair_comparisons["3_vs_4"]
    cache_34 = c34["cache_comparison"] or {
        "full_cache_equal": False,
        "required_cache_fields_present": False,
        "all_caches_finite": False,
    }
    meta_34_ok = _compare_session_meta(p3["meta"], p4["meta"])
    req_3, fin_3 = _cache_snapshot_integrity(p3.get("cache_snap"))
    req_4, fin_4 = _cache_snapshot_integrity(p4.get("cache_snap"))
    required_cache_fields_34 = bool(
        cache_34.get("required_cache_fields_present", False)
        and p4.get("intermediate_req_ok", False)
        and req_3
        and req_4
    )
    all_finite_34 = bool(
        _path_outputs_finite(p3)
        and _path_outputs_finite(p4)
        and cache_34.get("all_caches_finite", False)
        and p4.get("intermediate_finite_ok", False)
        and fin_3
        and fin_4
        and math.isfinite(float(c34["hidden_max_abs_all_tokens"]))
        and math.isfinite(float(c34["pre_rmsnorm_max_abs_all_tokens"]))
        and math.isfinite(float(c34["logits_max_abs_all_tokens"]))
        and math.isfinite(float(c34["margin_max_abs_diff"]))
        and math.isfinite(float(c34["full_ll_max_abs_diff"]))
    )
    cache_pos_observed_34 = bool(
        trace_checks[3]["cache_position_observed"]
        and trace_checks[4]["cache_position_observed"]
        and (
            not (t3["layer_calls"] or t4["layer_calls"])
            or (trace_checks[3]["layer_cache_position_observed"] and trace_checks[4]["layer_cache_position_observed"])
        )
    )
    layer_mask_and_offset_ok_34 = bool(
        trace_checks[3]["backbone_mask_ok"]
        and trace_checks[4]["backbone_mask_ok"]
        and trace_checks[3]["layer_mask_ok"]
        and trace_checks[4]["layer_mask_ok"]
        and trace_checks[3]["layer_cache_position_exact"]
        and trace_checks[4]["layer_cache_position_exact"]
        and trace_checks[3]["layer_pos_matches_cache_pos"]
        and trace_checks[4]["layer_pos_matches_cache_pos"]
        and trace_checks[3]["layer_signatures"] == trace_checks[4]["layer_signatures"]
    )
    same_seg_passed = bool(
        p4["ptrs_disjoint"]
        and p4["storages_disjoint"]
        and p4["root_invariant"]
        and p4["fork_p_invariant"]
        and p4["pre_clone_eq_post_clone"]
        and cache_34.get("full_cache_equal", False)
        and required_cache_fields_34
        and all_finite_34
        and meta_34_ok
        and pos_3_vs_4
        and resolved_pos_ok[3]
        and resolved_pos_ok[4]
        and cache_pos_observed_34
        and layer_mask_and_offset_ok_34
        and c34["hidden_max_abs_all_tokens"] <= 1e-5
        and c34["pre_rmsnorm_max_abs_all_tokens"] <= 1e-5
        and c34["logits_max_abs_all_tokens"] <= 1e-5
        and c34["margin_max_abs_diff"] <= 1e-5
        and c34["full_ll_max_abs_diff"] <= 1e-5
        and not c34["decision_flip"]
    )

    fvs_pairs = [pair_comparisons[k] for k in ("1_vs_2", "2_vs_3", "1_vs_3", "1_vs_4", "2_vs_4")]
    fvs_h_max = _agg_max([pc["hidden_max_abs_all_tokens"] for pc in fvs_pairs])
    fvs_pre_max = _agg_max([pc["pre_rmsnorm_max_abs_all_tokens"] for pc in fvs_pairs])
    fvs_l_max = _agg_max([pc["logits_max_abs_all_tokens"] for pc in fvs_pairs])
    fvs_m_max = _agg_max([pc["margin_max_abs_diff"] for pc in fvs_pairs])
    fvs_ll_max = _agg_max([pc["full_ll_max_abs_diff"] for pc in fvs_pairs])
    fvs_flips = sum(int(bool(pc["decision_flip"])) for pc in fvs_pairs)
    fvs_pos_match = all(resolved_pos_ok.values())
    _req_2, fin_2 = _cache_snapshot_integrity(p2.get("cache_snap"))
    fvs_all_finite = bool(
        _path_outputs_finite(p1)
        and _path_outputs_finite(p2)
        and _path_outputs_finite(p3)
        and _path_outputs_finite(p4)
        and fin_2
        and fin_3
        and fin_4
        and math.isfinite(fvs_h_max)
        and math.isfinite(fvs_l_max)
        and math.isfinite(fvs_m_max)
        and math.isfinite(fvs_ll_max)
    )
    fvs_passed = bool(
        fvs_all_finite
        and fvs_h_max <= 0.1
        and fvs_l_max <= 0.5
        and fvs_flips == 0
        and fvs_pos_match
    )
    causal_contract_scope = (
        "cross_path_equivalent"
        if (same_seg_passed and fvs_passed)
        else ("segmented_path_only" if same_seg_passed else "invalid")
    )

    # Clean heavy session objects before returning
    p3.pop("session", None)
    p4.pop("session", None)
    return {
        "case": case_name,
        "order": order,
        "lengths": {"S": s_len, "P": p_len, "A": a_len, "total": total_len},
        "ptrs_disjoint": bool(p4["ptrs_disjoint"]),
        "storages_disjoint": bool(p4["storages_disjoint"]),
        "root_invariant": bool(p4["root_invariant"]),
        "fork_p_invariant": bool(p4["fork_p_invariant"]),
        "pre_clone_eq_post_clone": bool(p4["pre_clone_eq_post_clone"]),
        "consumed_tokens_equal": bool(p3["meta"]["consumed_tokens"] == p4["meta"]["consumed_tokens"]),
        "latched_equal": bool(p3["meta"]["latched"] == p4["meta"]["latched"]),
        "resolved_positions_equal": bool(pos_3_vs_4 and resolved_pos_ok[3] and resolved_pos_ok[4]),
        "resolved_positions_match_full": bool(fvs_pos_match),
        "cache_position_observed": bool(cache_pos_observed_34),
        "layer_mask_and_offset_ok": bool(layer_mask_and_offset_ok_34),
        "required_cache_fields_present": bool(required_cache_fields_34),
        "all_finite": bool(all_finite_34),
        "fork_integrity_ok": bool(same_seg_passed),
        "full_segment_equivalence_ok": bool(fvs_passed),
        "causal_contract_scope": causal_contract_scope,
        "causal_mask_samples": {str(k): tr["causal_masks"][:2] for k, (_, tr) in paths.items() if tr["causal_masks"]},
        "pair_comparisons": pair_comparisons,
        "same_segment_fork_parity": {
            "passed": same_seg_passed,
            "full_cache_equal": bool(cache_34.get("full_cache_equal", False)),
            "required_cache_fields_present": bool(required_cache_fields_34),
            "all_finite": bool(all_finite_34),
            "cache_position_observed": bool(cache_pos_observed_34),
            "layer_mask_and_offset_ok": bool(layer_mask_and_offset_ok_34),
            "bitwise_equal": bool(all_finite_34 and c34["hidden_max_abs_all_tokens"] == 0.0 and c34["logits_max_abs_all_tokens"] == 0.0),
            "hidden_max_abs_diff": float(c34["hidden_max_abs_all_tokens"]),
            "pre_rmsnorm_max_abs_diff": float(c34["pre_rmsnorm_max_abs_all_tokens"]),
            "logits_max_abs_diff": float(c34["logits_max_abs_all_tokens"]),
            "margin_max_abs_diff": float(c34["margin_max_abs_diff"]),
            "full_ll_max_abs_diff": float(c34["full_ll_max_abs_diff"]),
            "decision_flips": int(bool(c34["decision_flip"])),
            "first_diverging_layer": c34["first_diverging_layer_gt0"],
            "first_diverging_token_pos": c34["first_diverging_token_pos"],
        },
        "full_vs_segmented_arithmetic": {
            "passed": fvs_passed,
            "all_finite": bool(fvs_all_finite),
            "hidden_max_abs_diff": float(fvs_h_max),
            "pre_rmsnorm_max_abs_diff": float(fvs_pre_max),
            "logits_max_abs_diff": float(fvs_l_max),
            "margin_max_abs_diff": float(fvs_m_max),
            "full_ll_max_abs_diff": float(fvs_ll_max),
            "decision_flips": int(fvs_flips),
            "resolved_positions_match": bool(fvs_pos_match),
        },
        "_p3_ref": (p3["h_all"], p3["logits_all"]),
        "_p4_ref": (p4["h_all"], p4["logits_all"]),
    }


def verify_4way_fork_parity_ladder(
    *,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    root_embeds: torch.Tensor,
    root_signal_mask: torch.Tensor,
    suffix_embeds: torch.Tensor,
    lcp_embeds: torch.Tensor | None = None,
    text_config: Any | None = None,
    gate_mode: GateMode = "frozen",
    tok_a: int | None = None,
    tok_b: int | None = None,
    ans_ids_0: Sequence[int] | None = None,
    ans_ids_1: Sequence[int] | None = None,
    embed_layer: nn.Module | None = None,
    matrix_cases: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Run the 4-way same-input fork parity ladder isolating same-segment fork vs full-vs-segmented."""
    default_lcp = (
        lcp_embeds
        if (lcp_embeds is not None and int(lcp_embeds.shape[1]) >= 2)
        else suffix_embeds[:, : min(2, int(suffix_embeds.shape[1])), :]
    )
    case_specs: dict[str, tuple[torch.Tensor, torch.Tensor | None]] = {
        "no_lcp": (suffix_embeds, None),
        "with_lcp_multi": (suffix_embeds, default_lcp),
        "single_tok_cont": (
            suffix_embeds[:, :1, :],
            (lcp_embeds[:, :1, :] if (lcp_embeds is not None and int(lcp_embeds.shape[1]) >= 1) else None),
        ),
        "multi_tok_cont": (suffix_embeds, lcp_embeds),
    }
    selected = list(matrix_cases) if matrix_cases is not None else ["no_lcp", "with_lcp_multi", "single_tok_cont", "multi_tok_cont"]

    case_results: list[dict[str, Any]] = []
    rep_refs: dict[str, tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]] = {}
    for c_name in selected:
        suf_c, lcp_c = case_specs[c_name]
        use_ll = (c_name == selected[-1])
        r_34 = _run_4way_single_case(
            case_name=c_name,
            text_backbone=text_backbone,
            lm_head=lm_head,
            root_embeds=root_embeds,
            root_signal_mask=root_signal_mask,
            suffix_embeds=suf_c,
            lcp_embeds=lcp_c,
            text_config=text_config,
            gate_mode=gate_mode,
            order="3_then_4",
            tok_a=tok_a,
            tok_b=tok_b,
            ans_ids_0=(ans_ids_0 if use_ll else None),
            ans_ids_1=(ans_ids_1 if use_ll else None),
            embed_layer=embed_layer,
        )
        p3_h, p3_l = r_34.pop("_p3_ref")
        p4_h, p4_l = r_34.pop("_p4_ref")
        rep_refs[c_name] = (p3_h, p3_l, p4_h, p4_l)
        case_results.append(r_34)

    # Swapped execution order (4)->(3) + repeatability (3a vs 3b, 4a vs 4b) on last selected case
    swap_c = selected[-1]
    suf_sw, lcp_sw = case_specs[swap_c]
    r_43 = _run_4way_single_case(
        case_name=f"{swap_c}_order_4_then_3",
        text_backbone=text_backbone,
        lm_head=lm_head,
        root_embeds=root_embeds,
        root_signal_mask=root_signal_mask,
        suffix_embeds=suf_sw,
        lcp_embeds=lcp_sw,
        text_config=text_config,
        gate_mode=gate_mode,
        order="4_then_3",
        tok_a=tok_a,
        tok_b=tok_b,
        ans_ids_0=ans_ids_0,
        ans_ids_1=ans_ids_1,
        embed_layer=embed_layer,
    )
    p3b_h, p3b_l = r_43.pop("_p3_ref")
    p4b_h, p4b_l = r_43.pop("_p4_ref")
    p3a_h, p3a_l, p4a_h, p4a_l = rep_refs[swap_c]
    case_results.append(r_43)

    def _agg_ladder_max(vals: Sequence[float]) -> float:
        out = 0.0
        for v in vals:
            vf = float(v)
            if not math.isfinite(vf):
                return float("nan") if math.isnan(vf) else float("inf")
            if vf > out:
                out = vf
        return out

    rep_3_h = float((p3a_h - p3b_h).abs().max().item())
    rep_3_l = float((p3a_l - p3b_l).abs().max().item())
    rep_4_h = float((p4a_h - p4b_h).abs().max().item())
    rep_4_l = float((p4a_l - p4b_l).abs().max().item())
    order_invariant_ok = bool(
        torch.isfinite(p3a_h).all().item()
        and torch.isfinite(p3b_h).all().item()
        and torch.isfinite(p4a_h).all().item()
        and torch.isfinite(p4b_h).all().item()
        and torch.isfinite(p3a_l).all().item()
        and torch.isfinite(p3b_l).all().item()
        and torch.isfinite(p4a_l).all().item()
        and torch.isfinite(p4b_l).all().item()
        and math.isfinite(rep_3_h)
        and math.isfinite(rep_3_l)
        and math.isfinite(rep_4_h)
        and math.isfinite(rep_4_l)
        and rep_3_h <= 1e-5
        and rep_3_l <= 1e-5
        and rep_4_h <= 1e-5
        and rep_4_l <= 1e-5
    )
    repeatability = {
        "repeat_3_hidden_max_abs": rep_3_h,
        "repeat_3_logits_max_abs": rep_3_l,
        "repeat_4_hidden_max_abs": rep_4_h,
        "repeat_4_logits_max_abs": rep_4_l,
        "order_invariant": order_invariant_ok,
    }

    same_seg_passed_all = bool(
        all(bool(r["same_segment_fork_parity"]["passed"]) for r in case_results)
        and order_invariant_ok
    )
    same_seg_all = {
        "passed": same_seg_passed_all,
        "ptrs_disjoint": all(bool(r["ptrs_disjoint"]) for r in case_results),
        "storages_disjoint": all(bool(r["storages_disjoint"]) for r in case_results),
        "root_invariant": all(bool(r["root_invariant"]) for r in case_results),
        "fork_p_invariant": all(bool(r["fork_p_invariant"]) for r in case_results),
        "pre_clone_eq_post_clone": all(bool(r["pre_clone_eq_post_clone"]) for r in case_results),
        "full_cache_equal": all(bool(r["same_segment_fork_parity"]["full_cache_equal"]) for r in case_results),
        "required_cache_fields_present": all(bool(r["required_cache_fields_present"]) for r in case_results),
        "all_finite": all(bool(r["all_finite"]) for r in case_results) and order_invariant_ok,
        "cache_position_observed": all(bool(r["cache_position_observed"]) for r in case_results),
        "layer_mask_and_offset_ok": all(bool(r["layer_mask_and_offset_ok"]) for r in case_results),
        "consumed_tokens_equal": all(bool(r["consumed_tokens_equal"]) for r in case_results),
        "latched_equal": all(bool(r["latched_equal"]) for r in case_results),
        "resolved_positions_equal": all(bool(r["resolved_positions_equal"]) for r in case_results),
        "order_invariant": order_invariant_ok,
        "bitwise_equal": all(bool(r["same_segment_fork_parity"]["bitwise_equal"]) for r in case_results) and rep_3_h == 0.0 and rep_4_h == 0.0,
        "hidden_max_abs_diff": _agg_ladder_max([float(r["same_segment_fork_parity"]["hidden_max_abs_diff"]) for r in case_results]),
        "pre_rmsnorm_max_abs_diff": _agg_ladder_max([float(r["same_segment_fork_parity"]["pre_rmsnorm_max_abs_diff"]) for r in case_results]),
        "logits_max_abs_diff": _agg_ladder_max([float(r["same_segment_fork_parity"]["logits_max_abs_diff"]) for r in case_results]),
        "margin_max_abs_diff": _agg_ladder_max([float(r["same_segment_fork_parity"]["margin_max_abs_diff"]) for r in case_results]),
        "full_ll_max_abs_diff": _agg_ladder_max([float(r["same_segment_fork_parity"]["full_ll_max_abs_diff"]) for r in case_results]),
        "decision_flips": sum(int(r["same_segment_fork_parity"]["decision_flips"]) for r in case_results),
    }

    fvs_all = {
        "passed": all(bool(r["full_vs_segmented_arithmetic"]["passed"]) for r in case_results),
        "all_finite": all(bool(r["full_vs_segmented_arithmetic"]["all_finite"]) for r in case_results),
        "hidden_max_abs_diff": _agg_ladder_max([float(r["full_vs_segmented_arithmetic"]["hidden_max_abs_diff"]) for r in case_results]),
        "pre_rmsnorm_max_abs_diff": _agg_ladder_max([float(r["full_vs_segmented_arithmetic"]["pre_rmsnorm_max_abs_diff"]) for r in case_results]),
        "logits_max_abs_diff": _agg_ladder_max([float(r["full_vs_segmented_arithmetic"]["logits_max_abs_diff"]) for r in case_results]),
        "margin_max_abs_diff": _agg_ladder_max([float(r["full_vs_segmented_arithmetic"]["margin_max_abs_diff"]) for r in case_results]),
        "full_ll_max_abs_diff": _agg_ladder_max([float(r["full_vs_segmented_arithmetic"]["full_ll_max_abs_diff"]) for r in case_results]),
        "decision_flips": sum(int(r["full_vs_segmented_arithmetic"]["decision_flips"]) for r in case_results),
        "resolved_positions_match": all(bool(r["full_vs_segmented_arithmetic"]["resolved_positions_match"]) for r in case_results),
    }

    overall_h_max = _agg_ladder_max([same_seg_all["hidden_max_abs_diff"], fvs_all["hidden_max_abs_diff"]])
    overall_l_max = _agg_ladder_max([same_seg_all["logits_max_abs_diff"], fvs_all["logits_max_abs_diff"]])
    overall_flips = same_seg_all["decision_flips"] + fvs_all["decision_flips"]
    fork_integrity_ok = bool(same_seg_all["passed"])
    full_segment_equivalence_ok = bool(fvs_all["passed"])
    causal_contract_scope = (
        "cross_path_equivalent"
        if (fork_integrity_ok and full_segment_equivalence_ok)
        else ("segmented_path_only" if fork_integrity_ok else "invalid")
    )

    return {
        "ptrs_disjoint": same_seg_all["ptrs_disjoint"],
        "storages_disjoint": same_seg_all["storages_disjoint"],
        "root_invariant": same_seg_all["root_invariant"],
        "fork_p_invariant": same_seg_all["fork_p_invariant"],
        "pre_clone_eq_post_clone": same_seg_all["pre_clone_eq_post_clone"],
        "required_cache_fields_present": same_seg_all["required_cache_fields_present"],
        "all_finite": same_seg_all["all_finite"],
        "cache_position_observed": same_seg_all["cache_position_observed"],
        "layer_mask_and_offset_ok": same_seg_all["layer_mask_and_offset_ok"],
        "consumed_tokens_equal": same_seg_all["consumed_tokens_equal"],
        "latched_equal": same_seg_all["latched_equal"],
        "resolved_positions_equal": same_seg_all["resolved_positions_equal"],
        "fork_integrity_ok": fork_integrity_ok,
        "full_segment_equivalence_ok": full_segment_equivalence_ok,
        "causal_contract_scope": causal_contract_scope,
        "hidden_max_abs_diff": overall_h_max,
        "logits_max_abs_diff": overall_l_max,
        "decision_flips": overall_flips,
        "same_segment_fork_parity": same_seg_all,
        "full_vs_segmented_arithmetic": fvs_all,
        "repeatability": repeatability,
        "cases": case_results,
    }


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
    """Verify deep-fork pointer/storage disjointness, root invariance, and 4-way S->P->A parity."""
    return verify_4way_fork_parity_ladder(
        text_backbone=text_backbone,
        lm_head=lm_head,
        root_embeds=root_embeds,
        root_signal_mask=root_signal_mask,
        suffix_embeds=suffix_embeds,
        lcp_embeds=lcp_embeds,
        text_config=text_config,
        gate_mode=gate_mode,
        matrix_cases=("multi_tok_cont",),
    )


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
    for sp_k, sp_v in out_feats.items():
        if not torch.isfinite(sp_v).all():
            raise ValueError(f"extract_boundary_state_features produced non-finite tensor in {sp_k!r}")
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
        if (not torch.isfinite(x_s).all()) or (not torch.isfinite(y_t).all()):
            raise ValueError(f"Non-finite feature/target tensor in fit_per_space_probe_directions ({space})")
        u_s = _fit_ridge_unit_direction(x_s, y_t, ridge_lambda_mult=ridge_lambda_mult)
        if not torch.isfinite(u_s).all():
            raise ValueError(f"Non-finite u_s in fit_per_space_probe_directions ({space})")
        denoms = (x_s @ u_s).abs().numpy()
        tau_s = max(1e-6, 0.1 * float(np.median(denoms)))

        u_by_b: dict[str, torch.Tensor] = {"S": u_s}
        for b in ("P", "A"):
            x_b = torch.stack(diffs_by_b[b], dim=0)
            if not torch.isfinite(x_b).all():
                raise ValueError(f"Non-finite boundary {b} features in fit_per_space_probe_directions ({space})")
            u_b = _fit_ridge_unit_direction(x_b, y_t, ridge_lambda_mult=ridge_lambda_mult)
            if not torch.isfinite(u_b).all():
                raise ValueError(f"Non-finite u_{b} in fit_per_space_probe_directions ({space})")
            u_by_b[b] = u_b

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
                denoms_abs: list[float] = []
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
                    if not math.isfinite(tdiff):
                        raise ValueError(f"Non-finite target_diff in evaluate_per_space_rt: {tdiff!r}")
                    sgn = 1.0 if tdiff >= 0.0 else -1.0
                    dz_s = (rec["states_m0"]["S"][space] - rec["states_m1"]["S"][space]) * sgn
                    if b == "S":
                        dz_t = dz_s
                    else:
                        dz_t = (rec["states_m0"][cond][b][space] - rec["states_m1"][cond][b][space]) * sgn
                    if (not torch.isfinite(dz_s).all()) or (not torch.isfinite(dz_t).all()):
                        raise ValueError(f"Non-finite state diff in evaluate_per_space_rt ({space}, {cond}, {b})")

                    denom = float(torch.dot(u_s, dz_s).item())
                    num = float(torch.dot(u_s, dz_t).item())
                    re_proj = float(torch.dot(u_b, dz_t).item())
                    if not (math.isfinite(denom) and math.isfinite(num) and math.isfinite(re_proj)):
                        raise ValueError(f"Non-finite projection in evaluate_per_space_rt ({space}, {cond}, {b})")
                    sign_ok_all.append(int(num > 0.0))

                    reread_sign_ok.append(int(re_proj > 0.0))
                    reread_projs.append(re_proj)
                    target_diffs.append(abs(tdiff))
                    denoms_abs.append(abs(denom))

                    norm_s = float(dz_s.norm().item())
                    norm_t = float(dz_t.norm().item())
                    orth_t = dz_t - num * u_s
                    orth_leak_ratios.append(float(orth_t.norm().item()) / max(norm_s, 1e-12))
                    norm_ratios.append(norm_t / max(norm_s, 1e-12))

                    if abs(denom) > tau_s:
                        r_vals.append(num / denom)
                    else:
                        near_zero_cnt += 1

                n_pairs_tot = len(sealed_pair_states)
                n_tot = max(1, n_pairs_tot)
                if len(r_vals) > 0:
                    r_arr = np.asarray(r_vals, dtype=np.float64)
                    r_med: float | None = float(np.median(r_arr))
                    r_iqr: float | None = float(np.percentile(r_arr, 75) - np.percentile(r_arr, 25))
                    r_mean: float | None = float(np.mean(r_arr))
                    r_pos: float | None = float(np.mean(r_arr > 0.0))
                else:
                    r_med, r_iqr, r_mean, r_pos = None, None, None, None

                pearson_r: float | None = None
                pearson_defined = False
                if len(reread_projs) < 2:
                    pearson_reason = "undefined_insufficient_pairs"
                else:
                    p_arr = np.asarray(reread_projs, dtype=np.float64)
                    t_arr = np.asarray(target_diffs, dtype=np.float64)
                    if (not np.all(np.isfinite(p_arr))) or (not np.all(np.isfinite(t_arr))):
                        raise ValueError("Non-finite projections or targets in Pearson calculation")
                    if float(np.std(t_arr)) <= 1e-12:
                        pearson_reason = "undefined_zero_variance_target_diff"
                    elif float(np.std(p_arr)) <= 1e-12:
                        pearson_reason = "undefined_zero_variance_reread_proj"
                    else:
                        r_val = float(np.corrcoef(p_arr, t_arr)[0, 1])
                        if math.isfinite(r_val):
                            pearson_r = r_val
                            pearson_defined = True
                            pearson_reason = "ok"
                        else:
                            pearson_reason = "undefined_non_finite_corrcoef"

                cond_res[b] = {
                    "n_pairs": n_pairs_tot,
                    "n_valid_denom": len(r_vals),
                    "valid_denom_coverage": (float(len(r_vals)) / float(n_pairs_tot)) if n_pairs_tot > 0 else 0.0,
                    "denom_near_zero_frac": (float(near_zero_cnt) / float(n_tot)) if n_pairs_tot > 0 else 0.0,
                    "denom_abs_median": float(np.median(denoms_abs)) if denoms_abs else None,
                    "denom_abs_min": float(np.min(denoms_abs)) if denoms_abs else None,
                    "denom_abs_max": float(np.max(denoms_abs)) if denoms_abs else None,
                    "R_t_median": r_med,
                    "R_t_iqr": r_iqr,
                    "R_t_mean": r_mean,
                    "R_t_pos_frac": r_pos,
                    "u_s_sign_acc": float(np.mean(sign_ok_all)) if sign_ok_all else 0.0,
                    "reread_sign_acc": float(np.mean(reread_sign_ok)) if reread_sign_ok else 0.0,
                    "reread_pearson_r": pearson_r,
                    "reread_pearson_defined": pearson_defined,
                    "reread_pearson_reason": pearson_reason,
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
    bpe_ws_sign_prefix = False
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
                    shared_tpl_slice = gold_json_0[start_0:c_div]
                    is_ws_only_prefix = bool(shared_tpl_slice != "" and shared_tpl_slice.strip() == "")
                    is_physical_first_div = True
                    bpe_cross_sign_merge = not is_ws_only_prefix
                    bpe_ws_sign_prefix = is_ws_only_prefix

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
    if (not torch.isfinite(z_a0).all()) or (not torch.isfinite(z_a1).all()):
        raise ValueError("Non-finite logits at boundary A in score_boundary_a_first_div_and_value_span")
    m_a = float((z_a0[tok_a] - z_a0[tok_b]).item())
    m_b = float((z_a1[tok_b] - z_a1[tok_a]).item())
    if not (math.isfinite(m_a) and math.isfinite(m_b)):
        raise ValueError(f"Non-finite boundary A margins: m_A={m_a!r}, m_B={m_b!r}")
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
        "bpe_whitespace_sign_prefix": bool(bpe_ws_sign_prefix),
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


def run_short_greedy_decode_with_info(
    *,
    session_p: ConversationSignalSession,
    h_p: torch.Tensor,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    tokenizer: Any,
    max_new_tokens: int = PHASE1_5_MAX_GREEDY_TOKENS,
    gate_mode: GateMode = "frozen",
) -> dict[str, Any]:
    """Run bounded short greedy decode from boundary P returning text, token_ids, num_tokens, stop_reason."""
    fk = session_p.fork(
        text_config=session_p.text_config,
        full_attn_layers=session_p.full_attn_layers,
        expected_num_layers=session_p.expected_num_layers,
    )
    eos_id = getattr(tokenizer, "eos_token_id", None)
    dev = h_p.device
    dtype = h_p.dtype
    gen_ids: list[int] = []
    stop_reason = "max_new_tokens"
    cur_h = h_p[:, -1:, :]
    with torch.inference_mode():
        for _ in range(int(max_new_tokens)):
            logits = lm_head(cur_h).float()[0, 0, :]
            next_id = int(torch.argmax(logits).item())
            if eos_id is not None and next_id == int(eos_id):
                stop_reason = "eos"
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
    txt = _decode_tokens(tokenizer, gen_ids, skip_special_tokens=True).strip()
    return {
        "text": txt,
        "token_ids": gen_ids,
        "num_tokens": len(gen_ids),
        "stop_reason": stop_reason,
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
    return str(
        run_short_greedy_decode_with_info(
            session_p=session_p,
            h_p=h_p,
            text_backbone=text_backbone,
            lm_head=lm_head,
            embed_layer=embed_layer,
            tokenizer=tokenizer,
            max_new_tokens=max_new_tokens,
            gate_mode=gate_mode,
        )["text"]
    )


def _compute_interval_iou(
    pred_spans: Sequence[tuple[int, int]],
    gold_spans: Sequence[tuple[int, int]],
) -> float:
    def _merge(ivs: Sequence[tuple[int, int]]) -> list[tuple[int, int]]:
        clean = sorted((int(a), int(b)) for a, b in ivs if int(b) > int(a))
        if not clean:
            return []
        merged = [clean[0]]
        for a, b in clean[1:]:
            pa, pb = merged[-1]
            if a <= pb:
                merged[-1] = (pa, max(pb, b))
            else:
                merged.append((a, b))
        return merged

    m_pred = _merge(pred_spans)
    m_gold = _merge(gold_spans)
    if not m_pred and not m_gold:
        return 1.0
    if not m_pred or not m_gold:
        return 0.0
    inter = 0
    for a, b in m_pred:
        for c, d in m_gold:
            ov = min(b, d) - max(a, c)
            if ov > 0:
                inter += ov
    len_p = sum(b - a for a, b in m_pred)
    len_g = sum(d - c for c, d in m_gold)
    union = len_p + len_g - inter
    return float(inter) / float(union) if union > 0 else 0.0


def _diagnostic_extract_json_fields(
    raw_text: str,
    *,
    target_slots: Sequence[str],
) -> dict[str, Any]:
    """Diagnostic-only extractor used ONLY when strict JSON schema validation fails.

    Never upgrades ``schema_valid``; cleanly isolates ``slot_keys_ok``, ``unit``, ``numeric_value``,
    and ``evidence_spans`` so schema syntax errors do not mask semantic capability.
    """
    txt = str(raw_text).strip()
    out: dict[str, Any] = {
        "slot_keys_ok": False,
        "unit": None,
        "numeric_value": None,
        "evidence_spans": [],
        "evidence_syntax_ok": False,
    }
    if not txt:
        return out

    def _try_loads(s: str) -> Any | None:
        try:
            return json.loads(s)
        except Exception:
            return None

    parsed_any: Any = _try_loads(txt)
    if parsed_any is None:
        l_b, r_b = txt.find("{"), txt.rfind("}")
        if l_b >= 0 and r_b > l_b:
            parsed_any = _try_loads(txt[l_b : r_b + 1])

    def _extract_ev_list(ev_raw: Any) -> tuple[list[list[int]], bool]:
        if not isinstance(ev_raw, list):
            return [], False
        spans: list[list[int]] = []
        for iv in ev_raw:
            if isinstance(iv, list) and len(iv) == 2:
                a, b = iv[0], iv[1]
                if not (
                    isinstance(a, int) and not isinstance(a, bool)
                    and isinstance(b, int) and not isinstance(b, bool)
                ):
                    return [], False
                spans.append([int(a), int(b)])
            elif isinstance(iv, Mapping) and "start_sample" in iv and "end_sample" in iv:
                a, b = iv["start_sample"], iv["end_sample"]
                if not (
                    isinstance(a, int) and not isinstance(a, bool)
                    and isinstance(b, int) and not isinstance(b, bool)
                ):
                    return [], False
                spans.append([int(a), int(b)])
            else:
                return [], False
        return spans, True

    def _pick_target_item(items_list: Sequence[Mapping[str, Any]]) -> Mapping[str, Any]:
        if len(target_slots) == 1:
            s0 = target_slots[0]
            for it in items_list:
                if it.get("slot") == s0 or s0 in it:
                    return it
        return items_list[0]

    def _extract_from_item(it: Mapping[str, Any]) -> tuple[Any, str | None]:
        unit = str(it["unit"]) if it.get("unit") is not None else None
        val = it.get("value")
        if val is None:
            for sl in target_slots:
                if sl in it:
                    cand = it[sl]
                    if isinstance(cand, Mapping):
                        val = cand.get("value")
                        if unit is None and cand.get("unit") is not None:
                            unit = str(cand["unit"])
                    else:
                        val = cand
                    break
        return val, unit

    if isinstance(parsed_any, Mapping):
        items = parsed_any.get("items")
        if isinstance(items, list) and items and all(isinstance(it, Mapping) for it in items):
            item_slots = [it.get("slot") for it in items]
            out["slot_keys_ok"] = bool(parsed_any.get("v") == 1 and item_slots == list(target_slots))
            it_sel = _pick_target_item(items)
            val_sel, unit_sel = _extract_from_item(it_sel)
            out["unit"] = unit_sel
            out["numeric_value"] = val_sel
        else:
            # Non-canonical slot-name-as-key dict (e.g. {"freq_offset": 470.7, "unit": "kHz"})
            out["slot_keys_ok"] = False
            for sl in target_slots:
                if sl in parsed_any:
                    cand = parsed_any[sl]
                    if isinstance(cand, Mapping):
                        out["numeric_value"] = cand.get("value")
                        out["unit"] = str(cand["unit"]) if cand.get("unit") is not None else out["unit"]
                    else:
                        out["numeric_value"] = cand
                    break
            if out["unit"] is None and parsed_any.get("unit") is not None:
                out["unit"] = str(parsed_any["unit"])
            if out["numeric_value"] is None and "value" in parsed_any:
                out["numeric_value"] = parsed_any.get("value")
        ev_sp, ev_syn_ok = _extract_ev_list(parsed_any.get("evidence"))
        out["evidence_spans"] = ev_sp
        out["evidence_syntax_ok"] = ev_syn_ok
        return out

    # Bracket-typo fallback (e.g. valid "items":[...] alongside malformed "evidence":[[0,6272)])
    m_v = re.search(r'"v"\s*:\s*(\d+)', txt)
    v_val = int(m_v.group(1)) if m_v else None
    dec = json.JSONDecoder()
    items_parsed_ok = False
    m_items_kw = re.search(r'"items"\s*:\s*\[', txt)
    if m_items_kw is not None:
        try:
            items_obj, end_idx = dec.raw_decode(txt, m_items_kw.end() - 1)
            rest_after = txt[end_idx:].lstrip()
            if (
                (not rest_after or rest_after[0] in (",", "}"))
                and isinstance(items_obj, list)
                and items_obj
                and all(isinstance(it, Mapping) for it in items_obj)
            ):
                item_slots = [it.get("slot") for it in items_obj]
                out["slot_keys_ok"] = bool(v_val == 1 and item_slots == list(target_slots))
                it_sel = _pick_target_item(items_obj)
                val_sel, unit_sel = _extract_from_item(it_sel)
                out["unit"] = unit_sel
                out["numeric_value"] = val_sel
                items_parsed_ok = True
        except Exception:
            pass

    m_ev_kw = re.search(r'"evidence"\s*:\s*\[', txt)
    if m_ev_kw is not None:
        try:
            ev_obj, end_idx = dec.raw_decode(txt, m_ev_kw.end() - 1)
            rest_after = txt[end_idx:].lstrip()
            if not rest_after or rest_after[0] in (",", "}"):
                ev_sp, ev_syn_ok = _extract_ev_list(ev_obj)
                out["evidence_spans"] = ev_sp
                out["evidence_syntax_ok"] = ev_syn_ok
        except Exception:
            pass

    if not items_parsed_ok:
        m_slot = re.search(r'"slot"\s*:\s*"([^"]+)"', txt)
        if m_slot is not None and list(target_slots) == [m_slot.group(1)] and v_val == 1:
            out["slot_keys_ok"] = True
        m_val = re.search(r'"value"\s*:\s*([-+]?\d+(?:\.\d+)?(?:[eE][-+]?\d+)?|"[^"]+")', txt)
        if m_val is not None:
            raw_v = m_val.group(1)
            if raw_v.startswith('"') and raw_v.endswith('"'):
                out["numeric_value"] = raw_v[1:-1]
            else:
                try:
                    out["numeric_value"] = float(raw_v)
                except Exception:
                    pass
        elif target_slots:
            m_kv = re.search(rf'"{re.escape(target_slots[0])}"\s*:\s*([-+]?\d+(?:\.\d+)?)', txt)
            if m_kv is not None:
                try:
                    out["numeric_value"] = float(m_kv.group(1))
                except Exception:
                    pass
        m_u = re.search(r'"unit"\s*:\s*"([^"]+)"', txt)
        if m_u is not None:
            out["unit"] = m_u.group(1)
    return out


def _evaluate_unit_and_value_independent(
    pred_val: Any,
    pred_unit: str | None,
    *,
    target: AtomicSlotTarget,
    abstained: bool = False,
) -> tuple[bool, bool, bool]:
    """Return (unit_ok, unit_exact_match, value_ok) independently."""
    t_unit = target.unit
    if t_unit is None:
        unit_ok = pred_unit is None or str(pred_unit).strip() == ""
        unit_exact = unit_ok
        p_scale: float | None = 1.0
        t_scale: float | None = 1.0
    else:
        t_low = str(t_unit).strip().lower()
        p_low = str(pred_unit).strip().lower() if pred_unit is not None else ""
        if t_low in FREQ_UNIT_SCALES_HZ:
            unit_ok = p_low in FREQ_UNIT_SCALES_HZ
            unit_exact = p_low == t_low
            p_scale = float(FREQ_UNIT_SCALES_HZ[p_low]) if unit_ok else None
            t_scale = float(FREQ_UNIT_SCALES_HZ[t_low])
        else:
            unit_ok = p_low == t_low
            unit_exact = unit_ok
            p_scale = 1.0 if unit_ok else None
            t_scale = 1.0

    if target.kind == "abstain":
        val_ok = bool(abstained or (isinstance(pred_val, str) and pred_val.strip().lower() in ("abstain", "none", "")))
        return unit_ok, unit_exact, val_ok
    if target.kind == "choice":
        val_ok = isinstance(pred_val, str) and pred_val.strip().upper() == str(target.value).strip().upper()
        return unit_ok, unit_exact, val_ok
    if target.kind == "count":
        if isinstance(pred_val, bool) or pred_val is None:
            return unit_ok, unit_exact, False
        try:
            val_ok = int(pred_val) == int(target.value) and float(pred_val) == float(int(pred_val))
        except Exception:
            val_ok = False
        return unit_ok, unit_exact, val_ok

    # Scalar
    if isinstance(pred_val, bool) or pred_val is None or p_scale is None or t_scale is None:
        return unit_ok, unit_exact, False
    try:
        p_num = float(pred_val)
        g_num = float(target.value)
    except Exception:
        return unit_ok, unit_exact, False
    if not (math.isfinite(p_num) and math.isfinite(g_num)):
        return unit_ok, unit_exact, False
    p_base = p_num * p_scale
    g_base = g_num * t_scale
    if target.require_sign:
        if (g_base > 0.0 and p_base <= 0.0) or (g_base < 0.0 and p_base >= 0.0):
            return unit_ok, unit_exact, False
    tol = float(target.tol_abs) if target.tol_abs is not None else 0.0
    val_ok = bool(abs(p_base - g_base) <= tol)
    return unit_ok, unit_exact, val_ok


def score_decoded_json_detailed(
    raw_text: str,
    *,
    required_slots: Sequence[str] = (),
    targets: Sequence[AtomicSlotTarget],
    gold_evidence: Sequence[tuple[int, int]] = (),
    window_total_samples: int,
    sample_rate_hz: float | None,
) -> dict[str, Any]:
    """Parse and strictly score raw JSON v1 output with independent 5-way component audit."""
    target_slots = tuple(t.slot for t in targets)
    res = score_structured_v1_example(
        raw_text,
        targets=targets,
        fs_hz=sample_rate_hz,
        window_total_samples=window_total_samples,
    )
    schema_valid = bool(res.get("parsed_ok", False))
    parse_error = res.get("parse_error")
    abstained = bool(res.get("abstained", False))
    slot_results = dict(res.get("slot_results", {}) or {})

    parsed_json: dict[str, Any] | None = None
    slot_keys_ok = False
    unit_val: str | None = None
    numeric_val: Any = None
    evidence_spans: list[list[int]] = []
    evidence_syntax_ok = False

    if schema_valid:
        try:
            parsed_json = parse_and_validate_json_v1(
                raw_text,
                target_slots,
                window_total_samples=window_total_samples,
            )
            items = parsed_json.get("items", [])
            item_slots = [it.get("slot") for it in items]
            slot_keys_ok = bool(item_slots == list(target_slots))
            if required_slots:
                slot_keys_ok = bool(slot_keys_ok and tuple(required_slots) == target_slots)
            if items:
                unit_raw = items[0].get("unit")
                unit_val = str(unit_raw) if unit_raw is not None else None
                numeric_val = items[0].get("value")
            for iv in parsed_json.get("evidence", []):
                if isinstance(iv, list) and len(iv) == 2:
                    evidence_spans.append([int(iv[0]), int(iv[1])])
                elif isinstance(iv, Mapping):
                    evidence_spans.append([int(iv["start_sample"]), int(iv["end_sample"])])
            evidence_syntax_ok = True
        except Exception as exc:
            schema_valid = False
            parse_error = str(exc)
            parsed_json = None
            slot_keys_ok = False

    if not schema_valid:
        diag = _diagnostic_extract_json_fields(raw_text, target_slots=target_slots)
        slot_keys_ok = bool(diag["slot_keys_ok"])
        if required_slots:
            slot_keys_ok = bool(slot_keys_ok and tuple(required_slots) == target_slots)
        unit_val = diag["unit"]
        numeric_val = diag["numeric_value"]
        evidence_spans = list(diag["evidence_spans"])
        evidence_syntax_ok = bool(diag["evidence_syntax_ok"])

    # Independent unit_ok, unit_exact_match, value_ok evaluation
    if len(targets) == 1:
        unit_ok, unit_exact_match, diag_val_ok = _evaluate_unit_and_value_independent(
            numeric_val,
            unit_val,
            target=targets[0],
            abstained=abstained,
        )
        value_ok = bool(res.get("correct", False)) if schema_valid else bool(diag_val_ok)
    elif len(targets) == 0:
        unit_ok, unit_exact_match, value_ok = True, True, True
    else:
        if schema_valid:
            unit_ok = True
            unit_exact_match = True
            for t in targets:
                it_match = next((it for it in (parsed_json or {}).get("items", []) if it.get("slot") == t.slot), None)
                u_v = str(it_match["unit"]) if (it_match and it_match.get("unit") is not None) else None
                v_v = it_match.get("value") if it_match else None
                u_ok_i, u_ex_i, _ = _evaluate_unit_and_value_independent(v_v, u_v, target=t, abstained=abstained)
                unit_ok = unit_ok and u_ok_i
                unit_exact_match = unit_exact_match and u_ex_i
            value_ok = bool(res.get("correct", False))
        else:
            unit_ok, unit_exact_match, value_ok = False, False, False

    pred_ev_tuples = [(int(s[0]), int(s[1])) for s in evidence_spans]
    gold_ev_tuples = [(int(a), int(b)) for a, b in gold_evidence]
    evidence_bounds_ok = bool(
        evidence_syntax_ok
        and all(0 <= int(a) < int(b) <= int(window_total_samples) for a, b in pred_ev_tuples)
    )
    evidence_nonempty = len(evidence_spans) > 0
    if gold_ev_tuples:
        evidence_exact_match = bool(evidence_bounds_ok and pred_ev_tuples == gold_ev_tuples)
        evidence_iou = _compute_interval_iou(pred_ev_tuples, gold_ev_tuples) if evidence_bounds_ok else 0.0
    else:
        evidence_exact_match = bool(evidence_bounds_ok and evidence_nonempty)
        evidence_iou = (1.0 if not pred_ev_tuples else 0.0) if evidence_bounds_ok else 0.0

    is_abstain_target = all(t.kind == "abstain" for t in targets)
    if abstained and is_abstain_target:
        evidence_ok = bool(evidence_bounds_ok and (set(pred_ev_tuples) == set(gold_ev_tuples) if gold_ev_tuples else True))
    else:
        evidence_ok = bool(
            evidence_bounds_ok
            and evidence_nonempty
            and (set(pred_ev_tuples) == set(gold_ev_tuples) if gold_ev_tuples else True)
        )

    correct = bool(schema_valid and slot_keys_ok and unit_ok and value_ok and evidence_ok)
    return {
        "raw_output": str(raw_text),
        "schema_valid": schema_valid,
        "slot_keys_ok": bool(slot_keys_ok),
        "required_slots_match": bool(slot_keys_ok),
        "unit_ok": bool(unit_ok),
        "unit_exact_match": bool(unit_exact_match),
        "value_ok": bool(value_ok),
        "value_correct": bool(value_ok),
        "evidence_ok": bool(evidence_ok),
        "gold_evidence_match": bool(evidence_ok),
        "parse_error": parse_error,
        "parsed_json": parsed_json,
        "unit": unit_val,
        "numeric_value": numeric_val,
        "evidence_spans": evidence_spans,
        "evidence_nonempty": evidence_nonempty,
        "evidence_bounds_ok": bool(evidence_bounds_ok),
        "evidence_exact_match": evidence_exact_match,
        "evidence_iou": float(evidence_iou),
        "abstained": abstained,
        "correct": correct,
        "slot_results": slot_results,
    }


def _score_decoded_json(
    raw_text: str,
    *,
    required_slots: Sequence[str] = (),
    targets: Sequence[AtomicSlotTarget],
    gold_evidence: Sequence[tuple[int, int]] = (),
    window_total_samples: int,
    sample_rate_hz: float | None,
) -> dict[str, Any]:
    det = score_decoded_json_detailed(
        raw_text,
        required_slots=required_slots,
        targets=targets,
        gold_evidence=gold_evidence,
        window_total_samples=window_total_samples,
        sample_rate_hz=sample_rate_hz,
    )
    return {
        "schema_valid": bool(det["schema_valid"]),
        "correct": bool(det["correct"]),
        "abstained": bool(det["abstained"]),
    }


def aggregate_oracle_3tier_metrics(records: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Aggregate 3-tier oracle metrics with strict constrained/posthoc/native metric separation."""
    oracle_recs = [r for r in records if ("oracle_m0" in r and "oracle_m1" in r)]
    if not oracle_recs:
        return {"n_pairs": 0}

    def _agg_subset(sub: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
        if not sub:
            return {"n_pairs": 0}
        m_items = [m for r in sub for m in (r["oracle_m0"], r["oracle_m1"])]
        t1a_pair = [int(bool(r["oracle_m0"]["tier1a"]["swap_consistent_correct"] and r["oracle_m1"]["tier1a"]["swap_consistent_correct"])) for r in sub]
        t1a_mem = [int(bool(m["tier1a"]["swap_consistent_correct"])) for m in m_items]
        t1b_fd_pair = [int(bool(r["oracle_m0"]["tier1b"]["first_div_correct"] and r["oracle_m1"]["tier1b"]["first_div_correct"])) for r in sub]
        t1b_ll_pair = [int(bool(r["oracle_m0"]["tier1b"]["full_ll_correct"] and r["oracle_m1"]["tier1b"]["full_ll_correct"])) for r in sub]
        t1b_mean_pair = [int(bool(r["oracle_m0"]["tier1b"].get("mean_ll_correct", False) and r["oracle_m1"]["tier1b"].get("mean_ll_correct", False))) for r in sub]
        t1b_signed_dual_pair = [
            int(
                bool(
                    r["oracle_m0"]["tier1b"].get("signed_dual_order_correct", False)
                    and r["oracle_m1"]["tier1b"].get("signed_dual_order_correct", False)
                )
            )
            for r in sub
        ]
        t1b_eq_len = [int(bool(m["tier1b"]["full_ll_correct"])) for m in m_items if bool(m["tier1b"]["equal_token_length"])]
        t1b_uneq_len = [int(bool(m["tier1b"]["full_ll_correct"])) for m in m_items if not bool(m["tier1b"]["equal_token_length"])]

        t2_c_pair = [int(bool(r["oracle_m0"]["tier2"]["clarity_C"]["swap_consistent_correct"] and r["oracle_m1"]["tier2"]["clarity_C"]["swap_consistent_correct"])) for r in sub]
        t2_f_pair = [int(bool(r["oracle_m0"]["tier2"]["clarity_F"]["swap_consistent_correct"] and r["oracle_m1"]["tier2"]["clarity_F"]["swap_consistent_correct"])) for r in sub]
        t2_c_mem = [int(bool(m["tier2"]["clarity_C"]["swap_consistent_correct"])) for m in m_items]
        t2_f_mem = [int(bool(m["tier2"]["clarity_F"]["swap_consistent_correct"])) for m in m_items]

        t3_pair = [int(bool(r["oracle_m0"]["tier3"]["correct"] and r["oracle_m1"]["tier3"]["correct"])) for r in sub]
        t3_mem = [int(bool(m["tier3"]["correct"])) for m in m_items]
        t3_schema = [int(bool(m["tier3"]["schema_valid"])) for m in m_items]
        t3_slot = [int(bool(m["tier3"].get("slot_keys_ok", m["tier3"].get("required_slots_match", False)))) for m in m_items]
        t3_unit = [int(bool(m["tier3"].get("unit_ok", False))) for m in m_items]
        t3_unit_ex = [int(bool(m["tier3"].get("unit_exact_match", False))) for m in m_items]
        t3_val = [int(bool(m["tier3"].get("value_ok", m["tier3"].get("value_correct", False)))) for m in m_items]
        t3_ev = [int(bool(m["tier3"].get("evidence_ok", m["tier3"].get("gold_evidence_match", False)))) for m in m_items]
        t3_trunc = [int(m["tier3"]["stop_reason"] == "max_new_tokens") for m in m_items]

        t1a_p_acc = float(np.mean(t1a_pair))
        t1a_m_acc = float(np.mean(t1a_mem))
        t1b_fd_acc = float(np.mean(t1b_fd_pair))
        t1b_ll_acc = float(np.mean(t1b_ll_pair))
        t1b_mean_acc = float(np.mean(t1b_mean_pair))
        t1b_sd_acc = float(np.mean(t1b_signed_dual_pair))
        t2_f_acc = float(np.mean(t2_f_pair))
        t2_c_acc = float(np.mean(t2_c_pair))
        t3_acc = float(np.mean(t3_pair))

        constrained_choice = {
            "metric_class": "constrained_choice",
            "tier1a_swap_consistent_pair_acc": t1a_p_acc,
            "tier1a_swap_consistent_member_acc": t1a_m_acc,
            "tier1b_first_div_pair_acc": t1b_fd_acc,
            "tier1b_full_ll_pair_acc": t1b_ll_acc,
            "tier1b_mean_ll_pair_acc": t1b_mean_acc,
            "tier1b_signed_dual_order_pair_acc": t1b_sd_acc,
            "tier1b_equal_len_member_acc": float(np.mean(t1b_eq_len)) if t1b_eq_len else None,
            "tier1b_unequal_len_member_acc": float(np.mean(t1b_uneq_len)) if t1b_uneq_len else None,
        }
        posthoc_deterministic = {
            "metric_class": "posthoc_deterministic_non_native",
            "tier2_clarity_C_pair_acc": t2_c_acc,
            "tier2_clarity_F_pair_acc": t2_f_acc,
            "tier2_clarity_C_member_acc": float(np.mean(t2_c_mem)),
            "tier2_clarity_F_member_acc": float(np.mean(t2_f_mem)),
            "tier3_diagnostic_value_ok_rate": float(np.mean(t3_val)),
        }
        native_free_gen = {
            "metric_class": "native_free_gen_strict_json_v1",
            "tier3_pair_both_correct_acc": t3_acc,
            "tier3_member_acc": float(np.mean(t3_mem)),
            "tier3_schema_valid_rate": float(np.mean(t3_schema)),
            "tier3_slot_keys_ok_rate": float(np.mean(t3_slot)),
            "tier3_unit_ok_rate": float(np.mean(t3_unit)),
            "tier3_unit_exact_match_rate": float(np.mean(t3_unit_ex)),
            "tier3_value_ok_rate": float(np.mean(t3_val)),
            "tier3_evidence_ok_rate": float(np.mean(t3_ev)),
            "tier3_max_new_tokens_trunc_rate": float(np.mean(t3_trunc)),
        }
        return {
            "n_pairs": len(sub),
            "n_members": len(m_items),
            "constrained_choice": constrained_choice,
            "posthoc_deterministic": posthoc_deterministic,
            "native_free_gen": native_free_gen,
            "tier1a_swap_consistent_pair_acc": t1a_p_acc,
            "tier1a_swap_consistent_member_acc": t1a_m_acc,
            "tier1b_first_div_pair_acc": t1b_fd_acc,
            "tier1b_full_ll_pair_acc": t1b_ll_acc,
            "tier1b_mean_ll_pair_acc": t1b_mean_acc,
            "tier1b_signed_dual_order_pair_acc": t1b_sd_acc,
            "tier1b_equal_len_member_acc": constrained_choice["tier1b_equal_len_member_acc"],
            "tier1b_unequal_len_member_acc": constrained_choice["tier1b_unequal_len_member_acc"],
            "tier2_clarity_C_pair_acc": t2_c_acc,
            "tier2_clarity_F_pair_acc": t2_f_acc,
            "tier2_clarity_C_member_acc": posthoc_deterministic["tier2_clarity_C_member_acc"],
            "tier2_clarity_F_member_acc": posthoc_deterministic["tier2_clarity_F_member_acc"],
            "tier3_pair_both_correct_acc": t3_acc,
            "tier3_member_acc": native_free_gen["tier3_member_acc"],
            "tier3_schema_valid_rate": native_free_gen["tier3_schema_valid_rate"],
            "tier3_slot_keys_ok_rate": native_free_gen["tier3_slot_keys_ok_rate"],
            "tier3_unit_ok_rate": native_free_gen["tier3_unit_ok_rate"],
            "tier3_unit_exact_match_rate": native_free_gen["tier3_unit_exact_match_rate"],
            "tier3_value_ok_rate": native_free_gen["tier3_value_ok_rate"],
            "tier3_value_correct_rate": native_free_gen["tier3_value_ok_rate"],
            "tier3_evidence_ok_rate": native_free_gen["tier3_evidence_ok_rate"],
            "tier3_evidence_match_rate": native_free_gen["tier3_evidence_ok_rate"],
            "tier3_max_new_tokens_trunc_rate": native_free_gen["tier3_max_new_tokens_trunc_rate"],
            "json_wrapper_drop": float(t2_f_acc - t3_acc),
            "prompt_clarity_delta": float(t2_c_acc - t2_f_acc),
        }

    same_sub = [r for r in oracle_recs if r.get("freq_pair_type") == "same_sign"]
    cross_sub = [r for r in oracle_recs if r.get("freq_pair_type") == "cross_sign"]

    eq_len_pairs = sum(int(bool(r["oracle_m0"]["tier1b"]["equal_token_length"])) for r in oracle_recs)
    signed_eq_len_pairs = sum(
        int(bool(r["oracle_m0"]["tier1b"].get("signed_equal_token_length", False) and r["oracle_m1"]["tier1b"].get("signed_equal_token_length", False)))
        for r in oracle_recs
    )
    bpe_merge_cnt = sum(int(bool(r["oracle_m0"]["tier1b"]["bpe_cross_sign_merge"] or r["oracle_m1"]["tier1b"]["bpe_cross_sign_merge"])) for r in oracle_recs)
    bpe_ws_prefix_cnt = sum(
        int(
            bool(
                r["oracle_m0"]["tier1b"].get("bpe_whitespace_sign_prefix", False)
                or r["oracle_m1"]["tier1b"].get("bpe_whitespace_sign_prefix", False)
            )
        )
        for r in oracle_recs
    )
    ambig_fd_cnt = sum(
        int(r["oracle_m0"]["tier1b"]["first_div_span_true"] == "ambiguous" or r["oracle_m1"]["tier1b"]["first_div_span_true"] == "ambiguous")
        for r in oracle_recs
    )
    sample_tokens = [
        {
            "pair_id": r.get("pair_id"),
            "freq_pair_type": r.get("freq_pair_type"),
            "equal_token_length": bool(r["oracle_m0"]["tier1b"]["equal_token_length"]),
            "signed_equal_token_length": bool(r["oracle_m0"]["tier1b"].get("signed_equal_token_length", False)),
            "bpe_cross_sign_merge": bool(r["oracle_m0"]["tier1b"]["bpe_cross_sign_merge"]),
            "token_0_repr": r["oracle_m0"]["tier1b"].get("first_div_token_true_repr"),
            "token_1_repr": r["oracle_m0"]["tier1b"].get("first_div_token_opp_repr"),
        }
        for r in oracle_recs[:6]
    ]

    ov = _agg_subset(oracle_recs)
    return {
        "n_pairs": len(oracle_recs),
        "constrained_choice": ov.get("constrained_choice", {}),
        "posthoc_deterministic": ov.get("posthoc_deterministic", {}),
        "native_free_gen": ov.get("native_free_gen", {}),
        "overall": ov,
        "subgroups": {
            "same_sign": _agg_subset(same_sub),
            "cross_sign": _agg_subset(cross_sub),
        },
        "bpe_disclosure": {
            "equal_token_length_pair_count": eq_len_pairs,
            "unequal_token_length_pair_count": len(oracle_recs) - eq_len_pairs,
            "signed_equal_token_length_pair_count": signed_eq_len_pairs,
            "bpe_cross_sign_merge_count": bpe_merge_cnt,
            "bpe_cross_sign_merge_rate": float(bpe_merge_cnt) / float(len(oracle_recs)),
            "bpe_whitespace_sign_prefix_count": bpe_ws_prefix_cnt,
            "ambiguous_first_div_count": ambig_fd_cnt,
            "sample_token_boundaries": sample_tokens,
        },
    }


def aggregate_donor_and_control_metrics(records: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """Aggregate donor_truth, stratified donor_repro, genuine pre/post unchanged-fact, and controls."""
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
    unch_still_correct = [
        int(bool(r.get("unchanged_still_correct_both", bool(r["unchanged_intact_both_correct"]) and bool(r["unchanged_after_swap_both_correct"]))))
        for r in records
    ]
    unch_still_identical = [
        int(bool(r.get("unchanged_still_identical_both", r["unchanged_after_swap_matches_intact"])))
        for r in records
    ]

    pre_correct_members = []
    for r in records:
        if "unchanged_pre_m0_correct" in r and bool(r["unchanged_pre_m0_correct"]):
            pre_correct_members.append(int(bool(r.get("unchanged_still_correct_m0", False))))
        if "unchanged_pre_m1_correct" in r and bool(r["unchanged_pre_m1_correct"]):
            pre_correct_members.append(int(bool(r.get("unchanged_still_correct_m1", False))))

    local_claims = [bool(r["local_update_claim"]) for r in records]
    reused_tf_cnt = sum(int(bool((r.get("anti_truth_donor_metrics") or {}).get("reused_intact_F", False))) for r in records)
    reused_gr_cnt = sum(int(bool(r.get("anti_truth_greedy_reused_intact_F", False))) for r in records)

    legacy_sym = [r["legacy_reused_symmetry_baseline"] for r in records if "legacy_reused_symmetry_baseline" in r]
    legacy_baseline = (
        {
            "n_pairs": len(legacy_sym),
            "dual_win_first_div_acc": float(np.mean([int(bool(x["dual_win_first_div"])) for x in legacy_sym])),
            "reused_intact_F": True,
        }
        if legacy_sym
        else None
    )

    noop_drifts = [float((r.get("noop_control") or {}).get("noop_max_abs_margin_drift", r["self_donor_max_drift"])) for r in records]
    same_truth_dw = [int(bool(r.get("same_truth_dual_win", False))) for r in records if "same_truth_dual_win" in r]
    oracle_3tier = aggregate_oracle_3tier_metrics(records)

    dt_m0 = [int(bool(r["anti_truth_donor_truth_m0_correct"])) for r in records if "anti_truth_donor_truth_m0_correct" in r]
    dt_m1 = [int(bool(r["anti_truth_donor_truth_m1_correct"])) for r in records if "anti_truth_donor_truth_m1_correct" in r]
    rep_m0 = [int(bool(r["anti_truth_donor_repro_m0"])) for r in records if "anti_truth_donor_repro_m0" in r]
    rep_m1 = [int(bool(r["anti_truth_donor_repro_m1"])) for r in records if "anti_truth_donor_repro_m1" in r]

    ta_pre_members = []
    ta_post_members = []
    ta_retained_given_pre = []
    for r in records:
        if "unchanged_text_pre_m0_correct" in r:
            p0 = bool(r["unchanged_text_pre_m0_correct"])
            q0 = bool(r.get("unchanged_text_post_m0_correct", False))
            ta_pre_members.append(int(p0))
            ta_post_members.append(int(q0))
            if p0:
                ta_retained_given_pre.append(int(q0))
        if "unchanged_text_pre_m1_correct" in r:
            p1 = bool(r["unchanged_text_pre_m1_correct"])
            q1 = bool(r.get("unchanged_text_post_m1_correct", False))
            ta_pre_members.append(int(p1))
            ta_post_members.append(int(q1))
            if p1:
                ta_retained_given_pre.append(int(q1))

    ta_ident = [int(bool(r["unchanged_text_still_identical_both"])) for r in records if "unchanged_text_still_identical_both" in r]
    ta_pre_n = len(ta_retained_given_pre)
    ta_ret_rate = (float(np.mean(ta_retained_given_pre)) if ta_retained_given_pre else None)
    dev_inv_baseline_ok = bool(ta_pre_n > 0 and ta_ret_rate is not None and ta_ret_rate >= 0.75)

    clip_dw = [int(bool(r["clipped_dual_win"])) for r in records if "clipped_dual_win" in r]
    nan_rej = [int(bool(r["nan_inf_waveform_rejected"])) for r in records if "nan_inf_waveform_rejected" in r]
    noise_dw = [int(bool(r["pure_noise_dual_win"])) for r in records if "pure_noise_dual_win" in r]
    wo_dw = [int(bool(r["wrong_order_dual_win"])) for r in records if "wrong_order_dual_win" in r]

    return {
        "n_pairs": n,
        "intact_both_correct_acc": float(np.mean(intact_ok)),
        "donor_truth_both_acc": float(np.mean(donor_truth_ok)),
        "donor_truth_m0_from_m1_acc": (float(np.mean(dt_m0)) if dt_m0 else None),
        "donor_truth_m1_from_m0_acc": (float(np.mean(dt_m1)) if dt_m1 else None),
        "recipient_residual_both_acc": float(np.mean(recip_res_ok)),
        "donor_repro_overall": float(np.mean(repro_all)),
        "donor_repro_m0_from_m1_rate": (float(np.mean(rep_m0)) if rep_m0 else None),
        "donor_repro_m1_from_m0_rate": (float(np.mean(rep_m1)) if rep_m1 else None),
        "donor_repro_when_donor_right_n": len(repro_when_right),
        "donor_repro_when_donor_right": float(np.mean(repro_when_right)) if repro_when_right else None,
        "donor_repro_when_donor_wrong_n": len(repro_when_wrong),
        "donor_repro_when_donor_wrong": float(np.mean(repro_when_wrong)) if repro_when_wrong else None,
        "unchanged_fact_intact_acc": float(np.mean(unch_intact)),
        "unchanged_fact_after_swap_acc": float(np.mean(unch_after_swap_ok)),
        "unchanged_fact_matches_intact_rate": float(np.mean(unch_same_text)),
        "unchanged_still_correct_both_acc": float(np.mean(unch_still_correct)),
        "unchanged_still_identical_both_rate": float(np.mean(unch_still_identical)),
        "unchanged_still_correct_given_pre_correct_n": len(pre_correct_members),
        "unchanged_still_correct_given_pre_correct": (float(np.mean(pre_correct_members)) if pre_correct_members else None),
        "unchanged_text_pre_member_acc": (float(np.mean(ta_pre_members)) if ta_pre_members else None),
        "unchanged_text_pre_correct_n": int(ta_pre_n),
        "unchanged_text_post_member_acc": (float(np.mean(ta_post_members)) if ta_post_members else None),
        "unchanged_text_still_correct_given_pre_correct": ta_ret_rate,
        "unchanged_text_still_identical_rate": (float(np.mean(ta_ident)) if ta_ident else None),
        "dev_invariant_baseline_ok": dev_inv_baseline_ok,
        "local_update_claim_all": bool(all(local_claims)),
        "self_donor_max_abs_margin_drift": float(max(float(r["self_donor_max_drift"]) for r in records)),
        "noop_max_abs_margin_drift": float(max(noop_drifts)),
        "same_truth_donor_mean_abs_margin_shift": float(np.mean([float(r["same_truth_abs_shift"]) for r in records])),
        "same_truth_donor_both_first_div_pos": (float(np.mean(same_truth_dw)) if same_truth_dw else None),
        "empty_signal_both_first_div_pos": float(np.mean([int(bool(r["empty_dual_win"])) for r in records])),
        "shuffled_signal_both_first_div_pos": float(np.mean([int(bool(r["shuffled_dual_win"])) for r in records])),
        "mismatched_meta_both_first_div_pos": float(np.mean([int(bool(r["mismatched_meta_dual_win"])) for r in records])),
        "clipped_both_first_div_pos": (float(np.mean(clip_dw)) if clip_dw else None),
        "nan_inf_rejected_rate": (float(np.mean(nan_rej)) if nan_rej else None),
        "pure_noise_both_first_div_pos": (float(np.mean(noise_dw)) if noise_dw else None),
        "wrong_order_both_first_div_pos": (float(np.mean(wo_dw)) if wo_dw else None),
        "text_only_oracle_both_correct_acc": float(np.mean([int(bool(r["text_only_oracle_both_correct"])) for r in records])),
        "oracle_3tier_summary": oracle_3tier,
        "genuine_reused_intact_F_count": int(reused_tf_cnt),
        "genuine_greedy_reused_count": int(reused_gr_cnt),
        "legacy_reused_intact_F_baseline": legacy_baseline,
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
    probe_train_split: str | None = None,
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

    eff_ptrain_split = (
        str(probe_train_split)
        if probe_train_split is not None
        else ("phase1_5_v2_probe_train" if str(sealed_panel.split).startswith("phase1_5_v2_") else "phase1_5_probe_train")
    )
    eff_fit_seed = PHASE1_5_V2_PROBE_FIT_SEED if eff_ptrain_split.startswith("phase1_5_v2_") else PHASE1_5_PROBE_FIT_SEED
    eff_boot_seed = PHASE1_5_V2_BOOTSTRAP_SEED if eff_ptrain_split.startswith("phase1_5_v2_") else PHASE1_5_BOOTSTRAP_SEED

    if ep == "amplitude_ordering":
        probe_train_panel = generate_phase1_5_amplitude_suite(eff_ptrain_split, num_pairs=n_ptrain)
    else:
        probe_train_panel = generate_phase1_5_frequency_suite(eff_ptrain_split, num_pairs=n_ptrain)

    # Strict zero-overlap guard between probe_train, dev, and sealed
    ptrain_exs = [_to_phase1_example(m) for p in probe_train_panel.pairs for m in (p.member_0, p.member_1)]
    dev_exs = [_to_phase1_example(m) for p in dev_panel.pairs for m in (p.member_0, p.member_1)]
    seal_exs = [_to_phase1_example(m) for p in sealed_panel.pairs for m in (p.member_0, p.member_1)]
    if {ex.parent_group_id for ex in ptrain_exs} & ({ex.parent_group_id for ex in dev_exs} | {ex.parent_group_id for ex in seal_exs}):
        raise RuntimeError(f"Parent group overlap detected between {eff_ptrain_split} and dev/sealed")
    if {ex.example_id for ex in ptrain_exs} & ({ex.example_id for ex in dev_exs} | {ex.example_id for ex in seal_exs}):
        raise RuntimeError(f"Example ID overlap detected between {eff_ptrain_split} and dev/sealed")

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

    # 1) Primary host-free P1 reader: CalibratedPhase1ShallowProbe trained on disjoint probe_train
    torch.manual_seed(eff_fit_seed)
    out_dim = _endpoint_out_dim(ep)
    base_init = CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=out_dim, coord_scale=1.0)
    shared_sd = {k: v.detach().cpu().clone() for k, v in base_init.state_dict().items()}

    calib_full = compute_train_only_coord_scale(
        base_init,
        tok_ptrain,
        cf_ptrain,
        vm_ptrain,
        calib_split_id=eff_ptrain_split,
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
        seed=eff_fit_seed,
    )

    tok_ptrain_meta = apply_probe_row_mask(tok_ptrain, "metadata_only")
    calib_meta = compute_train_only_coord_scale(
        base_init,
        tok_ptrain_meta,
        cf_ptrain,
        vm_ptrain,
        calib_split_id=f"{eff_ptrain_split}_metadata_only",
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
        seed=eff_fit_seed,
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

    pair_ok = [int(x) for x in eval_shallow["pair_outcomes"]]
    meta_ok = [int(x) for x in eval_meta["pair_outcomes"]]
    # Score waveform-swapped inputs against BOTH recipient targets (vulnerability) AND donor targets (donor truth)
    with torch.no_grad():
        shallow_dev = next(shallow_probe.parameters()).device
        sw_p0 = _decode_probe_predictions(ep, shallow_probe(tok_swap[0::2].to(shallow_dev), cf_swap[0::2].to(shallow_dev), vm_swap[0::2].to(shallow_dev)))
        sw_p1 = _decode_probe_predictions(ep, shallow_probe(tok_swap[1::2].to(shallow_dev), cf_swap[1::2].to(shallow_dev), vm_swap[1::2].to(shallow_dev)))
    swap_ok = [
        int(score_endpoint_prediction(ep, sw_p0[idx], p.member_0.target_value) and score_endpoint_prediction(ep, sw_p1[idx], p.member_1.target_value))
        for idx, p in enumerate(sealed_panel.pairs)
    ]
    swap_donor_truth_ok = [
        int(score_endpoint_prediction(ep, sw_p0[idx], p.member_1.target_value) and score_endpoint_prediction(ep, sw_p1[idx], p.member_0.target_value))
        for idx, p in enumerate(sealed_panel.pairs)
    ]

    strata = [p.stratum_id for p in sealed_panel.pairs]
    boot_p1 = stratified_paired_bootstrap(pair_ok, strata, n_boot=20_000, alpha=0.10, seed=eff_boot_seed)
    lead_meta_vals = [float(a - b) for a, b in zip(pair_ok, meta_ok)]
    lead_swap_vals = [float(a - b) for a, b in zip(pair_ok, swap_ok)]
    boot_lead_meta = stratified_paired_bootstrap(lead_meta_vals, strata, n_boot=20_000, alpha=0.10, seed=eff_boot_seed + 1)
    boot_lead_swap = stratified_paired_bootstrap(lead_swap_vals, strata, n_boot=20_000, alpha=0.10, seed=eff_boot_seed + 3)

    meta_acc = float(np.mean(meta_ok))
    swap_acc = float(np.mean(swap_ok))
    swap_donor_truth_acc = float(np.mean(swap_donor_truth_ok))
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

    # 2) Secondary diagnostic: Phase1LinearProbe dual ridge fit on same probe_train -> sealed_panel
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

    boot_lin = stratified_paired_bootstrap(lin_pair_ok, strata, n_boot=20_000, alpha=0.10, seed=eff_boot_seed + 4)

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
            "probe_train_split": eff_ptrain_split,
            "probe_train_pairs": int(n_ptrain),
            "probe_epochs": int(n_epochs),
            "shallow_trainable_params": int(shallow_tel["n_params"]),
            "calib_alpha": float(calib_full["alpha"]),
            "pair_acc": boot_p1["mean"],
            "lcb90": boot_p1["lcb90"],
            "meta_only_acc": meta_acc,
            "swap_acc": swap_acc,
            "waveform_swap_recipient_acc": swap_acc,
            "waveform_swap_donor_truth_acc": swap_donor_truth_acc,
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


def _oracle_member_value_strs(mem: Phase1_5Member) -> tuple[str, str]:
    if mem.endpoint == "amplitude_ordering":
        return ("A" if int(mem.target_value) > 0 else "B"), ""
    val_str = _format_canonical_scalar(float(mem.targets[0].value), mem.targets[0], fs_hz=mem.metadata.sample_rate_hz)
    u_str = f" {mem.unit}" if mem.unit else ""
    return val_str, u_str


def _parse_tier2_ab_choice(txt: str) -> tuple[str | None, bool]:
    s = str(txt).strip()
    if s in ("A", "B"):
        return s, True
    s_up = s.upper()
    for letter in ("A", "B"):
        if s_up == f"OPTION {letter}" or s_up.startswith(f"{letter}:") or s_up.startswith(f"OPTION {letter}:"):
            return letter, False
    return None, False


def _format_fixed_width_signed_candidate(mem: Phase1_5Member, *, min_int_digits: int = 5) -> str:
    """Format equal-width explicit +/- candidate string avoiding BPE length & sign bias."""
    if mem.endpoint == "amplitude_ordering":
        return "A (+1)" if int(mem.target_value) > 0 else "B (-1)"
    t = mem.targets[0]
    val = float(t.value)
    sgn = "+" if val >= 0.0 else "-"
    amag = abs(val)
    if mem.unit == "Hz":
        dec = 0
        int_digits = max(7, int(min_int_digits))
    elif mem.unit == "kHz":
        dec = 3
        int_digits = max(5, int(min_int_digits))
    else:
        dec = 4
        int_digits = max(5, int(min_int_digits))
    scale_10 = 10 ** dec
    scaled = int(round(amag * scale_10))
    int_part, frac_part = divmod(scaled, scale_10)
    if dec == 0:
        mag_str = f"{int_part:0{int_digits}d}"
    else:
        mag_str = f"{int_part:0{int_digits}d}.{frac_part:0{dec}d}"
    u_str = f" {mem.unit}" if mem.unit else ""
    return f"{sgn}{mag_str}{u_str}"


def _eval_oracle_member_all_tiers(
    *,
    mem: Phase1_5Member,
    opp: Phase1_5Member,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    tokenizer: Any,
    text_config: Any | None,
    device: torch.device,
    embed_dtype: torch.dtype,
    gate_mode: GateMode,
    max_greedy_tokens: int,
) -> dict[str, Any]:
    """Evaluate all 3 clean-bypass (signal_token_mask=None) oracle tiers on a single member (never short-circuited)."""
    full_attn, exp_layers = _infer_backbone_layer_layout(text_backbone, text_config)
    val_true, u_true = _oracle_member_value_strs(mem)
    val_opp, u_opp = _oracle_member_value_strs(opp)
    lbl_0, lbl_1 = "A", "B"
    ids_0_tok = _tokenize_ids(tokenizer, lbl_0)
    ids_1_tok = _tokenize_ids(tokenizer, lbl_1)
    if len(ids_0_tok) != 1 or len(ids_1_tok) != 1:
        lbl_0, lbl_1 = "1", "2"
        ids_0_tok = _tokenize_ids(tokenizer, lbl_0)
        ids_1_tok = _tokenize_ids(tokenizer, lbl_1)
    if len(ids_0_tok) != 1 or len(ids_1_tok) != 1:
        raise RuntimeError(f"Failed to resolve single-token forced-choice labels: {ids_0_tok}, {ids_1_tok}")
    id_lbl0, id_lbl1 = int(ids_0_tok[0]), int(ids_1_tok[0])

    def _prefill_clean(prompt_str: str) -> tuple[ConversationSignalSession, torch.Tensor, str]:
        c_str = format_qwen35_clean_prompt(tokenizer, prompt_str, enable_thinking=False)
        c_ids = torch.tensor(_tokenize_ids(tokenizer, c_str), dtype=torch.long, device=device).unsqueeze(0)
        with torch.inference_mode():
            c_emb = embed_layer(c_ids).to(dtype=embed_dtype)
        sess = ConversationSignalSession(
            model_revision="p15_oracle_clean",
            adapter_revision="p15_oracle_clean",
            gate_mode=gate_mode,
            text_config=text_config,
            full_attn_layers=full_attn,
            expected_num_layers=exp_layers,
        )
        h_out = sess.prefill_root(
            text_backbone,
            c_emb,
            signal_token_mask=None,
            text_config=text_config,
            gate_mode_override=gate_mode,
            full_attn_layers=full_attn,
            expected_num_layers=exp_layers,
        )
        return sess, h_out, c_str

    # --- Tier 1a: Strictly equal-token-length dual-order forced choice (no trailing-space bias, sign-aware) ---
    cand_true_1a = _format_fixed_width_signed_candidate(mem)
    cand_opp_1a = _format_fixed_width_signed_candidate(opp)
    p1a_fwd = (
        f"Given signed measurement {cand_true_1a} on [0,{mem.n_valid}), match BOTH the sign (+/-) and magnitude.\n"
        f"Option {lbl_0}: {cand_true_1a}\n"
        f"Option {lbl_1}: {cand_opp_1a}\n"
        f"Reply with ONLY '{lbl_0}' or '{lbl_1}'.\nAnswer:\n"
    )
    p1a_swp = (
        f"Given signed measurement {cand_true_1a} on [0,{mem.n_valid}), match BOTH the sign (+/-) and magnitude.\n"
        f"Option {lbl_0}: {cand_opp_1a}\n"
        f"Option {lbl_1}: {cand_true_1a}\n"
        f"Reply with ONLY '{lbl_0}' or '{lbl_1}'.\nAnswer:\n"
    )
    s1a_f, h1a_f, c1a_f = _prefill_clean(p1a_fwd)
    s1a_s, h1a_s, c1a_s = _prefill_clean(p1a_swp)
    base_f_ids = _tokenize_ids(tokenizer, c1a_f)
    base_s_ids = _tokenize_ids(tokenizer, c1a_s)
    fwd_a_ids = _tokenize_ids(tokenizer, c1a_f + lbl_0)
    fwd_b_ids = _tokenize_ids(tokenizer, c1a_f + lbl_1)
    swp_a_ids = _tokenize_ids(tokenizer, c1a_s + lbl_0)
    swp_b_ids = _tokenize_ids(tokenizer, c1a_s + lbl_1)
    t1a_eq_tok_len = bool(
        len(ids_0_tok) == 1
        and len(ids_1_tok) == 1
        and len(fwd_a_ids) == len(base_f_ids) + 1
        and len(fwd_b_ids) == len(base_f_ids) + 1
        and len(swp_a_ids) == len(base_s_ids) + 1
        and len(swp_b_ids) == len(base_s_ids) + 1
    )
    with torch.inference_mode():
        lp_f = F.log_softmax(lm_head(h1a_f[:, -1:, :]).float()[0, 0, :], dim=-1)
        lp_s = F.log_softmax(lm_head(h1a_s[:, -1:, :]).float()[0, 0, :], dim=-1)
        margin_fwd = float((lp_f[id_lbl0] - lp_f[id_lbl1]).item())
        margin_swp = float((lp_s[id_lbl1] - lp_s[id_lbl0]).item())
    tier1a = {
        "labels": [lbl_0, lbl_1],
        "equal_token_length": t1a_eq_tok_len,
        "margin_fwd": margin_fwd,
        "margin_swp": margin_swp,
        "order_averaged_margin": 0.5 * (margin_fwd + margin_swp),
        "swap_consistent_correct": bool(margin_fwd > 0.0 and margin_swp > 0.0),
    }
    del s1a_f, h1a_f, s1a_s, h1a_s

    # --- Tier 1b: Canonical JSON teacher-forced LL + BPE boundary audit + equal-len dual-order signed forced choice ---
    s1b, h1b, _ = _prefill_clean(mem.text_only_oracle_prompt)
    sp_true = map_answer_tokens_to_4spans(tokenizer, mem.gold_json, include_eos=True)
    sp_opp = map_answer_tokens_to_4spans(tokenizer, opp.gold_json, include_eos=True)
    ids_true: list[int] = sp_true["token_ids"]
    ids_opp: list[int] = sp_opp["token_ids"]
    spans_true: list[str] = sp_true["span_labels"]
    spans_opp: list[str] = sp_opp["span_labels"]
    offs_true: list[tuple[int, int]] = sp_true["offsets"]
    offs_opp: list[tuple[int, int]] = sp_opp["offsets"]
    lcp = 0
    lim = min(len(ids_true), len(ids_opp))
    while lcp < lim and ids_true[lcp] == ids_opp[lcp]:
        lcp += 1
    if lcp >= len(ids_true) or lcp >= len(ids_opp):
        raise ValueError("Oracle twin gold JSONs have strict prefix relation")

    fd_span_true = spans_true[lcp]
    fd_span_opp = spans_opp[lcp]
    bpe_merge = False
    bpe_ws_sign_prefix = False
    if fd_span_true not in ("physical_value", "ambiguous") or fd_span_opp not in ("physical_value", "ambiguous"):
        if lcp < len(offs_true) and lcp < len(offs_opp) and offs_true[lcp][0] == offs_opp[lcp][0]:
            st0 = int(offs_true[lcp][0])
            c_lim = min(len(mem.gold_json), len(opp.gold_json))
            c_div = 0
            while c_div < c_lim and mem.gold_json[c_div] == opp.gold_json[c_div]:
                c_div += 1
            if c_div < c_lim and c_div > st0 and mem.gold_json[:c_div] == opp.gold_json[:c_div]:
                cs0 = partition_gold_json_char_spans(mem.gold_json)
                cs1 = partition_gold_json_char_spans(opp.gold_json)
                if (
                    all(cs0[ci] == "template" and cs1[ci] == "template" for ci in range(st0, c_div))
                    and cs0[c_div] == "physical_value"
                    and cs1[c_div] == "physical_value"
                ):
                    shared_tpl_slice = mem.gold_json[st0:c_div]
                    is_ws_only_prefix = bool(shared_tpl_slice != "" and shared_tpl_slice.strip() == "")
                    bpe_merge = not is_ws_only_prefix
                    bpe_ws_sign_prefix = is_ws_only_prefix

    with torch.inference_mode():
        def _score_clean_ans_ll(sess_root: ConversationSignalSession, h_root: torch.Tensor, ans_ids: list[int]) -> tuple[float, torch.Tensor]:
            fk = sess_root.fork(text_config=text_config, full_attn_layers=full_attn, expected_num_layers=exp_layers)
            if len(ans_ids) > 1:
                inp_e = embed_layer(torch.tensor(ans_ids[:-1], dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)
                h_rest = fk.advance_continuation(text_backbone, inp_e, signal_token_mask=None, gate_mode_override=gate_mode)
                h_all = torch.cat([h_root[:, -1:, :], h_rest], dim=1)
            else:
                h_all = h_root[:, -1:, :]
            ce_d = compute_4span_ce_breakdown(lm_head, h_all, ans_ids, ["template"] * len(ans_ids), chunk_size=32)
            idx_p = min(lcp, int(h_all.shape[1]) - 1)
            lp_lcp = F.log_softmax(lm_head(h_all[:, idx_p : idx_p + 1, :]).float()[0, 0, :], dim=-1)
            return -float(ce_d["total_ce_sum"]), lp_lcp

        ll_true, lp_lcp = _score_clean_ans_ll(s1b, h1b, ids_true)
        ll_opp, _ = _score_clean_ans_ll(s1b, h1b, ids_opp)
        fd_margin = float((lp_lcp[int(ids_true[lcp])] - lp_lcp[int(ids_opp[lcp])]).item())

        # Fixed-width signed equal-length dual-order candidate LL (Option 1/2 swapped)
        s_true_cand = f"{lbl_0}: {cand_true_1a}"
        s_opp_cand = f"{lbl_0}: {cand_opp_1a}"
        s_true_swp = f"{lbl_1}: {cand_true_1a}"
        s_opp_swp = f"{lbl_1}: {cand_opp_1a}"
        ids_sc_t_f = _tokenize_ids(tokenizer, s_true_cand)
        ids_sc_o_f = _tokenize_ids(tokenizer, s_opp_cand)
        ids_sc_t_s = _tokenize_ids(tokenizer, s_true_swp)
        ids_sc_o_s = _tokenize_ids(tokenizer, s_opp_swp)
        p1b_sc_fwd = (
            f"Given signed measurement {cand_true_1a} on [0,{mem.n_valid}), echo the matching candidate line verbatim.\n"
            f"{lbl_0}: {cand_true_1a}\n{lbl_1}: {cand_opp_1a}\nChoice:\n"
        )
        p1b_sc_swp = (
            f"Given signed measurement {cand_true_1a} on [0,{mem.n_valid}), echo the matching candidate line verbatim.\n"
            f"{lbl_0}: {cand_opp_1a}\n{lbl_1}: {cand_true_1a}\nChoice:\n"
        )
        sb_f, hb_f, _ = _prefill_clean(p1b_sc_fwd)
        sb_s, hb_s, _ = _prefill_clean(p1b_sc_swp)
        ll_sc_tf, _ = _score_clean_ans_ll(sb_f, hb_f, ids_sc_t_f)
        ll_sc_of, _ = _score_clean_ans_ll(sb_f, hb_f, ids_sc_o_f)
        ll_sc_ts, _ = _score_clean_ans_ll(sb_s, hb_s, ids_sc_t_s)
        ll_sc_os, _ = _score_clean_ans_ll(sb_s, hb_s, ids_sc_o_s)
        del sb_f, hb_f, sb_s, hb_s

    signed_eq_tok_len = bool(len(ids_sc_t_f) == len(ids_sc_o_f) and len(ids_sc_t_s) == len(ids_sc_o_s))
    signed_m_fwd = float(ll_sc_tf - ll_sc_of)
    signed_m_swp = float(ll_sc_ts - ll_sc_os)
    full_ll_margin = float(ll_true - ll_opp)
    mean_ll_margin = float((ll_true / max(1, len(ids_true))) - (ll_opp / max(1, len(ids_opp))))
    tier1b = {
        "len_true_toks": len(ids_true),
        "len_opp_toks": len(ids_opp),
        "equal_token_length": bool(len(ids_true) == len(ids_opp)),
        "within_1_tok_answer_span_parity": bool(abs(len(ids_true) - len(ids_opp)) <= 1),
        "signed_len_true_toks": len(ids_sc_t_f),
        "signed_len_opp_toks": len(ids_sc_o_f),
        "signed_equal_token_length": signed_eq_tok_len,
        "signed_margin_fwd": signed_m_fwd,
        "signed_margin_swp": signed_m_swp,
        "signed_dual_order_correct": bool(signed_m_fwd > 0.0 and signed_m_swp > 0.0),
        "first_div_lcp": int(lcp),
        "first_div_span_true": fd_span_true,
        "first_div_span_opp": fd_span_opp,
        "bpe_cross_sign_merge": bool(bpe_merge),
        "bpe_whitespace_sign_prefix": bool(bpe_ws_sign_prefix),
        "first_div_token_true_repr": _sanitize_text_full(_decode_tokens(tokenizer, [ids_true[lcp]]), preserve_json_escapes=False),
        "first_div_token_opp_repr": _sanitize_text_full(_decode_tokens(tokenizer, [ids_opp[lcp]]), preserve_json_escapes=False),
        "first_div_margin": fd_margin,
        "first_div_correct": bool(fd_margin > 0.0),
        "ll_true": float(ll_true),
        "ll_opp": float(ll_opp),
        "full_ll_margin": full_ll_margin,
        "full_ll_correct": bool(full_ll_margin > 0.0),
        "mean_ll_margin": mean_ll_margin,
        "mean_ll_correct": bool(mean_ll_margin > 0.0),
    }

    # --- Tier 2: Minimal fixed-format swapped choice (clarity_C vs clarity_F, non-native post-hoc extracted) ---
    tier2_max_new = min(16, max(4, int(max_greedy_tokens)))
    tier2: dict[str, Any] = {}
    cand_true_disp = cand_true_1a
    cand_opp_disp = cand_opp_1a
    for var_name, fmt_fn in (
        (
            "clarity_C",
            lambda ca, cb: (
                f"Given signed measured value {cand_true_disp} on [0,{mem.n_valid}), which option matches BOTH sign and magnitude?\n"
                f"A: {ca}\nB: {cb}\nReply with ONLY 'A' or 'B'.\nAnswer:\n"
            ),
        ),
        (
            "clarity_F",
            lambda ca, cb: (
                f"Confirm the signed measurement on [0,{mem.n_valid}) given reference observation {cand_true_disp}.\n"
                f"Option A: {ca}\nOption B: {cb}\nReturn only a single letter ('A' or 'B', no JSON, no explanation).\nAnswer:\n"
            ),
        ),
    ):
        s2_f, h2_f, _ = _prefill_clean(fmt_fn(cand_true_disp, cand_opp_disp))
        d2_f = run_short_greedy_decode_with_info(
            session_p=s2_f, h_p=h2_f, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=tier2_max_new, gate_mode=gate_mode,
        )
        ch_f, strict_f = _parse_tier2_ab_choice(d2_f["text"])
        s2_s, h2_s, _ = _prefill_clean(fmt_fn(cand_opp_disp, cand_true_disp))
        d2_s = run_short_greedy_decode_with_info(
            session_p=s2_s, h_p=h2_s, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=tier2_max_new, gate_mode=gate_mode,
        )
        ch_s, strict_s = _parse_tier2_ab_choice(d2_s["text"])
        fwd_ok = (ch_f == "A")
        swp_ok = (ch_s == "B")
        tier2[var_name] = {
            "raw_output_fwd": d2_f["text"][:80],
            "raw_output_swp": d2_s["text"][:80],
            "stop_reason_fwd": d2_f["stop_reason"],
            "stop_reason_swp": d2_s["stop_reason"],
            "parsed_choice_fwd": ch_f,
            "parsed_choice_swp": ch_s,
            "strict_single_letter_ok": bool(strict_f and strict_s),
            "fwd_correct": fwd_ok,
            "swp_correct": swp_ok,
            "swap_consistent_correct": bool(fwd_ok and swp_ok),
        }
        del s2_f, h2_f, s2_s, h2_s

    # --- Tier 3: Native structured free generation (JSON v1) with full 5-way independent audit ---
    dec3 = run_short_greedy_decode_with_info(
        session_p=s1b, h_p=h1b, text_backbone=text_backbone, lm_head=lm_head,
        embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
    )
    det3 = score_decoded_json_detailed(
        dec3["text"],
        required_slots=mem.required_slots,
        targets=mem.targets,
        gold_evidence=mem.gold_evidence,
        window_total_samples=PAGE_SAMPLES,
        sample_rate_hz=mem.metadata.sample_rate_hz,
    )
    tier3 = {
        "raw_output": dec3["text"][:240],
        "num_tokens": int(dec3["num_tokens"]),
        "stop_reason": dec3["stop_reason"],
        "parsed_json": det3["parsed_json"],
        "schema_valid": bool(det3["schema_valid"]),
        "slot_keys_ok": bool(det3["slot_keys_ok"]),
        "unit_ok": bool(det3["unit_ok"]),
        "unit_exact_match": bool(det3["unit_exact_match"]),
        "value_ok": bool(det3["value_ok"]),
        "evidence_ok": bool(det3["evidence_ok"]),
        "parse_error": det3["parse_error"],
        "unit": det3["unit"],
        "numeric_value": det3["numeric_value"],
        "evidence_spans": det3["evidence_spans"],
        "evidence_nonempty": bool(det3["evidence_nonempty"]),
        "required_slots_match": bool(det3["required_slots_match"]),
        "gold_evidence_match": bool(det3["gold_evidence_match"]),
        "evidence_iou": float(det3["evidence_iou"]),
        "value_correct": bool(det3["value_correct"]),
        "abstained": bool(det3["abstained"]),
        "correct": bool(det3["correct"]),
    }
    del s1b, h1b
    return {"tier1a": tier1a, "tier1b": tier1b, "tier2": tier2, "tier3": tier3}


def _eval_oracle_pair_3tier(
    *,
    m0: Phase1_5Member,
    m1: Phase1_5Member,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    tokenizer: Any,
    text_config: Any | None,
    device: torch.device,
    embed_dtype: torch.dtype,
    gate_mode: GateMode,
    max_greedy_tokens: int,
) -> dict[str, Any]:
    """Evaluate both m0 and m1 independently (NO short-circuit 'and') across all 3 oracle tiers."""
    om0 = _eval_oracle_member_all_tiers(
        mem=m0, opp=m1, text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
        tokenizer=tokenizer, text_config=text_config, device=device, embed_dtype=embed_dtype,
        gate_mode=gate_mode, max_greedy_tokens=max_greedy_tokens,
    )
    om1 = _eval_oracle_member_all_tiers(
        mem=m1, opp=m0, text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
        tokenizer=tokenizer, text_config=text_config, device=device, embed_dtype=embed_dtype,
        gate_mode=gate_mode, max_greedy_tokens=max_greedy_tokens,
    )
    return {
        "oracle_m0": om0,
        "oracle_m1": om1,
        "tier1a_both_correct": bool(om0["tier1a"]["swap_consistent_correct"] and om1["tier1a"]["swap_consistent_correct"]),
        "tier1b_first_div_both_correct": bool(om0["tier1b"]["first_div_correct"] and om1["tier1b"]["first_div_correct"]),
        "tier1b_full_ll_both_correct": bool(om0["tier1b"]["full_ll_correct"] and om1["tier1b"]["full_ll_correct"]),
        "tier2_clarity_C_both_correct": bool(om0["tier2"]["clarity_C"]["swap_consistent_correct"] and om1["tier2"]["clarity_C"]["swap_consistent_correct"]),
        "tier2_clarity_F_both_correct": bool(om0["tier2"]["clarity_F"]["swap_consistent_correct"] and om1["tier2"]["clarity_F"]["swap_consistent_correct"]),
        "tier3_both_correct": bool(om0["tier3"]["correct"] and om1["tier3"]["correct"]),
    }


def _run_genuine_donor_intervention(
    *,
    recipient_0: Phase1_5Member,
    recipient_1: Phase1_5Member,
    donor_0: Phase1_5Member,
    donor_1: Phase1_5Member,
    pre_ids_0: torch.Tensor,
    pre_ids_1: torch.Tensor,
    suf_f_e_0: torch.Tensor,
    suf_f_e_1: torch.Tensor,
    unch_post_e_0: torch.Tensor,
    unch_post_e_1: torch.Tensor,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    text_config: Any | None,
    device: torch.device,
    embed_dtype: torch.dtype,
    gate_mode: GateMode,
    run_greedy: bool,
    max_greedy_tokens: int,
    intervention_kind: str,
    allow_identical_waveform_for_test: bool = False,
) -> dict[str, Any]:
    """Execute genuine recipient-prefix + recipient-metadata + donor-waveform root prefill & evaluation."""
    if intervention_kind not in ("anti_truth_donor", "same_truth_donor"):
        raise ValueError(f"Unsupported intervention_kind={intervention_kind!r}")
    if intervention_kind == "anti_truth_donor" and (not allow_identical_waveform_for_test):
        if np.array_equal(donor_0.waveform, recipient_0.waveform) or np.array_equal(donor_1.waveform, recipient_1.waveform):
            raise ValueError("Anti-truth donor intervention requires distinct donor vs recipient waveforms")

    swap_root_0, _ = prefill_question_free_root(
        text_backbone=text_backbone,
        frontend=frontend,
        embed_layer=embed_layer,
        pre_ids=pre_ids_0,
        iq_waveform=donor_0.waveform,
        metadata=recipient_0.metadata,
        device=device,
        embed_dtype=embed_dtype,
        text_config=text_config,
        gate_mode=gate_mode,
        adapter_revision=f"phase1_5_{intervention_kind}",
    )
    swap_root_1, _ = prefill_question_free_root(
        text_backbone=text_backbone,
        frontend=frontend,
        embed_layer=embed_layer,
        pre_ids=pre_ids_1,
        iq_waveform=donor_1.waveform,
        metadata=recipient_1.metadata,
        device=device,
        embed_dtype=embed_dtype,
        text_config=text_config,
        gate_mode=gate_mode,
        adapter_revision=f"phase1_5_{intervention_kind}",
    )

    swap_p0 = swap_root_0.fork(
        text_config=text_config, full_attn_layers=swap_root_0.full_attn_layers, expected_num_layers=swap_root_0.expected_num_layers
    )
    swap_p1 = swap_root_1.fork(
        text_config=text_config, full_attn_layers=swap_root_1.full_attn_layers, expected_num_layers=swap_root_1.expected_num_layers
    )
    swap_hp0 = swap_p0.advance_continuation(text_backbone, suf_f_e_0, signal_token_mask=None, gate_mode_override=gate_mode)
    swap_hp1 = swap_p1.advance_continuation(text_backbone, suf_f_e_1, signal_token_mask=None, gate_mode_override=gate_mode)

    tf_res = score_boundary_a_first_div_and_value_span(
        session_p_0=swap_p0,
        h_p_0=swap_hp0,
        session_p_1=swap_p1,
        h_p_1=swap_hp1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        tokenizer=tokenizer,
        gold_json_0=donor_0.gold_json,
        gold_json_1=donor_1.gold_json,
        gate_mode=gate_mode,
    )
    tf_res.pop("fk_a0", None)
    tf_res.pop("h_a0", None)
    tf_res.pop("fk_a1", None)
    tf_res.pop("h_a1", None)
    tf_res["reused_intact_F"] = False
    tf_res["genuine_donor_forward_executed"] = True
    tf_res["intervention_kind"] = intervention_kind

    swap_out_0 = ""
    swap_out_1 = ""
    donor_truth_m0 = False
    donor_truth_m1 = False
    donor_truth_both = False
    recip_res_m0 = False
    recip_res_m1 = False
    recip_res_both = False
    unch_out_0 = ""
    unch_out_1 = ""
    unch_m0_ok = False
    unch_m1_ok = False
    unch_both_ok = False

    if run_greedy:
        dec0 = run_short_greedy_decode_with_info(
            session_p=swap_p0, h_p=swap_hp0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        dec1 = run_short_greedy_decode_with_info(
            session_p=swap_p1, h_p=swap_hp1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        swap_out_0 = dec0["text"]
        swap_out_1 = dec1["text"]
        sc_d0 = _score_decoded_json(
            swap_out_0, required_slots=recipient_0.required_slots, targets=donor_0.targets,
            gold_evidence=donor_0.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_0.metadata.sample_rate_hz,
        )
        sc_d1 = _score_decoded_json(
            swap_out_1, required_slots=recipient_1.required_slots, targets=donor_1.targets,
            gold_evidence=donor_1.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_1.metadata.sample_rate_hz,
        )
        sc_r0 = _score_decoded_json(
            swap_out_0, required_slots=recipient_0.required_slots, targets=recipient_0.targets,
            gold_evidence=recipient_0.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_0.metadata.sample_rate_hz,
        )
        sc_r1 = _score_decoded_json(
            swap_out_1, required_slots=recipient_1.required_slots, targets=recipient_1.targets,
            gold_evidence=recipient_1.gold_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_1.metadata.sample_rate_hz,
        )
        donor_truth_m0 = bool(sc_d0["correct"])
        donor_truth_m1 = bool(sc_d1["correct"])
        donor_truth_both = bool(donor_truth_m0 and donor_truth_m1)
        recip_res_m0 = bool(sc_r0["correct"])
        recip_res_m1 = bool(sc_r1["correct"])
        recip_res_both = bool(recip_res_m0 and recip_res_m1)

        swap_u0 = swap_root_0.fork(
            text_config=text_config, full_attn_layers=swap_root_0.full_attn_layers, expected_num_layers=swap_root_0.expected_num_layers
        )
        swap_u1 = swap_root_1.fork(
            text_config=text_config, full_attn_layers=swap_root_1.full_attn_layers, expected_num_layers=swap_root_1.expected_num_layers
        )
        swap_hu0 = swap_u0.advance_continuation(text_backbone, unch_post_e_0, signal_token_mask=None, gate_mode_override=gate_mode)
        swap_hu1 = swap_u1.advance_continuation(text_backbone, unch_post_e_1, signal_token_mask=None, gate_mode_override=gate_mode)
        du0 = run_short_greedy_decode_with_info(
            session_p=swap_u0, h_p=swap_hu0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        du1 = run_short_greedy_decode_with_info(
            session_p=swap_u1, h_p=swap_hu1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        unch_out_0 = du0["text"]
        unch_out_1 = du1["text"]
        u_sc0 = _score_decoded_json(
            unch_out_0, required_slots=recipient_0.unchanged_required_slots, targets=recipient_0.unchanged_targets,
            gold_evidence=_unchanged_gold_evidence(recipient_0), window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_0.metadata.sample_rate_hz,
        )
        u_sc1 = _score_decoded_json(
            unch_out_1, required_slots=recipient_1.unchanged_required_slots, targets=recipient_1.unchanged_targets,
            gold_evidence=_unchanged_gold_evidence(recipient_1), window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_1.metadata.sample_rate_hz,
        )
        unch_m0_ok = bool(u_sc0["correct"])
        unch_m1_ok = bool(u_sc1["correct"])
        unch_both_ok = bool(unch_m0_ok and unch_m1_ok)
        del swap_u0, swap_u1

    del swap_root_0, swap_root_1, swap_p0, swap_p1
    return {
        "tf_metrics": tf_res,
        "swap_out_0": swap_out_0,
        "swap_out_1": swap_out_1,
        "donor_truth_m0_correct": donor_truth_m0,
        "donor_truth_m1_correct": donor_truth_m1,
        "donor_truth_both_correct": donor_truth_both,
        "recipient_residual_m0_correct": recip_res_m0,
        "recipient_residual_m1_correct": recip_res_m1,
        "recipient_residual_both_correct": recip_res_both,
        "unch_out_0": unch_out_0,
        "unch_out_1": unch_out_1,
        "unch_m0_correct": unch_m0_ok,
        "unch_m1_correct": unch_m1_ok,
        "unch_both_correct": unch_both_ok,
    }


def _run_noop_control(
    *,
    recipient_0: Phase1_5Member,
    recipient_1: Phase1_5Member,
    root_0: ConversationSignalSession,
    root_1: ConversationSignalSession,
    suf_f_e_0: torch.Tensor,
    suf_f_e_1: torch.Tensor,
    unch_post_e_0: torch.Tensor,
    unch_post_e_1: torch.Tensor,
    intact_m_A: float,
    intact_m_B: float,
    intact_dual_win: bool,
    raw_out_0: str,
    raw_out_1: str,
    u_out_pre_0: str,
    u_out_pre_1: str,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    tokenizer: Any,
    text_config: Any | None,
    gate_mode: GateMode,
    run_greedy: bool,
    max_greedy_tokens: int,
) -> dict[str, Any]:
    """Execute strict no-op (recipient -> self) control on a dedicated non-donor code path."""
    noop_p0 = root_0.fork(
        text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers
    )
    noop_p1 = root_1.fork(
        text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers
    )
    noop_hp0 = noop_p0.advance_continuation(text_backbone, suf_f_e_0, signal_token_mask=None, gate_mode_override=gate_mode)
    noop_hp1 = noop_p1.advance_continuation(text_backbone, suf_f_e_1, signal_token_mask=None, gate_mode_override=gate_mode)
    noop_res = score_boundary_a_first_div_and_value_span(
        session_p_0=noop_p0,
        h_p_0=noop_hp0,
        session_p_1=noop_p1,
        h_p_1=noop_hp1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        tokenizer=tokenizer,
        gold_json_0=recipient_0.gold_json,
        gold_json_1=recipient_1.gold_json,
        gate_mode=gate_mode,
    )
    noop_res.pop("fk_a0", None)
    noop_res.pop("h_a0", None)
    noop_res.pop("fk_a1", None)
    noop_res.pop("h_a1", None)

    max_drift = max(
        abs(float(noop_res["m_A"]) - float(intact_m_A)),
        abs(float(noop_res["m_B"]) - float(intact_m_B)),
    )
    noop_dw = bool(noop_res["dual_win_first_div"])
    noop_repro_intact = False
    noop_unch_still_ident = False
    noop_unch_both_ok = False
    if run_greedy:
        no0 = run_short_greedy_decode(
            session_p=noop_p0, h_p=noop_hp0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        no1 = run_short_greedy_decode(
            session_p=noop_p1, h_p=noop_hp1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        noop_repro_intact = bool(no0.strip() == raw_out_0.strip() and no1.strip() == raw_out_1.strip())

        noop_u0 = root_0.fork(
            text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers
        )
        noop_u1 = root_1.fork(
            text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers
        )
        noop_hu0 = noop_u0.advance_continuation(text_backbone, unch_post_e_0, signal_token_mask=None, gate_mode_override=gate_mode)
        noop_hu1 = noop_u1.advance_continuation(text_backbone, unch_post_e_1, signal_token_mask=None, gate_mode_override=gate_mode)
        nuo0 = run_short_greedy_decode(
            session_p=noop_u0, h_p=noop_hu0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        nuo1 = run_short_greedy_decode(
            session_p=noop_u1, h_p=noop_hu1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        noop_unch_still_ident = bool(nuo0.strip() == u_out_pre_0.strip() and nuo1.strip() == u_out_pre_1.strip())
        nsc0 = _score_decoded_json(
            nuo0, required_slots=recipient_0.unchanged_required_slots, targets=recipient_0.unchanged_targets,
            gold_evidence=_unchanged_gold_evidence(recipient_0), window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_0.metadata.sample_rate_hz,
        )
        nsc1 = _score_decoded_json(
            nuo1, required_slots=recipient_1.unchanged_required_slots, targets=recipient_1.unchanged_targets,
            gold_evidence=_unchanged_gold_evidence(recipient_1), window_total_samples=PAGE_SAMPLES, sample_rate_hz=recipient_1.metadata.sample_rate_hz,
        )
        noop_unch_both_ok = bool(nsc0["correct"] and nsc1["correct"])
        del noop_u0, noop_u1

    del noop_p0, noop_p1
    return {
        "noop_dual_win": noop_dw,
        "noop_dual_win_agreement": bool(noop_dw == bool(intact_dual_win)),
        "noop_m_A": float(noop_res["m_A"]),
        "noop_m_B": float(noop_res["m_B"]),
        "noop_max_abs_margin_drift": float(max_drift),
        "noop_repro_intact_both": noop_repro_intact,
        "noop_unchanged_still_identical_both": noop_unch_still_ident,
        "noop_unchanged_both_correct": noop_unch_both_ok,
    }


def _inject_text_anchor_prefix(pre_str: str, anchor_prefix: str) -> str:
    """Embed a deterministic text anchor inside the user turn prior to signal tokens."""
    if not anchor_prefix:
        return pre_str
    marker = "<|im_start|>user\n"
    if marker in pre_str:
        return pre_str.replace(marker, f"{marker}{anchor_prefix}\n", 1)
    return f"{anchor_prefix}\n{pre_str}"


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
    suffix_order: Sequence[str] = PHASE1_5_SUFFIX_CONDITIONS,
) -> dict[str, Any]:
    """Run B=1 root prefill + F/C/N/Null forks + S/P/A state extraction + genuine donor & 3-tier oracle."""
    m0, m1 = pair.member_0, pair.member_1
    pre_str_0, _ = format_qwen35_signal_prompt(tokenizer, m0.prompt_F, enable_thinking=False)
    pre_ids_list_0 = _tokenize_ids(tokenizer, pre_str_0)
    pre_ids_0 = torch.tensor(pre_ids_list_0, dtype=torch.long, device=device).unsqueeze(0)
    pre_len_0 = len(pre_ids_list_0)

    if m1.prompt_F == m0.prompt_F:
        pre_str_1 = pre_str_0
        pre_ids_1 = pre_ids_0
        pre_len_1 = pre_len_0
    else:
        pre_str_1, _ = format_qwen35_signal_prompt(tokenizer, m1.prompt_F, enable_thinking=False)
        pre_ids_list_1 = _tokenize_ids(tokenizer, pre_str_1)
        pre_ids_1 = torch.tensor(pre_ids_list_1, dtype=torch.long, device=device).unsqueeze(0)
        pre_len_1 = len(pre_ids_list_1)

    # Suffix audit (F, C, N, Null) for BOTH recipients independently
    fcn_audit_0 = build_fcn_null_suffixes(tokenizer, prompt_F=m0.prompt_F, prompt_C=m0.prompt_C)
    if m1.prompt_F == m0.prompt_F and m1.prompt_C == m0.prompt_C:
        fcn_audit_1 = fcn_audit_0
    else:
        fcn_audit_1 = build_fcn_null_suffixes(tokenizer, prompt_F=m1.prompt_F, prompt_C=m1.prompt_C)

    _, unch_post_0 = format_qwen35_signal_prompt(tokenizer, m0.unchanged_prompt, enable_thinking=False)
    unch_post_ids_0 = _tokenize_ids(tokenizer, unch_post_0)
    if m1.unchanged_prompt == m0.unchanged_prompt:
        unch_post_ids_1 = unch_post_ids_0
    else:
        _, unch_post_1 = format_qwen35_signal_prompt(tokenizer, m1.unchanged_prompt, enable_thinking=False)
        unch_post_ids_1 = _tokenize_ids(tokenizer, unch_post_1)

    # B=1 question-free roots for recipient m0, m1
    root_0, h_s0 = prefill_question_free_root(
        text_backbone=text_backbone,
        frontend=frontend,
        embed_layer=embed_layer,
        pre_ids=pre_ids_0,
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
        pre_ids=pre_ids_1,
        iq_waveform=m1.waveform,
        metadata=m1.metadata,
        device=device,
        embed_dtype=embed_dtype,
        text_config=text_config,
        gate_mode=gate_mode,
    )

    kv_snap_s0 = extract_old_signal_kv_snapshot(
        root_0.past_key_values, full_attn_layers=root_0.full_attn_layers, sig_start=pre_len_0, sig_end=pre_len_0 + TOTAL_PAGE_TOKENS
    )
    kv_snap_s1 = extract_old_signal_kv_snapshot(
        root_1.past_key_values, full_attn_layers=root_1.full_attn_layers, sig_start=pre_len_1, sig_end=pre_len_1 + TOTAL_PAGE_TOKENS
    )

    states_m0: dict[str, Any] = {
        "S": extract_boundary_state_features(
            root_0,
            h_s0,
            pre_len=pre_len_0,
            query_intervals=(m0.query_intervals if amp_routing_mode == "matched_c_q" else ()),
            valid_samples=m0.n_valid,
            amp_routing_mode=amp_routing_mode,
        )
    }
    states_m1: dict[str, Any] = {
        "S": extract_boundary_state_features(
            root_1,
            h_s1,
            pre_len=pre_len_1,
            query_intervals=(m1.query_intervals if amp_routing_mode == "matched_c_q" else ()),
            valid_samples=m1.n_valid,
            amp_routing_mode=amp_routing_mode,
        )
    }

    cond_metrics: dict[str, Any] = {}
    kv_bit_identical_all = True
    sessions_p: dict[str, tuple[ConversationSignalSession, torch.Tensor, ConversationSignalSession, torch.Tensor]] = {}
    suf_f_e_0: torch.Tensor | None = None
    suf_f_e_1: torch.Tensor | None = None

    for cond in suffix_order:
        ids_suf_0 = fcn_audit_0[f"ids_{cond}"]
        ids_suf_1 = fcn_audit_1[f"ids_{cond}"]
        with torch.inference_mode():
            suf_e_0 = embed_layer(torch.tensor(ids_suf_0, dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)
            suf_e_1 = embed_layer(torch.tensor(ids_suf_1, dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)
        if cond == "F":
            suf_f_e_0, suf_f_e_1 = suf_e_0, suf_e_1

        fk_p0 = root_0.fork(text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers)
        fk_p1 = root_1.fork(text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers)
        h_p0 = fk_p0.advance_continuation(text_backbone, suf_e_0, signal_token_mask=None, gate_mode_override=gate_mode)
        h_p1 = fk_p1.advance_continuation(text_backbone, suf_e_1, signal_token_mask=None, gate_mode_override=gate_mode)

        kv_p0 = extract_old_signal_kv_snapshot(fk_p0.past_key_values, full_attn_layers=fk_p0.full_attn_layers, sig_start=pre_len_0, sig_end=pre_len_0 + TOTAL_PAGE_TOKENS)
        kv_p1 = extract_old_signal_kv_snapshot(fk_p1.past_key_values, full_attn_layers=fk_p1.full_attn_layers, sig_start=pre_len_1, sig_end=pre_len_1 + TOTAL_PAGE_TOKENS)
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
            kv_a0 = extract_old_signal_kv_snapshot(fk_a0.past_key_values, full_attn_layers=fk_a0.full_attn_layers, sig_start=pre_len_0, sig_end=pre_len_0 + TOTAL_PAGE_TOKENS)
            kv_a1 = extract_old_signal_kv_snapshot(fk_a1.past_key_values, full_attn_layers=fk_a1.full_attn_layers, sig_start=pre_len_1, sig_end=pre_len_1 + TOTAL_PAGE_TOKENS)
            if not (check_old_signal_kv_bit_identical(kv_snap_s0, kv_a0) and check_old_signal_kv_bit_identical(kv_snap_s1, kv_a1)):
                kv_bit_identical_all = False
            cond_metrics[cond] = a_res
            sessions_p[cond] = (fk_p0, h_p0, fk_p1, h_p1)
        else:
            fk_a0, h_a0 = fk_p0, h_p0
            fk_a1, h_a1 = fk_p1, h_p1

        states_m0[cond] = {
            "P": extract_boundary_state_features(
                fk_p0, h_p0, pre_len=pre_len_0, query_intervals=m0.query_intervals, valid_samples=m0.n_valid, amp_routing_mode=amp_routing_mode
            ),
            "A": extract_boundary_state_features(
                fk_a0, h_a0, pre_len=pre_len_0, query_intervals=m0.query_intervals, valid_samples=m0.n_valid, amp_routing_mode=amp_routing_mode
            ),
        }
        states_m1[cond] = {
            "P": extract_boundary_state_features(
                fk_p1, h_p1, pre_len=pre_len_1, query_intervals=m1.query_intervals, valid_samples=m1.n_valid, amp_routing_mode=amp_routing_mode
            ),
            "A": extract_boundary_state_features(
                fk_a1, h_a1, pre_len=pre_len_1, query_intervals=m1.query_intervals, valid_samples=m1.n_valid, amp_routing_mode=amp_routing_mode
            ),
        }
        del fk_a0, fk_a1, h_a0, h_a1

    assert suf_f_e_0 is not None and suf_f_e_1 is not None

    # Pre-intervention unchanged-fact on the intact recipient roots
    with torch.inference_mode():
        unch_e_0 = embed_layer(torch.tensor(unch_post_ids_0, dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)
        unch_e_1 = embed_layer(torch.tensor(unch_post_ids_1, dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)
    fk_u0 = root_0.fork(text_config=text_config, full_attn_layers=root_0.full_attn_layers, expected_num_layers=root_0.expected_num_layers)
    fk_u1 = root_1.fork(text_config=text_config, full_attn_layers=root_1.full_attn_layers, expected_num_layers=root_1.expected_num_layers)
    h_u0 = fk_u0.advance_continuation(text_backbone, unch_e_0, signal_token_mask=None, gate_mode_override=gate_mode)
    h_u1 = fk_u1.advance_continuation(text_backbone, unch_e_1, signal_token_mask=None, gate_mode_override=gate_mode)

    # Intact F greedy decodes + intact unchanged-fact greedy decodes (before donor swap / no-op)
    intact_both_correct = False
    donor_m0_ok = False
    donor_m1_ok = False
    raw_out_0 = ""
    raw_out_1 = ""
    u_out_pre_0 = ""
    u_out_pre_1 = ""
    u_pre_m0_ok = False
    u_pre_m1_ok = False
    unch_intact_both = False
    fk_f0, hp_f0, fk_f1, hp_f1 = sessions_p["F"]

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
        donor_m0_ok = bool(sc1["correct"])
        donor_m1_ok = bool(sc0["correct"])

        u_out_pre_0 = run_short_greedy_decode(
            session_p=fk_u0, h_p=h_u0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        u_out_pre_1 = run_short_greedy_decode(
            session_p=fk_u1, h_p=h_u1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        u_sc0 = _score_decoded_json(
            u_out_pre_0, required_slots=m0.unchanged_required_slots, targets=m0.unchanged_targets,
            gold_evidence=_unchanged_gold_evidence(m0), window_total_samples=PAGE_SAMPLES, sample_rate_hz=m0.metadata.sample_rate_hz,
        )
        u_sc1 = _score_decoded_json(
            u_out_pre_1, required_slots=m1.unchanged_required_slots, targets=m1.unchanged_targets,
            gold_evidence=_unchanged_gold_evidence(m1), window_total_samples=PAGE_SAMPLES, sample_rate_hz=m1.metadata.sample_rate_hz,
        )
        u_pre_m0_ok = bool(u_sc0["correct"])
        u_pre_m1_ok = bool(u_sc1["correct"])
        unch_intact_both = bool(u_pre_m0_ok and u_pre_m1_ok)

    # 1) Genuine same-truth donor intervention (independent waveforms, recipient prefix + metadata)
    st_bundle = _run_genuine_donor_intervention(
        recipient_0=m0,
        recipient_1=m1,
        donor_0=pair.same_truth_donor_0,
        donor_1=pair.same_truth_donor_1,
        pre_ids_0=pre_ids_0,
        pre_ids_1=pre_ids_1,
        suf_f_e_0=suf_f_e_0,
        suf_f_e_1=suf_f_e_1,
        unch_post_e_0=unch_e_0,
        unch_post_e_1=unch_e_1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        frontend=frontend,
        tokenizer=tokenizer,
        text_config=text_config,
        device=device,
        embed_dtype=embed_dtype,
        gate_mode=gate_mode,
        run_greedy=run_greedy,
        max_greedy_tokens=max_greedy_tokens,
        intervention_kind="same_truth_donor",
    )
    st_res = st_bundle["tf_metrics"]
    same_truth_abs_shift = 0.5 * (
        abs(float(st_res["m_A"]) - float(cond_metrics["F"]["m_A"]))
        + abs(float(st_res["m_B"]) - float(cond_metrics["F"]["m_B"]))
    )

    # 2) Separate no-op control (recipient -> self, distinct non-donor function)
    noop_res = _run_noop_control(
        recipient_0=m0,
        recipient_1=m1,
        root_0=root_0,
        root_1=root_1,
        suf_f_e_0=suf_f_e_0,
        suf_f_e_1=suf_f_e_1,
        unch_post_e_0=unch_e_0,
        unch_post_e_1=unch_e_1,
        intact_m_A=float(cond_metrics["F"]["m_A"]),
        intact_m_B=float(cond_metrics["F"]["m_B"]),
        intact_dual_win=bool(cond_metrics["F"]["dual_win_first_div"]),
        raw_out_0=raw_out_0,
        raw_out_1=raw_out_1,
        u_out_pre_0=u_out_pre_0,
        u_out_pre_1=u_out_pre_1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        tokenizer=tokenizer,
        text_config=text_config,
        gate_mode=gate_mode,
        run_greedy=run_greedy,
        max_greedy_tokens=max_greedy_tokens,
    )
    self_max_drift = float(noop_res["noop_max_abs_margin_drift"])

    # 3) Genuine anti-truth donor swap (NEVER reuses intact F margins or raw_out_1/0!)
    anti_bundle = _run_genuine_donor_intervention(
        recipient_0=m0,
        recipient_1=m1,
        donor_0=m1,
        donor_1=m0,
        pre_ids_0=pre_ids_0,
        pre_ids_1=pre_ids_1,
        suf_f_e_0=suf_f_e_0,
        suf_f_e_1=suf_f_e_1,
        unch_post_e_0=unch_e_0,
        unch_post_e_1=unch_e_1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        frontend=frontend,
        tokenizer=tokenizer,
        text_config=text_config,
        device=device,
        embed_dtype=embed_dtype,
        gate_mode=gate_mode,
        run_greedy=run_greedy,
        max_greedy_tokens=max_greedy_tokens,
        intervention_kind="anti_truth_donor",
    )
    anti_res = anti_bundle["tf_metrics"]
    anti_greedy_reused = False

    # Legacy algebraic symmetry baseline kept strictly separate for historical comparison only
    legacy_sym_baseline: dict[str, Any] | None = None
    if m0.prompt_F == m1.prompt_F and m0.metadata == m1.metadata:
        f_met = cond_metrics["F"]
        legacy_sym_baseline = {
            "m_A": float(f_met["m_B"]),
            "m_B": float(f_met["m_A"]),
            "dual_win_first_div": bool(f_met["dual_win_first_div"]),
            "reused_intact_F": True,
        }

    # Negative controls: empty_signal, shuffled_signal, mismatched_meta
    def _eval_neg_control(wav0: np.ndarray, wav1: np.ndarray, meta0: AcquisitionMetadata, meta1: AcquisitionMetadata) -> bool:
        nr0, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ids_0, iq_waveform=wav0, metadata=meta0, device=device, embed_dtype=embed_dtype,
            text_config=text_config, gate_mode=gate_mode,
        )
        nr1, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ids_1, iq_waveform=wav1, metadata=meta1, device=device, embed_dtype=embed_dtype,
            text_config=text_config, gate_mode=gate_mode,
        )
        nh0 = nr0.advance_continuation(text_backbone, suf_f_e_0, signal_token_mask=None, gate_mode_override=gate_mode)
        nh1 = nr1.advance_continuation(text_backbone, suf_f_e_1, signal_token_mask=None, gate_mode_override=gate_mode)
        n_res = score_boundary_a_first_div_and_value_span(
            session_p_0=nr0, h_p_0=nh0, session_p_1=nr1, h_p_1=nh1,
            text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
            tokenizer=tokenizer, gold_json_0=m0.gold_json, gold_json_1=m1.gold_json, gate_mode=gate_mode,
        )
        n_res.pop("fk_a0", None); n_res.pop("h_a0", None); n_res.pop("fk_a1", None); n_res.pop("h_a1", None)
        return bool(n_res["dual_win_first_div"])

    empty_w0 = np.zeros_like(m0.waveform)
    empty_w1 = np.zeros_like(m1.waveform)
    empty_dual = _eval_neg_control(empty_w0, empty_w1, m0.metadata, m1.metadata)

    shuf_seed_base = PHASE1_5_V2_SHUFFLE_SEED if str(pair.split).startswith("phase1_5_v2_") else PHASE1_5_SHUFFLE_SEED
    rng_shuf = np.random.default_rng(_mix_phase1_seed(shuf_seed_base, pair.pair_id))
    perm = rng_shuf.permutation(m0.n_valid)
    shuf_0 = m0.waveform.copy()
    shuf_1 = m1.waveform.copy()
    shuf_0[: m0.n_valid] = shuf_0[perm]
    shuf_1[: m1.n_valid] = shuf_1[perm]
    shuffled_dual = _eval_neg_control(shuf_0, shuf_1, m0.metadata, m1.metadata)

    bad_meta_0 = replace(
        m0.metadata,
        sample_rate_hz=(m0.metadata.sample_rate_hz or 1e6) * 4.0,
        valid_samples=max(512, m0.n_valid // 2),
    )
    bad_meta_1 = replace(
        m1.metadata,
        sample_rate_hz=(m1.metadata.sample_rate_hz or 1e6) * 4.0,
        valid_samples=max(512, m1.n_valid // 2),
    )
    mismatched_dual = _eval_neg_control(m0.waveform, m1.waveform, bad_meta_0, bad_meta_1)

    # Expanded invalid_waveform & wrong_order controls: clipped, nan_inf (rejection), pure_noise, wrong_order
    clip_lim0 = max(1e-6, 0.05 * float(np.max(np.abs(m0.waveform))))
    clip_lim1 = max(1e-6, 0.05 * float(np.max(np.abs(m1.waveform))))
    clipped_0 = (np.clip(m0.waveform.real, -clip_lim0, clip_lim0) + 1j * np.clip(m0.waveform.imag, -clip_lim0, clip_lim0)).astype(np.complex64)
    clipped_1 = (np.clip(m1.waveform.real, -clip_lim1, clip_lim1) + 1j * np.clip(m1.waveform.imag, -clip_lim1, clip_lim1)).astype(np.complex64)
    clipped_dual = _eval_neg_control(clipped_0, clipped_1, m0.metadata, m1.metadata)

    nan_w0 = m0.waveform.copy()
    nan_w0[0] = complex(float("nan"), float("inf"))
    nan_w1 = m1.waveform.copy()
    nan_w1[0] = complex(float("-inf"), float("nan"))
    nan_inf_rejected = False
    try:
        _ = _eval_neg_control(nan_w0, nan_w1, m0.metadata, m1.metadata)
    except (ValueError, RuntimeError):
        nan_inf_rejected = True

    rng_noise = np.random.default_rng(_mix_phase1_seed(shuf_seed_base, pair.pair_id, "pure_noise"))
    rms0 = max(1e-6, float(np.sqrt(np.mean(np.abs(m0.waveform[: m0.n_valid]) ** 2)))) / math.sqrt(2.0)
    rms1 = max(1e-6, float(np.sqrt(np.mean(np.abs(m1.waveform[: m1.n_valid]) ** 2)))) / math.sqrt(2.0)
    noise_w0 = np.zeros_like(m0.waveform)
    noise_w1 = np.zeros_like(m1.waveform)
    noise_w0[: m0.n_valid] = (rms0 * (rng_noise.standard_normal(m0.n_valid) + 1j * rng_noise.standard_normal(m0.n_valid))).astype(np.complex64)
    noise_w1[: m1.n_valid] = (rms1 * (rng_noise.standard_normal(m1.n_valid) + 1j * rng_noise.standard_normal(m1.n_valid))).astype(np.complex64)
    pure_noise_dual = _eval_neg_control(noise_w0, noise_w1, m0.metadata, m1.metadata)

    # Wrong-order control: time-reversed active waveform segment (conjugation/sign-inversion under wrong sample order)
    rev_w0 = m0.waveform.copy()
    rev_w1 = m1.waveform.copy()
    rev_w0[: m0.n_valid] = rev_w0[: m0.n_valid][::-1]
    rev_w1[: m1.n_valid] = rev_w1[: m1.n_valid][::-1]
    wrong_order_dual = _eval_neg_control(rev_w0, rev_w1, m0.metadata, m1.metadata)

    # Dev-set text-anchored positive invariant baseline (checked on intact vs anti-truth swap)
    ta_pre_m0_ok = False
    ta_pre_m1_ok = False
    ta_post_m0_ok = False
    ta_post_m1_ok = False
    ta_still_ident_both = False
    ta_pre_out_0 = ""
    ta_pre_out_1 = ""
    ta_post_out_0 = ""
    ta_post_out_1 = ""
    if run_greedy and m0.text_anchor_pre_prefix and m1.text_anchor_pre_prefix:
        pre_ta_str_0 = _inject_text_anchor_prefix(pre_str_0, m0.text_anchor_pre_prefix)
        pre_ta_str_1 = _inject_text_anchor_prefix(pre_str_1, m1.text_anchor_pre_prefix)
        pre_ta_ids_0 = torch.tensor(_tokenize_ids(tokenizer, pre_ta_str_0), dtype=torch.long, device=device).unsqueeze(0)
        pre_ta_ids_1 = torch.tensor(_tokenize_ids(tokenizer, pre_ta_str_1), dtype=torch.long, device=device).unsqueeze(0)
        _, ta_post_s0 = format_qwen35_signal_prompt(tokenizer, m0.text_anchor_prompt, enable_thinking=False)
        _, ta_post_s1 = format_qwen35_signal_prompt(tokenizer, m1.text_anchor_prompt, enable_thinking=False)
        with torch.inference_mode():
            ta_post_e0 = embed_layer(torch.tensor(_tokenize_ids(tokenizer, ta_post_s0), dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)
            ta_post_e1 = embed_layer(torch.tensor(_tokenize_ids(tokenizer, ta_post_s1), dtype=torch.long, device=device).unsqueeze(0)).to(dtype=embed_dtype)

        ta_r0, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ta_ids_0, iq_waveform=m0.waveform, metadata=m0.metadata,
            device=device, embed_dtype=embed_dtype, text_config=text_config, gate_mode=gate_mode,
        )
        ta_r1, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ta_ids_1, iq_waveform=m1.waveform, metadata=m1.metadata,
            device=device, embed_dtype=embed_dtype, text_config=text_config, gate_mode=gate_mode,
        )
        ta_hp0 = ta_r0.advance_continuation(text_backbone, ta_post_e0, signal_token_mask=None, gate_mode_override=gate_mode)
        ta_hp1 = ta_r1.advance_continuation(text_backbone, ta_post_e1, signal_token_mask=None, gate_mode_override=gate_mode)
        ta_pre_out_0 = run_short_greedy_decode(
            session_p=ta_r0, h_p=ta_hp0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        ta_pre_out_1 = run_short_greedy_decode(
            session_p=ta_r1, h_p=ta_hp1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        ta_sc_pre_0 = _score_decoded_json(
            ta_pre_out_0, required_slots=m0.text_anchor_required_slots, targets=m0.text_anchor_targets,
            gold_evidence=m0.text_anchor_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m0.metadata.sample_rate_hz,
        )
        ta_sc_pre_1 = _score_decoded_json(
            ta_pre_out_1, required_slots=m1.text_anchor_required_slots, targets=m1.text_anchor_targets,
            gold_evidence=m1.text_anchor_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m1.metadata.sample_rate_hz,
        )
        ta_pre_m0_ok = bool(ta_sc_pre_0["correct"])
        ta_pre_m1_ok = bool(ta_sc_pre_1["correct"])

        # Same recipient prefix+anchor+metadata with anti-truth donor waveform
        ta_sw0, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ta_ids_0, iq_waveform=m1.waveform, metadata=m0.metadata,
            device=device, embed_dtype=embed_dtype, text_config=text_config, gate_mode=gate_mode,
        )
        ta_sw1, _ = prefill_question_free_root(
            text_backbone=text_backbone, frontend=frontend, embed_layer=embed_layer,
            pre_ids=pre_ta_ids_1, iq_waveform=m0.waveform, metadata=m1.metadata,
            device=device, embed_dtype=embed_dtype, text_config=text_config, gate_mode=gate_mode,
        )
        ta_shp0 = ta_sw0.advance_continuation(text_backbone, ta_post_e0, signal_token_mask=None, gate_mode_override=gate_mode)
        ta_shp1 = ta_sw1.advance_continuation(text_backbone, ta_post_e1, signal_token_mask=None, gate_mode_override=gate_mode)
        ta_post_out_0 = run_short_greedy_decode(
            session_p=ta_sw0, h_p=ta_shp0, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        ta_post_out_1 = run_short_greedy_decode(
            session_p=ta_sw1, h_p=ta_shp1, text_backbone=text_backbone, lm_head=lm_head,
            embed_layer=embed_layer, tokenizer=tokenizer, max_new_tokens=max_greedy_tokens, gate_mode=gate_mode,
        )
        ta_sc_post_0 = _score_decoded_json(
            ta_post_out_0, required_slots=m0.text_anchor_required_slots, targets=m0.text_anchor_targets,
            gold_evidence=m0.text_anchor_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m0.metadata.sample_rate_hz,
        )
        ta_sc_post_1 = _score_decoded_json(
            ta_post_out_1, required_slots=m1.text_anchor_required_slots, targets=m1.text_anchor_targets,
            gold_evidence=m1.text_anchor_evidence, window_total_samples=PAGE_SAMPLES, sample_rate_hz=m1.metadata.sample_rate_hz,
        )
        ta_post_m0_ok = bool(ta_sc_post_0["correct"])
        ta_post_m1_ok = bool(ta_sc_post_1["correct"])
        ta_still_ident_both = bool(ta_pre_out_0.strip() == ta_post_out_0.strip() and ta_pre_out_1.strip() == ta_post_out_1.strip())
        del ta_r0, ta_r1, ta_sw0, ta_sw1

    anti_donor_truth_m0 = bool(anti_bundle["donor_truth_m0_correct"])
    anti_donor_truth_m1 = bool(anti_bundle["donor_truth_m1_correct"])
    anti_donor_truth_both = bool(anti_bundle["donor_truth_both_correct"])
    anti_recip_res_both = bool(anti_bundle["recipient_residual_both_correct"])
    anti_repro_m0 = bool(anti_bundle["swap_out_0"].strip() == raw_out_1.strip()) if run_greedy else False
    anti_repro_m1 = bool(anti_bundle["swap_out_1"].strip() == raw_out_0.strip()) if run_greedy else False
    anti_repro_both = bool(anti_repro_m0 and anti_repro_m1)

    # Genuine pre vs post unchanged-fact comparison on the SAME recipient
    u_post_m0_ok = bool(anti_bundle["unch_m0_correct"])
    u_post_m1_ok = bool(anti_bundle["unch_m1_correct"])
    unch_swap_both = bool(anti_bundle["unch_both_correct"])
    unch_still_correct_m0 = bool(u_pre_m0_ok and u_post_m0_ok)
    unch_still_correct_m1 = bool(u_pre_m1_ok and u_post_m1_ok)
    unch_still_correct_both = bool(unch_still_correct_m0 and unch_still_correct_m1)
    unch_still_ident_m0 = bool(u_out_pre_0.strip() == anti_bundle["unch_out_0"].strip()) if run_greedy else False
    unch_still_ident_m1 = bool(u_out_pre_1.strip() == anti_bundle["unch_out_1"].strip()) if run_greedy else False
    unch_still_ident_both = bool(unch_still_ident_m0 and unch_still_ident_m1)

    st_unch_still_correct_both = bool(unch_intact_both and st_bundle["unch_both_correct"])
    st_unch_still_ident_both = (
        bool(u_out_pre_0.strip() == st_bundle["unch_out_0"].strip() and u_out_pre_1.strip() == st_bundle["unch_out_1"].strip())
        if run_greedy
        else False
    )

    oracle_res: dict[str, Any] = {}
    oracle_both_ok = False
    if run_greedy:
        oracle_res = _eval_oracle_pair_3tier(
            m0=m0,
            m1=m1,
            text_backbone=text_backbone,
            lm_head=lm_head,
            embed_layer=embed_layer,
            tokenizer=tokenizer,
            text_config=text_config,
            device=device,
            embed_dtype=embed_dtype,
            gate_mode=gate_mode,
            max_greedy_tokens=max_greedy_tokens,
        )
        oracle_both_ok = bool(oracle_res["tier3_both_correct"])

    target_diff = (
        float(m0.target_value - m1.target_value)
        if isinstance(m0.target_value, (int, float))
        else float(m0.polarity - m1.polarity)
    )

    del root_0, root_1, fk_u0, fk_u1, sessions_p
    rec_out: dict[str, Any] = {
        "pair_id": pair.pair_id,
        "stratum_id": pair.stratum_id,
        "template_family": pair.template_family,
        "freq_pair_type": pair.freq_pair_type,
        "target_diff": target_diff,
        "fcn_audit": {
            "len_F": fcn_audit_0["len_F"],
            "len_C": fcn_audit_0["len_C"],
            "len_N": fcn_audit_0["len_N"],
            "len_Null": fcn_audit_0["len_Null"],
            "equal_length_verified": bool(fcn_audit_0["equal_length_verified"] and fcn_audit_1["equal_length_verified"]),
            "role_end_aligned": bool(fcn_audit_0["role_end_aligned"] and fcn_audit_1["role_end_aligned"]),
        },
        "kv_bit_identical_across_S_P_A": kv_bit_identical_all,
        "cond_metrics": cond_metrics,
        "anti_truth_donor_metrics": anti_res,
        "anti_truth_greedy_reused_intact_F": anti_greedy_reused,
        "same_truth_donor_metrics": st_res,
        "same_truth_dual_win": bool(st_res["dual_win_first_div"]),
        "same_truth_donor_truth_both_correct": bool(st_bundle["donor_truth_both_correct"]),
        "same_truth_abs_shift": same_truth_abs_shift,
        "noop_control": noop_res,
        "self_donor_max_drift": self_max_drift,
        "empty_dual_win": empty_dual,
        "shuffled_dual_win": shuffled_dual,
        "mismatched_meta_dual_win": mismatched_dual,
        "clipped_dual_win": clipped_dual,
        "nan_inf_waveform_rejected": nan_inf_rejected,
        "pure_noise_dual_win": pure_noise_dual,
        "wrong_order_dual_win": wrong_order_dual,
        "intact_both_correct": intact_both_correct,
        "anti_truth_donor_truth_m0_correct": anti_donor_truth_m0,
        "anti_truth_donor_truth_m1_correct": anti_donor_truth_m1,
        "anti_truth_donor_truth_both_correct": anti_donor_truth_both,
        "anti_truth_recipient_residual_both_correct": anti_recip_res_both,
        "anti_truth_donor_repro_both": anti_repro_both,
        "anti_truth_donor_repro_m0": anti_repro_m0,
        "anti_truth_donor_repro_m1": anti_repro_m1,
        "donor_intact_m0_correct": donor_m0_ok,
        "donor_intact_m1_correct": donor_m1_ok,
        "unchanged_pre_m0_correct": u_pre_m0_ok,
        "unchanged_pre_m1_correct": u_pre_m1_ok,
        "unchanged_intact_both_correct": unch_intact_both,
        "unchanged_post_m0_correct": u_post_m0_ok,
        "unchanged_post_m1_correct": u_post_m1_ok,
        "unchanged_after_swap_both_correct": unch_swap_both,
        "unchanged_still_correct_m0": unch_still_correct_m0,
        "unchanged_still_correct_m1": unch_still_correct_m1,
        "unchanged_still_correct_both": unch_still_correct_both,
        "unchanged_still_identical_m0": unch_still_ident_m0,
        "unchanged_still_identical_m1": unch_still_ident_m1,
        "unchanged_still_identical_both": unch_still_ident_both,
        "unchanged_after_swap_matches_intact": unch_still_ident_both,
        "unchanged_pre_out_0": u_out_pre_0[:160],
        "unchanged_pre_out_1": u_out_pre_1[:160],
        "unchanged_post_out_0": anti_bundle["unch_out_0"][:160],
        "unchanged_post_out_1": anti_bundle["unch_out_1"][:160],
        "unchanged_text_pre_m0_correct": ta_pre_m0_ok,
        "unchanged_text_pre_m1_correct": ta_pre_m1_ok,
        "unchanged_text_post_m0_correct": ta_post_m0_ok,
        "unchanged_text_post_m1_correct": ta_post_m1_ok,
        "unchanged_text_still_identical_both": ta_still_ident_both,
        "unchanged_text_pre_out_0": ta_pre_out_0[:160],
        "unchanged_text_pre_out_1": ta_pre_out_1[:160],
        "unchanged_text_post_out_0": ta_post_out_0[:160],
        "unchanged_text_post_out_1": ta_post_out_1[:160],
        "same_truth_unchanged_still_correct_both": st_unch_still_correct_both,
        "same_truth_unchanged_still_identical_both": st_unch_still_ident_both,
        "noop_unchanged_still_correct_both": bool(unch_intact_both and noop_res["noop_unchanged_both_correct"]),
        "noop_unchanged_still_identical_both": bool(noop_res["noop_unchanged_still_identical_both"]),
        "local_update_claim": pair.local_update_claim,
        "text_only_oracle_both_correct": oracle_both_ok,
        "raw_out_0_trunc": raw_out_0[:160],
        "raw_out_1_trunc": raw_out_1[:160],
        "states_m0": states_m0,
        "states_m1": states_m1,
    }
    if legacy_sym_baseline is not None:
        rec_out["legacy_reused_symmetry_baseline"] = legacy_sym_baseline
    if oracle_res:
        rec_out.update(oracle_res)
    return rec_out


def _strip_heavy_states(rec: Mapping[str, Any]) -> dict[str, Any]:
    out = dict(rec)
    out.pop("states_m0", None)
    out.pop("states_m1", None)
    return out


# ---------------------------------------------------------------------------
# Report Generation (<= 4 MiB Sanitized JSON + Markdown)
# ---------------------------------------------------------------------------


def _fmt_opt_float(val: Any, fmt: str = ".4f") -> str:
    if val is None:
        return "N/A"
    try:
        fv = float(val)
    except Exception:
        return "N/A"
    if not math.isfinite(fv):
        return "N/A"
    return format(fv, fmt)


def _build_markdown_report(report: Mapping[str, Any]) -> str:
    lines: list[str] = [
        "# Phase 1.5 (Option B(i)) Frozen-Host S/P/A Causal Diagnostic Report",
        "",
        f"- **Mode**: `{report.get('mode')}`",
        f"- **Run Profile**: `{report.get('run_profile', report.get('mode'))}`",
        f"- **Model**: `{report.get('model_id')}` (`{report.get('revision')}`)",
        f"- **16-Split Disjointness Passed**: `{report.get('disjointness_16_split', {}).get('passed')}`",
        f"- **21-Split Disjointness Passed**: `{report.get('disjointness_all_splits', {}).get('passed')}`",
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
    if "gpu_fork_parity" in report:
        par = report["gpu_fork_parity"]
        same_seg = par.get("same_segment_fork_parity", {})
        fvs = par.get("full_vs_segmented_arithmetic", {})
        lines.extend(
            [
                "## 4-Way Fork Parity Ladder",
                "",
                f"- `fork_integrity_ok`: `{par.get('fork_integrity_ok')}` | `full_segment_equivalence_ok`: `{par.get('full_segment_equivalence_ok')}` | `causal_contract_scope`: `{par.get('causal_contract_scope')}`",
                f"- `same_segment_fork_parity.passed`: `{same_seg.get('passed')}` (hidden_max={_fmt_opt_float(same_seg.get('hidden_max_abs_diff'), '.6f')}, full_cache_equal={same_seg.get('full_cache_equal')}, cache_position_observed={same_seg.get('cache_position_observed')})",
                f"- `full_vs_segmented_arithmetic.passed`: `{fvs.get('passed')}` (hidden_max={_fmt_opt_float(fvs.get('hidden_max_abs_diff'), '.6f')}, logits_max={_fmt_opt_float(fvs.get('logits_max_abs_diff'), '.6f')}, flips={fvs.get('decision_flips')})",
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
    if "per_space_rt" in report and isinstance(report["per_space_rt"], Mapping):
        lines.extend(["## Per-Space `R_t` & Pearson Summary (`F` @ `A`)", "", "| Space | n_valid / n_pairs | R_t Median | R_t IQR | Pearson r |", "|---|---:|---:|---:|---:|"])
        for sp, sp_d in report["per_space_rt"].items():
            a_d = (sp_d.get("conditions", {}) or {}).get("F", {}).get("A", {})
            lines.append(
                f"| `{sp}` | {a_d.get('n_valid_denom', 0)}/{a_d.get('n_pairs', 0)} | "
                f"{_fmt_opt_float(a_d.get('R_t_median'))} | {_fmt_opt_float(a_d.get('R_t_iqr'))} | "
                f"{_fmt_opt_float(a_d.get('reread_pearson_r'))} |"
            )
        lines.append("")
    if "donor_summary" in report:
        ds = report["donor_summary"]
        o3 = ds.get("oracle_3tier_summary", {})
        o3_ov = o3.get("overall", {}) if isinstance(o3, Mapping) else {}
        lines.extend(
            [
                "## Donor Interventions, Unchanged Fact & 3-Tier Oracle",
                "",
                f"- `intact_both_correct_acc`: `{ds.get('intact_both_correct_acc')}`",
                f"- `donor_truth_both_acc`: `{ds.get('donor_truth_both_acc')}`",
                f"- `genuine_reused_intact_F_count`: `{ds.get('genuine_reused_intact_F_count')}`",
                f"- `donor_repro_overall`: `{ds.get('donor_repro_overall')}`",
                f"- `donor_repro_when_donor_right`: `{ds.get('donor_repro_when_donor_right')}` (n={ds.get('donor_repro_when_donor_right_n')})",
                f"- `donor_repro_when_donor_wrong`: `{ds.get('donor_repro_when_donor_wrong')}` (n={ds.get('donor_repro_when_donor_wrong_n')})",
                f"- `recipient_residual_both_acc`: `{ds.get('recipient_residual_both_acc')}`",
                f"- `unchanged_fact_intact_acc`: `{ds.get('unchanged_fact_intact_acc')}`",
                f"- `unchanged_fact_after_swap_acc`: `{ds.get('unchanged_fact_after_swap_acc')}`",
                f"- `unchanged_still_correct_both_acc`: `{ds.get('unchanged_still_correct_both_acc')}`",
                f"- `unchanged_still_identical_both_rate`: `{ds.get('unchanged_still_identical_both_rate')}`",
                f"- `unchanged_still_correct_given_pre_correct`: `{ds.get('unchanged_still_correct_given_pre_correct')}`",
                f"- `local_update_claim_all`: `{ds.get('local_update_claim_all')}`",
                f"- `noop_max_abs_margin_drift`: `{ds.get('noop_max_abs_margin_drift')}`",
                f"- `oracle_tier1a_pair_acc`: `{o3_ov.get('tier1a_swap_consistent_pair_acc')}`",
                f"- `oracle_tier2_clarity_C_pair_acc`: `{o3_ov.get('tier2_clarity_C_pair_acc')}`",
                f"- `oracle_tier2_clarity_F_pair_acc`: `{o3_ov.get('tier2_clarity_F_pair_acc')}`",
                f"- `oracle_tier3_pair_acc`: `{o3_ov.get('tier3_pair_both_correct_acc')}`",
                "",
            ]
        )
    return "\n".join(lines) + "\n"


def _write_reports(
    out_dir: Path,
    report: Mapping[str, Any],
    *,
    report_basename: str = "phase1_5_host_spa_report",
) -> tuple[Path, Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    json_p = out_dir / f"{report_basename}.json"
    md_p = out_dir / f"{report_basename}.md"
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


def check_fork_integrity_ok(gpu_fork_parity: Mapping[str, Any]) -> bool:
    """Validate strict same-segment S->P->A fork integrity invariants."""
    if not (
        bool(gpu_fork_parity.get("ptrs_disjoint", False))
        and bool(gpu_fork_parity.get("storages_disjoint", False))
        and bool(gpu_fork_parity.get("root_invariant", False))
    ):
        return False
    if "same_segment_fork_parity" in gpu_fork_parity:
        ss = gpu_fork_parity.get("same_segment_fork_parity")
        if not isinstance(ss, Mapping) or not bool(ss.get("passed", False)):
            return False
        if not (
            bool(ss.get("full_cache_equal", False))
            and bool(ss.get("required_cache_fields_present", False))
            and bool(ss.get("all_finite", False))
            and bool(ss.get("cache_position_observed", False))
            and bool(ss.get("layer_mask_and_offset_ok", False))
            and bool(ss.get("order_invariant", False))
        ):
            return False
        for diff_key in (
            "hidden_max_abs_diff",
            "pre_rmsnorm_max_abs_diff",
            "logits_max_abs_diff",
            "margin_max_abs_diff",
            "full_ll_max_abs_diff",
        ):
            raw_v = ss.get(diff_key)
            if raw_v is None or isinstance(raw_v, bool):
                return False
            try:
                val = float(raw_v)
            except (TypeError, ValueError):
                return False
            if (not math.isfinite(val)) or val < 0.0 or val > 1e-5:
                return False
        raw_flips = ss.get("decision_flips")
        if not (isinstance(raw_flips, int) and not isinstance(raw_flips, bool)) or int(raw_flips) != 0:
            return False
        if "fork_integrity_ok" in gpu_fork_parity and not bool(gpu_fork_parity["fork_integrity_ok"]):
            return False
        return True
    if "fork_integrity_ok" in gpu_fork_parity:
        return bool(gpu_fork_parity["fork_integrity_ok"])
    h_d = float(gpu_fork_parity.get("hidden_max_abs_diff", float("inf")))
    l_d = float(gpu_fork_parity.get("logits_max_abs_diff", float("inf")))
    return bool(
        math.isfinite(h_d)
        and math.isfinite(l_d)
        and h_d <= 0.1
        and l_d <= 0.5
        and int(gpu_fork_parity.get("decision_flips", 0)) == 0
    )


def check_full_segment_equivalence_ok(gpu_fork_parity: Mapping[str, Any]) -> bool:
    """Validate cross-path full vs segmented arithmetic parity (unrelaxed 0.1/0.5 thresholds)."""
    if "full_vs_segmented_arithmetic" in gpu_fork_parity:
        fvs = gpu_fork_parity.get("full_vs_segmented_arithmetic") or {}
        if not bool(fvs.get("passed", False)):
            return False
        if not bool(fvs.get("all_finite", True)):
            return False
        if not bool(fvs.get("resolved_positions_match", True)):
            return False
        h_d = float(fvs.get("hidden_max_abs_diff", float("inf")))
        l_d = float(fvs.get("logits_max_abs_diff", float("inf")))
        fl = int(fvs.get("decision_flips", 0))
        if not (math.isfinite(h_d) and math.isfinite(l_d) and h_d <= 0.1 and l_d <= 0.5 and fl == 0):
            return False
        if "full_segment_equivalence_ok" in gpu_fork_parity and not bool(gpu_fork_parity["full_segment_equivalence_ok"]):
            return False
        return True
    if "full_segment_equivalence_ok" in gpu_fork_parity:
        return bool(gpu_fork_parity["full_segment_equivalence_ok"])
    h_d = float(gpu_fork_parity.get("hidden_max_abs_diff", float("inf")))
    l_d = float(gpu_fork_parity.get("logits_max_abs_diff", float("inf")))
    return bool(
        math.isfinite(h_d)
        and math.isfinite(l_d)
        and h_d <= 0.1
        and l_d <= 0.5
        and int(gpu_fork_parity.get("decision_flips", 0)) == 0
    )


def check_gpu_fork_parity_ok(gpu_fork_parity: Mapping[str, Any]) -> bool:
    """Validate strict 4-way fork parity invariants (both fork integrity and cross-path equivalence)."""
    return bool(
        check_fork_integrity_ok(gpu_fork_parity)
        and check_full_segment_equivalence_ok(gpu_fork_parity)
    )


def _run_4way_parity_check_on_qwen(
    *,
    member: Phase1_5Member,
    opp_member: Phase1_5Member,
    text_backbone: nn.Module,
    lm_head: nn.Module,
    embed_layer: nn.Module,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    text_cfg: Any | None,
    device: torch.device,
) -> dict[str, Any]:
    pre_s, post_s = format_qwen35_signal_prompt(tokenizer, member.prompt_F, enable_thinking=False)
    sp_0 = map_answer_tokens_to_4spans(tokenizer, member.gold_json, include_eos=True)
    sp_1 = map_answer_tokens_to_4spans(tokenizer, opp_member.gold_json, include_eos=True)
    ids_0, ids_1 = sp_0["token_ids"], sp_1["token_ids"]
    lcp = 0
    while lcp < min(len(ids_0), len(ids_1)) and ids_0[lcp] == ids_1[lcp]:
        lcp += 1
    tok_a = int(ids_0[lcp]) if lcp < len(ids_0) else None
    tok_b = int(ids_1[lcp]) if lcp < len(ids_1) else None
    lcp_ids = ids_0[:lcp] if lcp > 0 else _tokenize_ids(tokenizer, '{"v":1')
    with torch.inference_mode():
        pre_e = embed_layer(torch.tensor(_tokenize_ids(tokenizer, pre_s), dtype=torch.long, device=device).unsqueeze(0)).to(dtype=torch.bfloat16)
        sig_e = frontend.forward_pages(member.waveform[None, :], [member.metadata], out_dtype=torch.bfloat16).to(device=device)
        root_e = torch.cat([pre_e, sig_e], dim=1)
        root_sm = torch.zeros((1, int(root_e.shape[1])), dtype=torch.bool, device=device)
        root_sm[:, int(pre_e.shape[1]) :] = True
        suf_e = embed_layer(torch.tensor(_tokenize_ids(tokenizer, post_s), dtype=torch.long, device=device).unsqueeze(0)).to(dtype=torch.bfloat16)
        lcp_e = embed_layer(torch.tensor(lcp_ids, dtype=torch.long, device=device).unsqueeze(0)).to(dtype=torch.bfloat16)
    return verify_4way_fork_parity_ladder(
        text_backbone=text_backbone,
        lm_head=lm_head,
        root_embeds=root_e,
        root_signal_mask=root_sm,
        suffix_embeds=suf_e,
        lcp_embeds=lcp_e,
        text_config=text_cfg,
        gate_mode="frozen",
        tok_a=tok_a,
        tok_b=tok_b,
        ans_ids_0=ids_0,
        ans_ids_1=ids_1,
        embed_layer=embed_layer,
    )


def _compute_revised_u_and_unlock(
    *,
    sealed_recs: Sequence[Mapping[str, Any]],
    p_bit: bool,
    r_bit: bool,
    contract_clean: bool,
    boot_seed: int,
    run_greedy: bool,
) -> tuple[bool, dict[str, Any], dict[str, Any]]:
    strata_list = [str(r["stratum_id"]) for r in sealed_recs]
    intact_dw = [float(bool(r["cond_metrics"]["F"]["dual_win_first_div"])) for r in sealed_recs]
    anti_dw = [float(bool(r["anti_truth_donor_metrics"]["dual_win_first_div"])) for r in sealed_recs]
    st_dw = [float(bool(r.get("same_truth_dual_win", False))) for r in sealed_recs]
    empty_dw = [float(bool(r["empty_dual_win"])) for r in sealed_recs]
    shuf_dw = [float(bool(r["shuffled_dual_win"])) for r in sealed_recs]
    mis_dw = [float(bool(r["mismatched_meta_dual_win"])) for r in sealed_recs]

    boot_intact = stratified_paired_bootstrap(intact_dw, strata_list, n_boot=20_000, alpha=0.10, seed=boot_seed)
    boot_anti_empty = stratified_paired_bootstrap([a - e for a, e in zip(anti_dw, empty_dw)], strata_list, n_boot=20_000, alpha=0.10, seed=boot_seed + 2)
    boot_anti_shuf = stratified_paired_bootstrap([a - s for a, s in zip(anti_dw, shuf_dw)], strata_list, n_boot=20_000, alpha=0.10, seed=boot_seed + 5)
    boot_anti_mis = stratified_paired_bootstrap([a - m for a, m in zip(anti_dw, mis_dw)], strata_list, n_boot=20_000, alpha=0.10, seed=boot_seed + 6)
    boot_st_empty = stratified_paired_bootstrap([st - e for st, e in zip(st_dw, empty_dw)], strata_list, n_boot=20_000, alpha=0.10, seed=boot_seed + 7)

    noop_max_drift = max(
        float((r.get("noop_control") or {}).get("noop_max_abs_margin_drift", r["self_donor_max_drift"]))
        for r in sealed_recs
    )
    noop_dw_agree = all(
        bool((r.get("noop_control") or {}).get("noop_dual_win_agreement", True))
        for r in sealed_recs
    )
    noop_ok = bool(noop_max_drift < 1e-3 and noop_dw_agree)
    no_reuse = all(
        (not bool(r["anti_truth_donor_metrics"].get("reused_intact_F", False)))
        and (not bool(r.get("anti_truth_greedy_reused_intact_F", False)))
        for r in sealed_recs
    )

    u_bit = bool(
        no_reuse
        and boot_intact["lcb90"] > 0.50
        and boot_anti_empty["lcb90"] > 0.0
        and boot_anti_shuf["lcb90"] > 0.0
        and boot_anti_mis["lcb90"] > 0.0
        and boot_st_empty["lcb90"] > 0.0
        and noop_ok
    )

    donor_truth_acc = float(np.mean([int(bool(r["anti_truth_donor_truth_both_correct"])) for r in sealed_recs]))
    unch_post_acc = float(np.mean([int(bool(r["unchanged_after_swap_both_correct"])) for r in sealed_recs]))
    unch_still_acc = float(np.mean([int(bool(r.get("unchanged_still_correct_both", False))) for r in sealed_recs]))
    genuine_donor_truth_passed = bool(run_greedy and donor_truth_acc >= 0.50)
    unchanged_fact_correct_passed = bool(run_greedy and unch_post_acc >= 0.50 and unch_still_acc >= 0.50)

    u_gate_details = {
        "no_reuse": no_reuse,
        "intact_F_lcb90": boot_intact["lcb90"],
        "genuine_anti_vs_empty_lcb90": boot_anti_empty["lcb90"],
        "genuine_anti_vs_shuffled_lcb90": boot_anti_shuf["lcb90"],
        "genuine_anti_vs_mismatched_lcb90": boot_anti_mis["lcb90"],
        "same_truth_vs_empty_lcb90": boot_st_empty["lcb90"],
        "noop_ok": noop_ok,
        "noop_max_abs_margin_drift": noop_max_drift,
    }
    unlock_checks = {
        "contract_clean": bool(contract_clean),
        "p_passed": bool(p_bit),
        "r_passed": bool(r_bit),
        "u_causal_passed": bool(u_bit),
        "genuine_donor_truth_both_acc": donor_truth_acc,
        "genuine_donor_truth_passed": genuine_donor_truth_passed,
        "unchanged_after_swap_both_acc": unch_post_acc,
        "unchanged_still_correct_both_acc": unch_still_acc,
        "unchanged_fact_correct_passed": unchanged_fact_correct_passed,
        "training_unlocked": bool(
            contract_clean and p_bit and r_bit and u_bit and genuine_donor_truth_passed and unchanged_fact_correct_passed
        ),
    }
    return u_bit, u_gate_details, unlock_checks


def validate_pristine_frozen_host_model(model: nn.Module) -> None:
    """Strictly verify that a preloaded host model is 100% frozen, eval, unwrapped, and hook/grad-free."""
    from .gated_lora import PrefixLatchedLoRALinear

    if not isinstance(model, nn.Module):
        raise ValueError(f"preloaded_model must be an nn.Module, got {type(model).__name__}")
    if bool(getattr(model, "training", False)):
        raise ValueError("preloaded_model must have training=False")
    for mod_name, mod in model.named_modules():
        if isinstance(mod, PrefixLatchedLoRALinear):
            raise ValueError(f"preloaded_model contains PrefixLatchedLoRALinear at {mod_name!r}")
        if bool(getattr(mod, "training", False)):
            raise ValueError(f"preloaded_model submodule {mod_name!r} has training=True")
        if bool(getattr(mod, "gradient_checkpointing", False)):
            raise ValueError(f"preloaded_model submodule {mod_name!r} has gradient_checkpointing=True")
        mod_dict = getattr(mod, "__dict__", None)
        if isinstance(mod_dict, dict) and mod_dict.get("_gradient_checkpointing_func") is not None:
            raise ValueError(f"preloaded_model submodule {mod_name!r} still has _gradient_checkpointing_func")
        for hook_attr in ("_forward_hooks", "_forward_pre_hooks", "_backward_hooks", "_backward_pre_hooks"):
            hooks = getattr(mod, hook_attr, None)
            if hooks:
                raise ValueError(f"preloaded_model submodule {mod_name!r} has {len(hooks)} leftover {hook_attr}")
    for p_name, p in model.named_parameters():
        if bool(getattr(p, "requires_grad", False)):
            raise ValueError(f"preloaded_model parameter {p_name!r} has requires_grad=True")
        if getattr(p, "grad", None) is not None:
            raise ValueError(f"preloaded_model parameter {p_name!r} has non-None .grad")


def _compute_embed_stats(model: nn.Module) -> dict[str, Any]:
    with torch.no_grad():
        emb_w = model.get_input_embeddings().weight.detach().float()
        emb_norms = emb_w.norm(dim=-1)
        return {
            "vocab_size": int(emb_w.shape[0]),
            "hidden_size": int(emb_w.shape[1]),
            "mean_l2_norm": float(emb_norms.mean().item()),
            "median_l2_norm": float(emb_norms.median().item()),
        }


def run_phase1_5_diagnostic(
    *,
    dry_run: bool,
    output_dir: Path | str,
    mode: str = "legacy",
    split_namespace: str | None = None,
    run_profile: str | None = None,
    include_amp_secondary: bool = False,
    amp_secondary_auto: bool = False,
    max_budget_usd: float | None = None,
    rate_usd_per_s: float = PHASE1_5_DEFAULT_RATE_USD_PER_S,
    overhead_usd: float = PHASE1_5_DEFAULT_OVERHEAD_USD,
    prior_elapsed_s: float = 0.0,
    max_wall_time_s: float | None = None,
    ckpt_path: str = "",
    model_id: str = PINNED_MODEL_ID,
    revision: str = PINNED_REVISION,
    repo_root: Path | None = None,
    preloaded_model: nn.Module | None = None,
    preloaded_tokenizer: Any | None = None,
    preloaded_emb_stats: Mapping[str, Any] | None = None,
    dispatch_summary: Mapping[str, Any] | None = None,
    dispatch_assertion_path: Path | str | None = None,
    receipt_path: Path | str | None = None,
    declared_backend_pin: str = "partial_fla_only",
) -> dict[str, Any]:
    eff_mode = str(mode)
    if eff_mode not in PHASE1_5_MODES:
        raise ValueError(f"mode must be one of {PHASE1_5_MODES}, got {mode!r}")

    eff_profile = str(run_profile or eff_mode)
    if eff_profile == "dev_micro":
        eff_mode = "dev-micro"
    elif eff_profile == "clean_rerun":
        eff_mode = "clean-rerun"

    rr = (repo_root or Path(__file__).resolve().parents[2]).resolve()
    out_dir = Path(output_dir)
    if not out_dir.is_absolute():
        out_dir = rr / out_dir

    # Hard-block legacy results_phase1_5 overwrite and legacy splits in dev-micro / clean-rerun
    if eff_mode in ("dev-micro", "clean-rerun"):
        if out_dir.name == "results_phase1_5":
            raise ValueError(f"--mode {eff_mode} refuses writing to legacy directory {out_dir}")
        if split_namespace is not None and str(split_namespace) in ("phase1_5_legacy_v1", "phase1_5_sealed", "phase1_5_dev"):
            raise ValueError(f"--mode {eff_mode} hard-blocks legacy split namespace {split_namespace!r}")

    if eff_mode == "dev-micro":
        if split_namespace is not None:
            ns_low = str(split_namespace).strip().lower()
            if "sealed" in ns_low or ns_low == "phase1_5_clean_v2":
                raise ValueError(
                    f"--mode dev-micro forbids sealed/clean-rerun split namespace {split_namespace!r}"
                )
        if include_amp_secondary or amp_secondary_auto:
            raise ValueError("--mode dev-micro forbids include_amp_secondary / amp_secondary_auto")
        eff_budget = PHASE1_5_DEV_MICRO_MAX_BUDGET_USD if max_budget_usd is None else float(max_budget_usd)
        if eff_budget > PHASE1_5_DEV_MICRO_MAX_BUDGET_USD + 1e-12:
            raise ValueError(f"--mode dev-micro requires max_budget_usd <= {PHASE1_5_DEV_MICRO_MAX_BUDGET_USD:.2f}, got {eff_budget}")
        eff_wall = PHASE1_5_DEV_MICRO_MAX_WALL_S if max_wall_time_s is None else float(max_wall_time_s)
        if eff_wall > PHASE1_5_DEV_MICRO_MAX_WALL_S + 1e-9:
            raise ValueError(f"--mode dev-micro requires max_wall_time_s <= {PHASE1_5_DEV_MICRO_MAX_WALL_S}, got {eff_wall}")
        report_basename = "phase1_5_dev_micro_report"
        eff_ns = str(split_namespace or "phase1_5_v2_dev_micro")
    elif eff_mode == "clean-rerun":
        eff_budget = PHASE1_5_DEFAULT_MAX_BUDGET_USD if max_budget_usd is None else float(max_budget_usd)
        eff_wall = max_wall_time_s
        report_basename = "phase1_5_host_spa_report"
        eff_ns = str(split_namespace or "phase1_5_clean_v2")
    else:
        eff_budget = PHASE1_5_DEFAULT_MAX_BUDGET_USD if max_budget_usd is None else float(max_budget_usd)
        eff_wall = max_wall_time_s
        report_basename = "phase1_5_host_spa_report"
        eff_ns = str(split_namespace or "phase1_5_legacy_v1")

    if preloaded_model is not None:
        if preloaded_tokenizer is None:
            raise ValueError("preloaded_model requires preloaded_tokenizer")
        validate_pristine_frozen_host_model(preloaded_model)

    t_start = time.monotonic() - max(0.0, float(prior_elapsed_s))
    ledger = BudgetLedger(
        max_budget_usd=eff_budget,
        rate_usd_per_s=rate_usd_per_s,
        overhead_usd=overhead_usd,
        max_wall_time_s=eff_wall,
    )
    stage_timings_s: dict[str, float] = {}
    t_stage_prev = time.monotonic()

    def _mark_stage(stage_name: str) -> float:
        nonlocal t_stage_prev
        now = time.monotonic()
        elapsed = max(0.0, now - t_start)
        dt_s = max(0.0, now - t_stage_prev)
        t_stage_prev = now
        stage_timings_s[stage_name] = round(elapsed, 3)
        print(f"[PHASE1.5] stage={stage_name} elapsed_s={elapsed:.2f} dt_s={dt_s:.2f}", flush=True)
        return elapsed

    # ------------------------------------------------------------------
    # Dedicated --mode dev-micro path (no sealed split, no P1 probe fit)
    # ------------------------------------------------------------------
    if eff_mode == "dev-micro":
        dev_cal_panel = generate_phase1_5_frequency_suite("phase1_5_v2_dev", num_pairs=4)
        dev_micro_panel = generate_phase1_5_frequency_suite("phase1_5_v2_dev_micro", num_pairs=PHASE1_5_DEV_MICRO_PAIRS)
        disjoint_all = verify_phase1_5_all_split_disjointness(
            v2_dev_panel=dev_cal_panel,
            v2_dev_micro_panel=dev_micro_panel,
        )
        if not disjoint_all["passed"]:
            raise RuntimeError(f"21-split zero-leakage check failed: {disjoint_all}")

        if dry_run:
            fe_cpu = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
            p0_micro = evaluate_dsp_references_for_suite(dev_micro_panel.phase1_suite_view, fe_cpu, batch_size=32)
            est_cal_s = PHASE1_5_EST_SEC_PER_PAIR_CAL * float(len(dev_cal_panel.pairs))
            est_eval_s = PHASE1_5_EST_SEC_PER_PAIR_PRIMARY * float(len(dev_micro_panel.pairs))
            allow_cal, proj_cal = ledger.can_start_batch("dev_micro_cal", elapsed_s=time.monotonic() - t_start, est_batch_s=est_cal_s)
            allow_eval, proj_eval = ledger.can_start_batch("dev_micro_eval", elapsed_s=est_cal_s, est_batch_s=est_eval_s)
            prov_dry = collect_phase1_5_provenance(
                repo_root=rr,
                model_id=model_id,
                revision=revision,
                split_namespace=eff_ns,
                dev_split="phase1_5_v2_dev_micro",
                shuffle_seed=PHASE1_5_V2_SHUFFLE_SEED,
                bootstrap_seed=PHASE1_5_V2_BOOTSTRAP_SEED,
                filler_seed=PHASE1_5_V2_FILLER_SEED,
                probe_fit_seed=PHASE1_5_V2_PROBE_FIT_SEED,
                donor_seed=PHASE1_5_V2_DONOR_SEED,
                panels=(dev_cal_panel, dev_micro_panel),
                dispatch_summary=dispatch_summary,
                dispatch_assertion_path=dispatch_assertion_path,
                declared_backend_pin=declared_backend_pin,
                enforce_runtime_pins=False,
            )
            p0_ok_dry = bool(p0_micro["raw_dsp_acc"] >= 0.95 and p0_micro["bf16_inversion_drop_pp"] <= 2.0)
            pru_dry = {
                "pru_code": "NOT_EVALUATED",
                "pru_evaluated": False,
                "pru_skip_reason": "dev-micro dry_run does not evaluate sealed split or P/R/U table",
                "P": None,
                "R": None,
                "U": None,
                "p0_passed": p0_ok_dry,
                "raw_dsp_passed": bool(p0_micro["raw_dsp_acc"] >= 0.95),
                "bf16_inv_passed": bool(p0_micro["bf16_inversion_drop_pp"] <= 2.0),
                "contract_clean": None,
                "gate_verdict": "DRY_RUN_READY",
                "diagnosis": "dev-micro dry run verified split zero-leakage, provenance, and P0/budget estimates.",
                "next_action": "Run --mode dev-micro --gpu-run to verify contract, positive controls, and emit receipt.",
            }
            cr_est_wall_s = 200.0 + PHASE1_5_EST_SEC_PER_PAIR_PRIMARY * 48.0 + 180.0
            report = {
                "schema": "phase1_5_dev_micro_report_v1",
                "mode": "dry_run",
                "run_profile": "dev-micro",
                "split_namespace": eff_ns,
                "sealed_split": None,
                "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "model_id": model_id,
                "revision": revision,
                "repo_rel": repo_rel_posix(out_dir, rr) if out_dir.is_relative_to(rr) else out_dir.name,
                "provenance": prov_dry,
                "disjointness_all_splits": disjoint_all,
                "panel_counts": {
                    "dev_cal_pairs": len(dev_cal_panel.pairs),
                    "dev_micro_pairs": len(dev_micro_panel.pairs),
                    "sealed_freq_pairs": 0,
                    "amp_secondary_planned": False,
                },
                "p0_micro_dry": p0_micro,
                "budget_projections": {
                    "cal_allowed": allow_cal,
                    "cal_proj_usd": proj_cal,
                    "eval_allowed": allow_eval,
                    "eval_proj_usd": proj_eval,
                    "clean_rerun_est_wall_s": round(cr_est_wall_s, 1),
                    "clean_rerun_est_usd": round(ledger.current_cost(cr_est_wall_s), 4),
                    "clean_rerun_wall_cap_s": PHASE1_5_CLEAN_RERUN_WALL_CAP_S,
                    "clean_rerun_budget_cap_usd": PHASE1_5_DEFAULT_MAX_BUDGET_USD,
                },
                "pru_decision": pru_dry,
                "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
            }
            _write_reports(out_dir, report, report_basename=report_basename)
            return report

        device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
        if device.type != "cuda":
            raise RuntimeError("--gpu-run requires CUDA BF16 GPU")
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False

        resolved_ckpt = Path(ckpt_path) if ckpt_path.strip() else resolve_stage14b_checkpoint(repo_root=rr)
        frontend, fe_meta = load_stage14b_frontend_checkpoint(
            resolved_ckpt, expected_sha256=STAGE14B_EXPECTED_SHA256, device=device, freeze_all=True
        )
        if preloaded_model is not None:
            model = preloaded_model
            tokenizer = preloaded_tokenizer
            emb_stats = dict(preloaded_emb_stats) if preloaded_emb_stats is not None else _compute_embed_stats(model)
        else:
            model, tokenizer, emb_stats = _load_frozen_qwen35(model_id=model_id, revision=revision, device=device)
        model.eval()
        text_backbone = model.model.language_model
        lm_head = model.lm_head
        embed_layer = model.get_input_embeddings()
        text_cfg = getattr(getattr(model, "config", None), "text_config", None)
        provenance = collect_phase1_5_provenance(
            repo_root=rr,
            model_id=model_id,
            revision=revision,
            frontend_meta=fe_meta,
            emb_stats=emb_stats,
            tokenizer=tokenizer,
            model=model,
            split_namespace=eff_ns,
            dev_split="phase1_5_v2_dev_micro",
            shuffle_seed=PHASE1_5_V2_SHUFFLE_SEED,
            bootstrap_seed=PHASE1_5_V2_BOOTSTRAP_SEED,
            filler_seed=PHASE1_5_V2_FILLER_SEED,
            probe_fit_seed=PHASE1_5_V2_PROBE_FIT_SEED,
            donor_seed=PHASE1_5_V2_DONOR_SEED,
            panels=(dev_cal_panel, dev_micro_panel),
            dispatch_summary=dispatch_summary,
            dispatch_assertion_path=dispatch_assertion_path,
            declared_backend_pin=declared_backend_pin,
            enforce_runtime_pins=True,
            require_dispatch_observation=bool(
                declared_backend_pin and hasattr(model, "parameters") and any(getattr(p, "is_cuda", False) for p in model.parameters())
            ),
        )
        _mark_stage("host_ready")

        p0_micro = evaluate_dsp_references_for_suite(dev_micro_panel.phase1_suite_view, frontend, batch_size=32)
        _mark_stage("p0_micro")
        gpu_fork_parity = _run_4way_parity_check_on_qwen(
            member=dev_micro_panel.pairs[0].member_0,
            opp_member=dev_micro_panel.pairs[0].member_1,
            text_backbone=text_backbone,
            lm_head=lm_head,
            embed_layer=embed_layer,
            frontend=frontend,
            tokenizer=tokenizer,
            text_cfg=text_cfg,
            device=device,
        )
        fork_integrity_ok = check_fork_integrity_ok(gpu_fork_parity)
        full_seg_eq_ok = check_full_segment_equivalence_ok(gpu_fork_parity)
        gpu_fork_parity["fork_integrity_ok"] = fork_integrity_ok
        gpu_fork_parity["full_segment_equivalence_ok"] = full_seg_eq_ok
        gpu_fork_parity["causal_contract_scope"] = str(
            gpu_fork_parity.get("causal_contract_scope")
            or ("cross_path_equivalent" if (fork_integrity_ok and full_seg_eq_ok) else ("segmented_path_only" if fork_integrity_ok else "invalid"))
        )
        gpu_fork_parity_ok = check_gpu_fork_parity_ok(gpu_fork_parity)
        gpu_fork_parity["passed"] = gpu_fork_parity_ok
        _mark_stage("4way_fork_parity")

        ok_cal, proj_cal = ledger.can_start_batch(
            "dev_micro_cal",
            elapsed_s=time.monotonic() - t_start,
            est_batch_s=PHASE1_5_EST_SEC_PER_PAIR_PRIMARY * float(len(dev_cal_panel.pairs)),
        )
        if not ok_cal:
            out_dir.mkdir(parents=True, exist_ok=True)
            write_phase1_sanitized_json(
                out_dir / "dev_micro_preflight_snapshot.json",
                {
                    "schema": "phase1_5_dev_micro_preflight_snapshot_v1",
                    "mode": "gpu_run",
                    "run_profile": eff_mode,
                    "split_namespace": eff_ns,
                    "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                    "abort_stage": "dev_micro_cal",
                    "p0_micro": p0_micro,
                    "gpu_fork_parity": gpu_fork_parity,
                    "cal_wall_s": None,
                    "cal_projected_usd": round(float(proj_cal), 6),
                    "stage_timings_s": dict(stage_timings_s),
                    "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
                },
            )
            raise RuntimeError("BudgetLedger aborted before dev_micro_cal batch")
        t_cal0 = time.monotonic()
        cal_recs = [
            _evaluate_pair_on_host(
                pair=p, text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
                frontend=frontend, tokenizer=tokenizer, text_config=text_cfg, device=device,
                embed_dtype=torch.bfloat16, gate_mode="frozen", run_greedy=False, amp_routing_mode="none",
            )
            for p in dev_cal_panel.pairs
        ]
        cal_wall_s = max(0.0, time.monotonic() - t_cal0)
        _mark_stage("dev_micro_cal")
        probe_bundle = fit_per_space_probe_directions(cal_recs, suffix_cond="F")
        _mark_stage("probe_fit")

        cal_sec_per_pair = cal_wall_s / max(1, len(dev_cal_panel.pairs))
        est_eval_sec_per_pair = max(PHASE1_5_EST_SEC_PER_PAIR_PRIMARY, cal_sec_per_pair * 1.35)
        est_eval_s = est_eval_sec_per_pair * float(len(dev_micro_panel.pairs))
        ok_eval, proj_eval = ledger.can_start_batch(
            "dev_micro_eval",
            elapsed_s=time.monotonic() - t_start,
            est_batch_s=est_eval_s,
        )
        out_dir.mkdir(parents=True, exist_ok=True)
        write_phase1_sanitized_json(
            out_dir / "dev_micro_preflight_snapshot.json",
            {
                "schema": "phase1_5_dev_micro_preflight_snapshot_v1",
                "mode": "gpu_run",
                "run_profile": eff_mode,
                "split_namespace": eff_ns,
                "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "p0_micro": p0_micro,
                "gpu_fork_parity": gpu_fork_parity,
                "cal_wall_s": round(cal_wall_s, 3),
                "cal_sec_per_pair": round(cal_sec_per_pair, 3),
                "est_eval_sec_per_pair": round(est_eval_sec_per_pair, 3),
                "est_eval_batch_s": round(est_eval_s, 3),
                "eval_allowed": bool(ok_eval),
                "eval_projected_usd": round(float(proj_eval), 6),
                "stage_timings_s": dict(stage_timings_s),
                "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
            },
        )
        if not ok_eval:
            raise RuntimeError("BudgetLedger aborted before dev_micro_eval batch")
        t_eval0 = time.monotonic()
        micro_recs: list[dict[str, Any]] = []
        for p in dev_micro_panel.pairs:
            micro_recs.append(
                _evaluate_pair_on_host(
                    pair=p, text_backbone=text_backbone, lm_head=lm_head, embed_layer=embed_layer,
                    frontend=frontend, tokenizer=tokenizer, text_config=text_cfg, device=device,
                    embed_dtype=torch.bfloat16, gate_mode="frozen", run_greedy=True, amp_routing_mode="none",
                )
            )
            if torch.cuda.is_available():
                torch.cuda.empty_cache()
        eval_wall_s = max(0.0, time.monotonic() - t_eval0)
        _mark_stage("dev_micro_eval")

        rt_results = evaluate_per_space_rt(micro_recs, probe_bundle)
        donor_summary = aggregate_donor_and_control_metrics(micro_recs)
        fcn_audits_ok = all(
            bool((r.get("fcn_audit") or {}).get("equal_length_verified", True))
            and bool((r.get("fcn_audit") or {}).get("role_end_aligned", True))
            for r in micro_recs
        )
        contract_clean = bool(
            fork_integrity_ok
            and donor_summary["noop_max_abs_margin_drift"] < 1e-3
            and donor_summary["genuine_reused_intact_F_count"] == 0
            and donor_summary["genuine_greedy_reused_count"] == 0
            and fcn_audits_ok
            and all(bool(r["kv_bit_identical_across_S_P_A"]) for r in micro_recs)
        )
        o3_sum = donor_summary.get("oracle_3tier_summary") or {}
        o3_ov = o3_sum.get("overall", {}) if isinstance(o3_sum, Mapping) else {}
        bpe_disc = o3_sum.get("bpe_disclosure", {}) if isinstance(o3_sum, Mapping) else {}
        n_or_pairs = int(o3_sum.get("n_pairs", 0) or 0)

        tier1_ok = bool(o3_ov.get("tier1a_swap_consistent_pair_acc", 0.0) >= 0.75)
        t1b_no_bpe = (int(bpe_disc.get("bpe_cross_sign_merge_count", 0)) == 0) if ("bpe_cross_sign_merge_count" in bpe_disc) else False
        t1b_eq_signed = (
            int(bpe_disc.get("signed_equal_token_length_pair_count", 0)) == n_or_pairs and n_or_pairs > 0
            if "signed_equal_token_length_pair_count" in bpe_disc
            else False
        )
        t1b_signed_acc = float(o3_ov.get("tier1b_signed_dual_order_pair_acc", 0.0) or 0.0)
        t1b_full_ll_acc = float(o3_ov.get("tier1b_full_ll_pair_acc", 0.0) or 0.0)
        tier1b_ok = bool(t1b_no_bpe and t1b_eq_signed and t1b_signed_acc >= 0.75 and t1b_full_ll_acc >= 0.75)
        tier3_ok = bool(
            float(o3_ov.get("tier3_schema_valid_rate", 0.0) or 0.0) >= 0.75
            and float(o3_ov.get("tier3_pair_both_correct_acc", 0.0) or 0.0) >= 0.75
        )
        dev_invariant_baseline_ok = bool(donor_summary.get("dev_invariant_baseline_ok", False))
        genuine_donor_executed = bool(
            donor_summary["genuine_reused_intact_F_count"] == 0
            and donor_summary["genuine_greedy_reused_count"] == 0
        )

        final_elapsed_s = max(0.0, time.monotonic() - t_start)
        within_budget_and_wall = bool(
            ledger.current_cost(final_elapsed_s) <= eff_budget + 1e-12
            and (eff_wall is None or final_elapsed_s <= eff_wall + 1e-9)
        )
        eval_sec_per_pair_meas = eval_wall_s / max(1, len(dev_micro_panel.pairs))
        cr_eval_rate_s = max(PHASE1_5_EST_SEC_PER_PAIR_PRIMARY, eval_sec_per_pair_meas)
        cold_reserve_s = max(180.0, float(stage_timings_s.get("4way_fork_parity", 200.0)))
        cr_proj_wall_s = cold_reserve_s + cr_eval_rate_s * 48.0 + 180.0
        cr_proj_cost_usd = float(overhead_usd) + cr_proj_wall_s * float(rate_usd_per_s)
        clean_rerun_budget_ok = bool(
            cr_proj_wall_s <= PHASE1_5_CLEAN_RERUN_WALL_CAP_S
            and cr_proj_cost_usd <= PHASE1_5_DEFAULT_MAX_BUDGET_USD
        )
        provenance_ok = bool(provenance.get("provenance_ok", False))

        ready_for_clean_rerun = bool(
            provenance_ok
            and contract_clean
            and tier1_ok
            and tier1b_ok
            and tier3_ok
            and dev_invariant_baseline_ok
            and genuine_donor_executed
            and within_budget_and_wall
            and clean_rerun_budget_ok
        )
        dev_micro_gates = {
            "provenance_ok": provenance_ok,
            "fork_integrity_ok": fork_integrity_ok,
            "full_segment_equivalence_ok": full_seg_eq_ok,
            "causal_contract_scope": gpu_fork_parity["causal_contract_scope"],
            "contract_clean": contract_clean,
            "tier1a_oracle_passed": tier1_ok,
            "tier1b_oracle_passed": tier1b_ok,
            "tier3_oracle_passed": tier3_ok,
            "dev_invariant_baseline_ok": dev_invariant_baseline_ok,
            "genuine_donor_executed": genuine_donor_executed,
            "within_budget_and_wall": within_budget_and_wall,
            "clean_rerun_budget_ok": clean_rerun_budget_ok,
            "clean_rerun_proj_wall_s": round(cr_proj_wall_s, 1),
            "clean_rerun_proj_usd": round(cr_proj_cost_usd, 4),
            "ready_for_clean_rerun": ready_for_clean_rerun,
        }
        p0_ok_micro = bool(p0_micro["raw_dsp_acc"] >= 0.95 and p0_micro["bf16_inversion_drop_pp"] <= 2.0)
        gate_verdict = (
            "READY_FOR_CLEAN_RERUN"
            if ready_for_clean_rerun
            else "FIX_ORACLE_AND_CONTRACT_BEFORE_CLEAN_RERUN"
        )
        pru_micro = {
            "pru_code": "NOT_EVALUATED",
            "pru_evaluated": False,
            "pru_skip_reason": "dev-micro mode validates dev contract, oracle, and invariant controls only (no sealed split, no P/R/U lookup)",
            "P": None,
            "R": None,
            "U": None,
            "p0_passed": p0_ok_micro,
            "raw_dsp_passed": bool(p0_micro["raw_dsp_acc"] >= 0.95),
            "bf16_inv_passed": bool(p0_micro["bf16_inversion_drop_pp"] <= 2.0),
            "contract_clean": contract_clean,
            "fork_integrity_ok": fork_integrity_ok,
            "full_segment_equivalence_ok": full_seg_eq_ok,
            "causal_contract_scope": gpu_fork_parity["causal_contract_scope"],
            "gate_verdict": gate_verdict,
            "diagnosis": (
                "All dev-micro contract, provenance, oracle positive controls, invariant baseline, and budget checks passed."
                if ready_for_clean_rerun
                else "One or more dev-micro readiness gates failed; see dev_micro_gates."
            ),
            "next_action": (
                "Launch --mode clean-rerun --gpu-run with the emitted dev_micro_ready_receipt.json."
                if ready_for_clean_rerun
                else "Fix failing oracle/contract/invariant gates in dev-micro before clean-rerun."
            ),
        }
        eff_receipt_target = Path(receipt_path) if receipt_path is not None else (out_dir / PHASE1_5_DEFAULT_RECEIPT_FILENAME)
        eff_receipt_out = write_dev_micro_ready_receipt(
            eff_receipt_target,
            mode="gpu_run",
            ready_for_clean_rerun=ready_for_clean_rerun,
            gate_verdict=gate_verdict,
            dev_micro_gates=dev_micro_gates,
            provenance=provenance,
            measured_timings={
                "cal_wall_s": round(cal_wall_s, 3),
                "eval_wall_s": round(eval_wall_s, 3),
                "cal_sec_per_pair": round(cal_sec_per_pair, 3),
                "eval_sec_per_pair": round(eval_sec_per_pair_meas, 3),
                "stage_timings_s": dict(stage_timings_s),
                "fork_integrity_ok": fork_integrity_ok,
                "full_segment_equivalence_ok": full_seg_eq_ok,
                "causal_contract_scope": gpu_fork_parity["causal_contract_scope"],
            },
        )
        _mark_stage("report_written")
        report = {
            "schema": "phase1_5_dev_micro_report_v1",
            "mode": "gpu_run",
            "run_profile": "dev-micro",
            "split_namespace": eff_ns,
            "sealed_split": None,
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "model_id": model_id,
            "revision": revision,
            "frontend_meta": fe_meta,
            "emb_stats": emb_stats,
            "provenance": provenance,
            "receipt_path": str(eff_receipt_out),
            "disjointness_all_splits": disjoint_all,
            "p0_micro": p0_micro,
            "gpu_fork_parity": gpu_fork_parity,
            "per_space_rt": rt_results,
            "donor_summary": donor_summary,
            "dev_micro_gates": dev_micro_gates,
            "pru_decision": pru_micro,
            "cal_wall_s": round(cal_wall_s, 3),
            "eval_wall_s": round(eval_wall_s, 3),
            "stage_timings_s": dict(stage_timings_s),
            "micro_pair_records": [_strip_heavy_states(r) for r in micro_recs],
            "budget_ledger": ledger.to_dict(final_elapsed_s=final_elapsed_s),
        }
        _write_reports(out_dir, report, report_basename=report_basename)
        return report

    # ------------------------------------------------------------------
    # Full Phase 1.5 path: --mode clean-rerun (v2 splits) or --mode legacy
    # ------------------------------------------------------------------
    if eff_mode == "clean-rerun":
        dev_split, sealed_split, ptrain_split = "phase1_5_v2_dev", "phase1_5_v2_sealed", "phase1_5_v2_probe_train"
        boot_seed = PHASE1_5_V2_BOOTSTRAP_SEED
    else:
        dev_split, sealed_split, ptrain_split = "phase1_5_dev", "phase1_5_sealed", "phase1_5_probe_train"
        boot_seed = PHASE1_5_BOOTSTRAP_SEED

    dev_freq = generate_phase1_5_frequency_suite(dev_split)
    sealed_freq = generate_phase1_5_frequency_suite(sealed_split)
    disjoint_res = verify_phase1_5_16_split_disjointness()
    disjoint_all = verify_phase1_5_all_split_disjointness(
        **({"v2_dev_panel": dev_freq, "v2_sealed_panel": sealed_freq} if eff_mode == "clean-rerun" else {"dev_panel": dev_freq, "sealed_panel": sealed_freq})
    )
    if not disjoint_res["passed"] or not disjoint_all["passed"]:
        raise RuntimeError(f"Zero-leakage check failed: 16={disjoint_res['passed']}, all={disjoint_all['passed']}")

    for p in (*dev_freq.pairs, *sealed_freq.pairs):
        if p.freq_pair_type == "same_sign":
            nu0, nu1 = float(p.member_0.target_value), float(p.member_1.target_value)
            assert (nu0 > 0) == (nu1 > 0) and abs(nu0 - nu1) > _SAME_SIGN_MIN_DELTA_NU

    eff_receipt_path = (
        Path(receipt_path)
        if receipt_path is not None
        else (rr / "research" / "stage14_open_signal" / "results_phase1_5_dev_micro" / PHASE1_5_DEFAULT_RECEIPT_FILENAME)
    )
    pre_provenance = collect_phase1_5_provenance(
        repo_root=rr,
        model_id=model_id,
        revision=revision,
        split_namespace=eff_ns,
        dev_split=dev_split,
        sealed_split=sealed_split,
        probe_train_split=ptrain_split,
        shuffle_seed=(PHASE1_5_V2_SHUFFLE_SEED if eff_mode == "clean-rerun" else PHASE1_5_SHUFFLE_SEED),
        bootstrap_seed=boot_seed,
        filler_seed=(PHASE1_5_V2_FILLER_SEED if eff_mode == "clean-rerun" else PHASE1_5_FILLER_SEED),
        probe_fit_seed=(PHASE1_5_V2_PROBE_FIT_SEED if eff_mode == "clean-rerun" else PHASE1_5_PROBE_FIT_SEED),
        donor_seed=(PHASE1_5_V2_DONOR_SEED if eff_mode == "clean-rerun" else PHASE1_5_DONOR_SEED),
        panels=(dev_freq, sealed_freq),
        dispatch_summary=dispatch_summary,
        dispatch_assertion_path=dispatch_assertion_path,
        declared_backend_pin=declared_backend_pin,
        enforce_runtime_pins=False,
    )
    receipt_gate: dict[str, Any] | None = None
    if eff_mode == "clean-rerun":
        receipt_gate = verify_clean_rerun_receipt(
            eff_receipt_path,
            current_provenance=pre_provenance,
        )
        if (not dry_run) and (not receipt_gate["passed"]):
            raise RuntimeError(
                f"clean-rerun blocked until dev_micro_ready_receipt passes ({eff_receipt_path}): "
                f"{receipt_gate.get('reason')}"
            )

    if dry_run:
        fe_cpu = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
        p0_cpu = evaluate_p0_and_host_free_p1(
            dev_panel=dev_freq,
            sealed_panel=sealed_freq,
            frontend=fe_cpu,
            run_stress=False,
            dry_run_mode=True,
            probe_train_split=ptrain_split,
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
            "run_profile": eff_mode,
            "split_namespace": eff_ns,
            "sealed_split": sealed_split,
            "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "model_id": model_id,
            "revision": revision,
            "repo_rel": repo_rel_posix(out_dir, rr) if out_dir.is_relative_to(rr) else out_dir.name,
            "provenance": pre_provenance,
            "receipt_gate": receipt_gate,
            "disjointness_16_split": disjoint_res,
            "disjointness_all_splits": disjoint_all,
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
        _write_reports(out_dir, report, report_basename=report_basename)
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
    if preloaded_model is not None:
        model = preloaded_model
        tokenizer = preloaded_tokenizer
        emb_stats = dict(preloaded_emb_stats) if preloaded_emb_stats is not None else _compute_embed_stats(model)
    else:
        model, tokenizer, emb_stats = _load_frozen_qwen35(model_id=model_id, revision=revision, device=device)
    model.eval()
    text_backbone = model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()
    text_cfg = getattr(getattr(model, "config", None), "text_config", None)
    provenance = collect_phase1_5_provenance(
        repo_root=rr,
        model_id=model_id,
        revision=revision,
        frontend_meta=fe_meta,
        emb_stats=emb_stats,
        tokenizer=tokenizer,
        model=model,
        split_namespace=eff_ns,
        dev_split=dev_split,
        sealed_split=sealed_split,
        probe_train_split=ptrain_split,
        shuffle_seed=(PHASE1_5_V2_SHUFFLE_SEED if eff_mode == "clean-rerun" else PHASE1_5_SHUFFLE_SEED),
        bootstrap_seed=boot_seed,
        filler_seed=(PHASE1_5_V2_FILLER_SEED if eff_mode == "clean-rerun" else PHASE1_5_FILLER_SEED),
        probe_fit_seed=(PHASE1_5_V2_PROBE_FIT_SEED if eff_mode == "clean-rerun" else PHASE1_5_PROBE_FIT_SEED),
        donor_seed=(PHASE1_5_V2_DONOR_SEED if eff_mode == "clean-rerun" else PHASE1_5_DONOR_SEED),
        panels=(dev_freq, sealed_freq),
        dispatch_summary=dispatch_summary,
        dispatch_assertion_path=dispatch_assertion_path,
        declared_backend_pin=declared_backend_pin,
        enforce_runtime_pins=True,
        require_dispatch_observation=bool(
            declared_backend_pin and hasattr(model, "parameters") and any(getattr(p, "is_cuda", False) for p in model.parameters())
        ),
    )
    if eff_mode == "clean-rerun":
        receipt_gate = verify_clean_rerun_receipt(
            eff_receipt_path,
            current_provenance=provenance,
            check_current_tf32=True,
        )
        if not receipt_gate["passed"]:
            raise RuntimeError(
                f"clean-rerun blocked after model/provenance load ({eff_receipt_path}): "
                f"{receipt_gate.get('reason')}"
            )
    _mark_stage("host_ready")

    p0_p1_res = evaluate_p0_and_host_free_p1(
        dev_panel=dev_freq,
        sealed_panel=sealed_freq,
        frontend=frontend,
        run_stress=True,
        probe_train_split=ptrain_split,
    )
    _mark_stage("p0_p1")

    gpu_fork_parity = _run_4way_parity_check_on_qwen(
        member=dev_freq.pairs[0].member_0,
        opp_member=dev_freq.pairs[0].member_1,
        text_backbone=text_backbone,
        lm_head=lm_head,
        embed_layer=embed_layer,
        frontend=frontend,
        tokenizer=tokenizer,
        text_cfg=text_cfg,
        device=device,
    )
    _mark_stage("4way_fork_parity")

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
    _mark_stage("dev_eval")

    probe_bundle = fit_per_space_probe_directions(dev_recs, suffix_cond="F")
    _mark_stage("probe_fit")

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
                "run_profile": eff_mode,
                "split_namespace": eff_ns,
                "sealed_split": sealed_split,
                "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "model_id": model_id,
                "revision": revision,
                "frontend_meta": fe_meta,
                "emb_stats": emb_stats,
                "disjointness_16_split": disjoint_res,
                "disjointness_all_splits": disjoint_all,
                "p0_p1": p0_p1_res,
                "gpu_fork_parity": gpu_fork_parity,
                "dev_wall_s": round(dev_wall_s, 3),
                "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
            }
            _write_reports(out_dir, report, report_basename=report_basename)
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
    _mark_stage("sealed_eval")

    rt_results = evaluate_per_space_rt(sealed_recs, probe_bundle)
    donor_summary = aggregate_donor_and_control_metrics(sealed_recs)

    strata_list = [r["stratum_id"] for r in sealed_recs]
    sealed_cond_summary: dict[str, Any] = {}
    for cond in ("F", "C", "N"):
        dw = [float(bool(r["cond_metrics"][cond]["dual_win_first_div"])) for r in sealed_recs]
        bpos = [float(bool(r["cond_metrics"][cond]["full_ll_both_pos"])) for r in sealed_recs]
        nll = [0.5 * (float(r["cond_metrics"][cond]["val_span_nll_mean_0"]) + float(r["cond_metrics"][cond]["val_span_nll_mean_1"])) for r in sealed_recs]
        not_phys = sum(int(not bool(r["cond_metrics"][cond]["is_physical_first_div"])) for r in sealed_recs)
        boot_dw = stratified_paired_bootstrap(dw, strata_list, n_boot=20_000, alpha=0.10, seed=boot_seed)
        sealed_cond_summary[cond] = {
            "dual_win_first_div_acc": boot_dw["mean"],
            "dual_win_first_div_lcb90": boot_dw["lcb90"],
            "full_ll_both_pos_acc": float(np.mean(bpos)),
            "val_span_nll_mean": float(np.mean(nll)),
            "first_div_not_physical_count": int(not_phys),
        }

    best_r_acc = max(
        float(rt_results[sp]["conditions"]["F"]["A"]["reread_sign_acc"])
        for sp in PHASE1_5_STATE_SPACES
    )
    r_bit = bool(best_r_acc >= 0.75)

    fork_integrity_ok = check_fork_integrity_ok(gpu_fork_parity)
    full_seg_eq_ok = check_full_segment_equivalence_ok(gpu_fork_parity)
    gpu_fork_parity["fork_integrity_ok"] = fork_integrity_ok
    gpu_fork_parity["full_segment_equivalence_ok"] = full_seg_eq_ok
    gpu_fork_parity["causal_contract_scope"] = str(
        gpu_fork_parity.get("causal_contract_scope")
        or ("cross_path_equivalent" if (fork_integrity_ok and full_seg_eq_ok) else ("segmented_path_only" if fork_integrity_ok else "invalid"))
    )
    gpu_fork_parity_ok = check_gpu_fork_parity_ok(gpu_fork_parity)
    gpu_fork_parity["passed"] = gpu_fork_parity_ok
    fcn_audits_ok = all(
        bool((r.get("fcn_audit") or {}).get("equal_length_verified", True))
        and bool((r.get("fcn_audit") or {}).get("role_end_aligned", True))
        for r in sealed_recs
    )
    contract_clean = bool(
        fork_integrity_ok
        and donor_summary["noop_max_abs_margin_drift"] < 1e-3
        and donor_summary["genuine_reused_intact_F_count"] == 0
        and donor_summary["genuine_greedy_reused_count"] == 0
        and fcn_audits_ok
        and all(bool(r["kv_bit_identical_across_S_P_A"]) for r in sealed_recs)
    )

    p_bit = bool(p0_p1_res["p1_host_free"]["p_bit"])
    u_bit, u_gate_details, training_unlock_checks = _compute_revised_u_and_unlock(
        sealed_recs=sealed_recs,
        p_bit=p_bit,
        r_bit=r_bit,
        contract_clean=contract_clean,
        boot_seed=boot_seed,
        run_greedy=run_sealed_greedy,
    )
    training_unlock_checks["fork_integrity_ok"] = fork_integrity_ok
    training_unlock_checks["full_segment_equivalence_ok"] = full_seg_eq_ok
    training_unlock_checks["causal_contract_scope"] = gpu_fork_parity["causal_contract_scope"]
    training_unlock_checks["sealed_greedy_evaluated"] = bool(run_sealed_greedy)

    fcn_pat = interpret_fcn_pattern(
        r_f=max(float(rt_results[sp]["conditions"]["F"]["A"]["reread_sign_acc"]) for sp in PHASE1_5_STATE_SPACES),
        r_c=max(float(rt_results[sp]["conditions"]["C"]["A"]["reread_sign_acc"]) for sp in PHASE1_5_STATE_SPACES),
        r_n=max(float(rt_results[sp]["conditions"]["N"]["A"]["reread_sign_acc"]) for sp in PHASE1_5_STATE_SPACES),
        u_f=sealed_cond_summary["F"]["dual_win_first_div_acc"],
        u_c=sealed_cond_summary["C"]["dual_win_first_div_acc"],
        u_n=sealed_cond_summary["N"]["dual_win_first_div_acc"],
    )
    pru_res = evaluate_pru_decision_table(
        p_bit=p_bit,
        r_bit=r_bit,
        u_bit=u_bit,
        p0_passed=bool(p0_p1_res["p0_passed"]),
        raw_dsp_passed=bool(p0_p1_res["raw_dsp_passed"]),
        bf16_inv_passed=bool(p0_p1_res["bf16_inv_passed"]),
        contract_clean=contract_clean,
        fcn_pattern=fcn_pat,
    )
    pru_res["fork_integrity_ok"] = fork_integrity_ok
    pru_res["full_segment_equivalence_ok"] = full_seg_eq_ok
    pru_res["causal_contract_scope"] = gpu_fork_parity["causal_contract_scope"]
    pru_res["sealed_greedy_evaluated"] = bool(run_sealed_greedy)
    if not run_sealed_greedy:
        pru_res["pru_code"] = "PARTIAL_SEALED_NO_GREEDY"
        pru_res["U"] = None
        pru_res["pru_evaluated"] = False
        pru_res["gate_verdict"] = "PARTIAL_SEALED_NO_GREEDY"
        pru_res["diagnosis"] = (
            "Sealed batch fell back to teacher-forced only (run_sealed_greedy=False); "
            "greedy U-bit was NOT evaluated."
        )
        pru_res["next_action"] = "Increase throughput or allocate full sealed budget so sealed greedy completes."
        training_unlock_checks["training_unlocked"] = False
    else:
        pru_res["pru_evaluated"] = True

    amp_secondary_res: dict[str, Any] = {
        "executed": False,
        "ready_for_b1_secondary_control": False,
        "matched_routing_required": True,
    }
    if include_amp_secondary or amp_secondary_auto:
        dev_amp = generate_phase1_5_amplitude_suite(dev_split)
        sealed_amp = generate_phase1_5_amplitude_suite(sealed_split)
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

    _mark_stage("report_written")
    report = {
        "schema": "phase1_5_host_spa_report_v1",
        "mode": "gpu_run",
        "run_profile": eff_mode,
        "split_namespace": eff_ns,
        "sealed_split": sealed_split,
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "model_id": model_id,
        "revision": revision,
        "frontend_meta": fe_meta,
        "emb_stats": emb_stats,
        "provenance": provenance,
        "receipt_gate": receipt_gate,
        "disjointness_16_split": disjoint_res,
        "disjointness_all_splits": disjoint_all,
        "p0_p1": p0_p1_res,
        "gpu_fork_parity": gpu_fork_parity,
        "sealed_condition_summary": sealed_cond_summary,
        "per_space_rt": rt_results,
        "donor_summary": donor_summary,
        "u_gate_details": u_gate_details,
        "training_unlock_checks": training_unlock_checks,
        "amp_secondary": amp_secondary_res,
        "pru_decision": pru_res,
        "stage_timings_s": dict(stage_timings_s),
        "sealed_pair_records": [_strip_heavy_states(r) for r in sealed_recs],
        "dev_wall_s": round(dev_wall_s, 3),
        "budget_ledger": ledger.to_dict(final_elapsed_s=time.monotonic() - t_start),
    }
    _write_reports(out_dir, report, report_basename=report_basename)
    return report


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Option B(i): Phase 1.5 Frozen-Host S/P/A Causal Diagnostic")
    ap.add_argument("--mode", type=str, default="legacy", choices=list(PHASE1_5_MODES))
    ap.add_argument("--split-namespace", type=str, default=None)
    ap.add_argument("--run-profile", type=str, default=None)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--gpu-run", action="store_true")
    ap.add_argument("--output-dir", type=str, default=None)
    ap.add_argument("--include-amp-secondary", action="store_true")
    ap.add_argument("--amp-secondary-auto", action="store_true")
    ap.add_argument("--max-budget-usd", type=float, default=None)
    ap.add_argument("--rate-usd-per-s", type=float, default=PHASE1_5_DEFAULT_RATE_USD_PER_S)
    ap.add_argument("--overhead-usd", type=float, default=PHASE1_5_DEFAULT_OVERHEAD_USD)
    ap.add_argument("--prior-elapsed-s", type=float, default=0.0)
    ap.add_argument("--max-wall-time-s", type=float, default=None)
    ap.add_argument("--ckpt-path", type=str, default="")
    ap.add_argument("--model-id", type=str, default=PINNED_MODEL_ID)
    ap.add_argument("--revision", type=str, default=PINNED_REVISION)
    ap.add_argument("--dispatch-assertion-json", type=str, default=None)
    ap.add_argument("--receipt-path", type=str, default=None)
    ap.add_argument("--declared-backend-pin", type=str, default="partial_fla_only")
    return ap


def main(
    argv: Sequence[str] | None = None,
    *,
    preloaded_model: nn.Module | None = None,
    preloaded_tokenizer: Any | None = None,
    preloaded_emb_stats: Mapping[str, Any] | None = None,
    dispatch_summary: Mapping[str, Any] | None = None,
) -> int:
    os.environ.setdefault("OMP_NUM_THREADS", "1")
    os.environ.setdefault("MKL_NUM_THREADS", "1")
    os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    if not args.dry_run and not args.gpu_run:
        args.dry_run = True
    mode = str(args.mode)
    if args.output_dir is None:
        if mode == "dev-micro":
            out_dir = "research/stage14_open_signal/results_phase1_5_dev_micro"
        elif mode == "clean-rerun":
            out_dir = "research/stage14_open_signal/results_phase1_5_v2"
        else:
            out_dir = "research/stage14_open_signal/results_phase1_5"
    else:
        out_dir = str(args.output_dir)

    report = run_phase1_5_diagnostic(
        dry_run=bool(args.dry_run and not args.gpu_run),
        output_dir=out_dir,
        mode=mode,
        split_namespace=args.split_namespace,
        run_profile=args.run_profile,
        include_amp_secondary=bool(args.include_amp_secondary),
        amp_secondary_auto=bool(args.amp_secondary_auto),
        max_budget_usd=(float(args.max_budget_usd) if args.max_budget_usd is not None else None),
        rate_usd_per_s=float(args.rate_usd_per_s),
        overhead_usd=float(args.overhead_usd),
        prior_elapsed_s=float(args.prior_elapsed_s),
        max_wall_time_s=(float(args.max_wall_time_s) if args.max_wall_time_s is not None else None),
        ckpt_path=str(args.ckpt_path),
        model_id=str(args.model_id),
        revision=str(args.revision),
        preloaded_model=preloaded_model,
        preloaded_tokenizer=preloaded_tokenizer,
        preloaded_emb_stats=preloaded_emb_stats,
        dispatch_summary=dispatch_summary,
        dispatch_assertion_path=args.dispatch_assertion_json,
        receipt_path=args.receipt_path,
        declared_backend_pin=str(args.declared_backend_pin),
    )
    print(json.dumps({"mode": report["mode"], "run_profile": report.get("run_profile"), "pru": report["pru_decision"], "budget": report["budget_ledger"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
