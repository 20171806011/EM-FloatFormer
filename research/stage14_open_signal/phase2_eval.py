"""Phase 2 Promotion Evaluator, 21-Split Audit & 2nd-Seed Selection Gate (Zero-GPU CPU Scaffold).

Implements the complete Phase 2 frozen-token promotion and ablation-selection protocol:
  1. Disjoint Phase 2 split namespaces (``phase2_ssl_eval_proxy``, ``phase2_probe_train``,
     ``phase2_promotion``, ``phase2_heldout_tpl``) audited across all 21 splits
     (8 atomic + 2 Phase 1 + 4 Option A + 4 Phase 2 eval + 3 Phase 2 SSL) via
     ``verify_multi_split_zero_leakage``.
  2. Non-mutating adapters for ``Phase2ProtectedRelationalFrontend`` & ``ReversibleIQFrontend``:
     - ``clone_phase2_ablation_modes`` preserving ``orth_proj`` & ``relational_encoder``.
     - ``run_phase2_p0_preservation_audit`` delegating legacy stress checks to
       ``.legacy_frontend`` while verifying ``verify_orthogonality(tol=1e-4)``, bitwise BF16
       ``torch.equal`` on ``64 raw + 4 meta`` tokens & ``reconstruct_raw_from_embeddings``,
       Phase 2 BF16 NRMSE < 2% (>= 0.99) & exact silence 0.0, ``power_only``
       ``relation_calls == 0`` / ``orth_mix_calls == 0`` & 100% BF16 ``torch.equal`` on C5 twins,
       ``metadata_only`` 100% BF16 ``torch.equal`` on ``onset_and_offset`` twins, and
       ``coords[:, :, 10:14] == 0.0`` on ``onset_and_offset`` & ``open_signed_frequency``.
  3. Matched frozen-token legibility evaluation (``evaluate_frontend_legibility``) using
     ``CalibratedPhase1ShallowProbe`` (primary <= 250k params, label-free train-only ``alpha``)
     and ``Phase1LinearProbe`` (logged alongside), identical ``initial_state_dict``,
     ``AdamW(lr=1e-3, wd=1e-2)`` + ``CosineAnnealingLR(eta_min=5e-5)``, 40 epochs,
     ``batch_size=128``, ``clip_grad_norm_(1.0)``, TF32 disabled, trained on FP32 and
     evaluated on FP32 + BF16 across ``raw_dsp_reference``, ``bf16_inverted_reference``,
     ``qr_baseline`` (``rho=0.0``), ``phase2_candidate`` (``rho=0.5``), ``power_only``,
     ``metadata_only``, ``swap``, and same-``rho=0.5`` nuisance lanes
     (``constant``, ``random``, ``shuffled_mismatch``).
  4. Paired comparison (``compute_phase2_paired_comparison``) with 4-cell breakdown vs QR
     ``(both_wrong, fixed, broken, both_right)``, ``lcb90_delta_vs_qr``, ``lcb90_bf16``,
     ``sim_lcb90_bf16``, ``lcb90_lead_stronger_3way`` (including ``power_only`` in
     ``max(swap, metadata_only, power_only)``), ``lcb90_lead_nuisance``,
     ``no_constant_pair_output``, and compact ``per_pair_records``.
  5. Single-seed promotion gate (``evaluate_phase2_single_seed_promotion``), simpler-encoder
     preference rule & 2nd independent encoder seed verification
     (``select_phase2_winner_and_verify_seed2``), emitting ``PROMOTE_TO_PHASE3``,
     ``DEMOTE_TO_SIMPLER_AND_PROMOTE``, or ``STOP_AT_P0_P1_PHASE2_FAILED`` and writing
     sanitized ``phase2_promotion_report.{json,md}`` + ``phase2_per_pair_records.json``.
"""
from __future__ import annotations

import argparse
import copy
import datetime as dt
import gc
import hashlib
import inspect
import json
import math
import time
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .analytic_sim import (
    _hann_pulse,
    generate_c5_phase_collision_pairs,
    generate_stress_suite_1000,
)
from .atomic_suite import (
    AtomicSlotTarget,
    AtomicWaveformExample,
    SPLIT_NAMESPACES,
    verify_multi_split_zero_leakage,
)
from .colab_utils import repo_rel_posix
from .iq_frontend import (
    AcquisitionMetadata,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
    _as_complex_page_tensor,
)
from .phase1_legibility_probe import (
    PHASE1_ENDPOINTS,
    PHASE1_MAX_READER_PARAMS,
    PHASE1_SPLIT_NAMESPACES,
    Phase1EndpointSuite,
    Phase1Example,
    Phase1LinearProbe,
    Phase1TwinPair,
    TypedCSIProbeSpec,
    _build_targets_tensor,
    _compute_probe_loss,
    _encode_meta_only_batch,
    _encode_power_only_batch,
    _endpoint_out_dim,
    _equalize_timing_twin_meta_only_bf16,
    _make_raised_cosine_envelope,
    _mix_phase1_seed,
    _sanitize_obj,
    _sanitize_text_full,
    _to_atomic_shim,
    apply_probe_row_mask,
    build_phase1_coord_features,
    build_phase1_token_valid_mask,
    clone_frontend_ablation_modes,
    count_trainable_params,
    evaluate_dsp_references_for_suite,
    load_phase1_frontend_checkpoint,
    run_phase1_p0_stress_checks,
    wilson_ci,
    wrap_pi,
    write_phase1_sanitized_json,
)
from .phase1_option_a_probe import (
    MAX_PER_PAIR_JSON_BYTES,
    OPT_A_ALPHA_MAX,
    OPT_A_ALPHA_MIN,
    OPT_A_CALIB_EPS,
    OPT_A_SPLIT_NAMESPACES,
    CalibratedPhase1ShallowProbe,
    _strip_per_pair_records_from_summary,
    _write_compact_per_pair_json,
    compute_hoeffding_lcb90,
    compute_train_only_coord_scale,
    evaluate_opt_a_probe_on_pairs,
    fit_opt_a_probe,
)
from .phase2_relational_encoder import (
    DEFAULT_C_COMPLEX,
    DEFAULT_C_REAL,
    DEFAULT_D_REL,
    DEFAULT_NUM_HEADS,
    DEFAULT_R_LOC,
    DEFAULT_RHO,
    STAGE14B_FULL_SHA256,
    ComplexRelationalEncoder,
    EncoderMode,
    LaneMode,
    OrthMode,
    Phase2ProtectedRelationalFrontend,
)
from .public_datasets import assert_allowlist_clean

# ---------------------------------------------------------------------------
# Phase 2 Disjoint Namespaces, Constants & Seeds
# ---------------------------------------------------------------------------

PHASE2_SSL_EVAL_PROXY_SEED_BASE: int = 2_141_000
PHASE2_PROBE_TRAIN_SEED_BASE: int = 2_241_000
PHASE2_PROMO_SEED_BASE: int = 2_341_000
PHASE2_HELDOUT_TPL_SEED_BASE: int = 2_441_000

PHASE2_PROBE_FIT_SEED: int = 2_241_900
PHASE2_PROBE_FIT_SEED_2: int = 2_242_900
PHASE2_SWAP_SEED: int = 2_341_999
PHASE2_BOOTSTRAP_SEED: int = 2_342_000

PHASE2_NUISANCE_LANES: tuple[str, ...] = ("constant", "random", "shuffled_mismatch")
DEFAULT_BLOCKING_ENDPOINTS: tuple[str, ...] = (
    "amplitude_ordering",
    "onset_and_offset",
    "continuous_c5_phase",
)

VERDICT_PROMOTE_TO_PHASE3 = "PROMOTE_TO_PHASE3"
VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE = "DEMOTE_TO_SIMPLER_AND_PROMOTE"
VERDICT_STOP_FAILED = "STOP_AT_P0_P1_PHASE2_FAILED"
VERDICT_SINGLE_SEED_SCREEN_ONLY = "SINGLE_SEED_SCREEN_ONLY"

PHASE2_EVAL_SPLITS: tuple[str, ...] = (
    "phase2_promotion",
    "phase2_heldout_tpl",
    "phase2_ssl_eval_proxy",
)


def default_report_stem_for_split(eval_split: str) -> str:
    """Return canonical default report file stem for a Phase 2 eval split."""
    if eval_split == "phase2_promotion":
        return "phase2_promotion_report"
    if eval_split not in PHASE2_EVAL_SPLITS:
        raise ValueError(f"eval_split must be in {PHASE2_EVAL_SPLITS}, got {eval_split!r}")
    return f"{eval_split}_report"


def _sha256_file(path: Path | str) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as rf:
        while True:
            chunk = rf.read(8 * 1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _validate_report_stem(report_stem: str) -> str:
    stem = str(report_stem).strip()
    if stem.endswith(".json"):
        stem = stem[: -len(".json")]
    elif stem.endswith(".md"):
        stem = stem[: -len(".md")]
    if not stem or "/" in stem or "\\" in stem or ".." in stem or ":" in stem:
        raise ValueError(f"Invalid report_stem: {report_stem!r}")
    return stem


def _report_filenames(report_stem: str) -> tuple[str, str, str]:
    stem = _validate_report_stem(report_stem)
    if stem == "phase2_promotion_report":
        return ("phase2_promotion_report.json", "phase2_promotion_report.md", "phase2_per_pair_records.json")
    return (f"{stem}.json", f"{stem}.md", f"{stem}_per_pair_records.json")


def _parse_extra_candidate_ckpt_spec(spec: str) -> tuple[str | None, str]:
    """Parse ``arm_name=/path/to/ckpt.pt`` or ``/path/to/ckpt.pt`` cleanly on POSIX/Windows."""
    s = str(spec).strip()
    if not s:
        raise ValueError("Empty --extra-candidate-ckpts entry")
    if "=" in s:
        arm_part, path_part = s.split("=", 1)
        arm_name = arm_part.strip()
        ckpt_path = path_part.strip()
        if not arm_name or not ckpt_path:
            raise ValueError(f"Invalid --extra-candidate-ckpts entry: {spec!r}")
        return arm_name, ckpt_path
    return None, s

PHASE2_SPLIT_NAMESPACES: dict[str, dict[str, Any]] = {
    "phase2_ssl_eval_proxy": {
        "seed_base": PHASE2_SSL_EVAL_PROXY_SEED_BASE,
        "pg_prefix": "syn_p2_ssl",
        "pid_prefix": "p2_ssl_pair",
        "fs_pool": (60_000.0, 220_000.0, 960_000.0, 3_400_000.0),
        "fc_pool": (134_100_000.0, 405_300_000.0, 861_700_000.0, 2_391_400_000.0),
        "default_pairs_per_endpoint": 2048,
    },
    "phase2_probe_train": {
        "seed_base": PHASE2_PROBE_TRAIN_SEED_BASE,
        "pg_prefix": "syn_p2_ptr",
        "pid_prefix": "p2_ptr_pair",
        "fs_pool": (68_000.0, 260_000.0, 1_050_000.0, 3_500_000.0),
        "fc_pool": (136_400_000.0, 408_900_000.0, 864_900_000.0, 2_398_200_000.0),
        "default_pairs_per_endpoint": 2048,
    },
    "phase2_promotion": {
        "seed_base": PHASE2_PROMO_SEED_BASE,
        "pg_prefix": "syn_p2_promo",
        "pid_prefix": "p2_promo_pair",
        "fs_pool": (76_000.0, 290_000.0, 1_150_000.0, 3_700_000.0),
        "fc_pool": (171_300_000.0, 452_700_000.0, 934_500_000.0, 2_471_600_000.0),
        "default_pairs_per_endpoint": 512,
    },
    "phase2_heldout_tpl": {
        "seed_base": PHASE2_HELDOUT_TPL_SEED_BASE,
        "pg_prefix": "syn_p2_htpl",
        "pid_prefix": "p2_htpl_pair",
        "fs_pool": (84_000.0, 310_000.0, 1_350_000.0, 4_100_000.0),
        "fc_pool": (178_600_000.0, 461_400_000.0, 949_200_000.0, 2_504_800_000.0),
        "default_pairs_per_endpoint": 512,
    },
}


# ---------------------------------------------------------------------------
# 1. Disjoint Phase 2 Endpoint Suite Generators & 21-Split Audit
# ---------------------------------------------------------------------------


def _build_phase2_amp_templates(split: str) -> list[tuple[int, int, int, int]]:
    if split in ("phase2_ssl_eval_proxy", "phase2_probe_train"):
        return [
            (160, 160 + 768, 3904, 3904 + 768),
            (288, 288 + 896, 4096, 4096 + 896),
            (416, 416 + 1024, 4288, 4288 + 1024),
            (672, 672 + 1152, 4480, 4480 + 1152),
            (928, 928 + 1280, 4672, 4672 + 1280),
            (1184, 1184 + 1152, 4864, 4864 + 1152),
            (1312, 1312 + 896, 5120, 5120 + 1024),
            (1568, 1568 + 1024, 5312, 5312 + 896),
        ]
    if split == "phase2_promotion":
        return [
            (192, 192 + 1472, 4736, 4736 + 1472),
            (320, 320 + 1600, 4864, 4864 + 1600),
            (448, 448 + 1728, 5056, 5056 + 1728),
            (576, 576 + 1856, 5312, 5312 + 1856),
            (704, 704 + 1984, 5504, 5504 + 1984),
            (832, 832 + 2112, 5632, 5632 + 2112),
            (960, 960 + 1600, 5888, 5888 + 1856),
            (1120, 1120 + 1728, 6016, 6016 + 1600),
        ]
    if split == "phase2_heldout_tpl":
        # Structurally distinct reversed-order templates: burst B precedes burst A
        return [
            (4288, 4288 + 512, 256, 256 + 512),
            (4544, 4544 + 896, 448, 448 + 896),
            (4800, 4800 + 1280, 640, 640 + 1280),
            (5056, 5056 + 1792, 832, 832 + 1792),
            (5312, 5312 + 512, 1024, 1024 + 896),
            (5568, 5568 + 896, 1216, 1216 + 1280),
            (5824, 5824 + 1280, 1472, 1472 + 1792),
            (6016, 6016 + 1792, 1664, 1664 + 512),
        ]
    raise ValueError(f"Unknown Phase 2 split: {split!r}")


def _build_phase2_c5_templates(split: str) -> list[tuple[int, int, int, int]]:
    if split in ("phase2_ssl_eval_proxy", "phase2_probe_train"):
        return [
            (160, 160 + 768, 160 + 768 + 1280, 160 + 768 + 1280 + 768),
            (288, 288 + 1024, 288 + 1024 + 1536, 288 + 1024 + 1536 + 768),
            (416, 416 + 768, 416 + 768 + 1792, 416 + 768 + 1792 + 1024),
            (672, 672 + 1024, 672 + 1024 + 2048, 672 + 1024 + 2048 + 1024),
            (928, 928 + 768, 928 + 768 + 2304, 928 + 768 + 2304 + 768),
            (1184, 1184 + 1024, 1184 + 1024 + 1664, 1184 + 1024 + 1664 + 1024),
            (1440, 1440 + 768, 1440 + 768 + 2560, 1440 + 768 + 2560 + 1024),
            (1696, 1696 + 1024, 1696 + 1024 + 2176, 1696 + 1024 + 2176 + 768),
        ]
    if split == "phase2_promotion":
        return [
            (192, 192 + 1152, 192 + 1152 + 2688, 192 + 1152 + 2688 + 1152),
            (320, 320 + 1152, 320 + 1152 + 3072, 320 + 1152 + 3072 + 1408),
            (448, 448 + 1408, 448 + 1408 + 2816, 448 + 1408 + 2816 + 1152),
            (576, 576 + 1408, 576 + 1408 + 3200, 576 + 1408 + 3200 + 1408),
            (704, 704 + 1152, 704 + 1152 + 3584, 704 + 1152 + 3584 + 1152),
            (832, 832 + 1152, 832 + 1152 + 3840, 832 + 1152 + 3840 + 1408),
            (960, 960 + 1408, 960 + 1408 + 4096, 960 + 1408 + 4096 + 1152),
            (1120, 1120 + 1152, 1120 + 1152 + 4352, 1120 + 1152 + 4352 + 1408),
        ]
    if split == "phase2_heldout_tpl":
        # Asymmetric unequal pulse widths AND reversed temporal order (pulse 2 precedes pulse 1), gap >= 1536
        return [
            (256 + 640 + 1536, 256 + 640 + 1536 + 1152, 256, 256 + 640),
            (384 + 896 + 1792, 384 + 896 + 1792 + 1408, 384, 384 + 896),
            (512 + 1152 + 2048, 512 + 1152 + 2048 + 640, 512, 512 + 1152),
            (640 + 1408 + 2304, 640 + 1408 + 2304 + 896, 640, 640 + 1408),
            (768 + 640 + 2560, 768 + 640 + 2560 + 1408, 768, 768 + 640),
            (896 + 896 + 2944, 896 + 896 + 2944 + 1152, 896, 896 + 896),
            (1024 + 1152 + 3328, 1024 + 1152 + 3328 + 896, 1024, 1024 + 1152),
            (1152 + 640 + 3840, 1152 + 640 + 3840 + 1280, 1152, 1152 + 640),
        ]
    raise ValueError(f"Unknown Phase 2 split: {split!r}")


def _phase2_n_valid_choices(split: str) -> tuple[int, ...]:
    if split in ("phase2_ssl_eval_proxy", "phase2_probe_train"):
        return (1920, 3456, 4992, 7040)
    if split == "phase2_promotion":
        return (2432, 3968, 5760, 7808)
    if split == "phase2_heldout_tpl":
        return (1664, 3200, 4736, 6784)
    raise ValueError(f"Unknown Phase 2 split: {split!r}")


def _unwrap_legacy_frontend(
    frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
) -> ReversibleIQFrontend:
    if isinstance(frontend, Phase2ProtectedRelationalFrontend):
        return frontend.legacy_frontend
    return frontend


def _frontend_device(
    frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
) -> torch.device:
    return _unwrap_legacy_frontend(frontend).raw_proj.log_beta.device


def generate_phase2_endpoint_suite(
    endpoint: str,
    *,
    split: str,
    num_pairs: int | None = None,
    seed: int | None = None,
    fe_power_check: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend | None = None,
    fe_meta_check: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend | None = None,
) -> Phase1EndpointSuite:
    """Generate a strictly disjoint Phase 2 balanced paired suite + compatible swaps."""
    if endpoint not in PHASE1_ENDPOINTS:
        raise ValueError(f"endpoint must be in {PHASE1_ENDPOINTS}, got {endpoint!r}")
    if split not in PHASE2_SPLIT_NAMESPACES:
        raise ValueError(f"split must be in {tuple(PHASE2_SPLIT_NAMESPACES.keys())}, got {split!r}")

    ns = PHASE2_SPLIT_NAMESPACES[split]
    n_pairs = int(ns["default_pairs_per_endpoint"] if num_pairs is None else num_pairs)
    if n_pairs < 16 or n_pairs % 8 != 0:
        raise ValueError(f"num_pairs must be a multiple of 8 and >= 16, got {n_pairs}")

    seed_base = int(ns["seed_base"] if seed is None else seed)
    fs_pool = tuple(ns["fs_pool"])
    fc_pool = tuple(ns["fc_pool"])
    pg_prefix = str(ns["pg_prefix"])
    pid_prefix = str(ns["pid_prefix"])

    rng = np.random.default_rng(_mix_phase1_seed(seed_base, split, endpoint, "gen"))
    swap_rng = np.random.default_rng(_mix_phase1_seed(seed_base, split, endpoint, "swap"))

    if endpoint == "continuous_c5_phase" and fe_power_check is None:
        fe_power_check = ReversibleIQFrontend(
            hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001
        ).eval()
    if endpoint == "onset_and_offset" and fe_meta_check is None:
        fe_meta_check = ReversibleIQFrontend(
            hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001
        ).eval()

    fe_meta_legacy = _unwrap_legacy_frontend(fe_meta_check) if fe_meta_check is not None else None

    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    per_stratum = n_pairs // 8
    half_stratum = per_stratum // 2

    amp_tpls = _build_phase2_amp_templates(split)
    c5_tpls = _build_phase2_c5_templates(split)
    n_valid_choices = _phase2_n_valid_choices(split)
    is_train_regime = split in ("phase2_ssl_eval_proxy", "phase2_probe_train")
    is_heldout_tpl = split == "phase2_heldout_tpl"

    pairs: list[Phase1TwinPair] = []
    stratum_counts: dict[str, int] = {}
    c5_eq_count = 0
    timing_meta_eq_count = 0

    for s_idx in range(8):
        fs_hz = float(fs_pool[s_idx % 4])
        fc_hz = float(fc_pool[s_idx % 4])
        snr_regime = "high" if (s_idx // 4 == 1) else "medium"
        stratum_id = f"{split}_{endpoint}_s{s_idx:02d}_fs{int(fs_hz)}_{snr_regime}"
        stratum_counts[stratum_id] = per_stratum

        polarities = [1] * half_stratum + [-1] * (per_stratum - half_stratum)
        rng.shuffle(polarities)

        n_tpl = min(8, max(1, per_stratum // 2))
        tpl_indices = [k % n_tpl for k in range(per_stratum)]
        rng.shuffle(tpl_indices)

        n_nv = min(len(n_valid_choices), max(1, per_stratum // 2))
        n_val_assign = [n_valid_choices[k % n_nv] for k in range(per_stratum)]
        rng.shuffle(n_val_assign)

        for k in range(per_stratum):
            pair_num = s_idx * per_stratum + k
            pid = f"{pid_prefix}_{endpoint}_{pair_num:05d}"
            pg_id = f"{pg_prefix}_{endpoint}_{pair_num:05d}"
            pol0 = int(polarities[k])
            pol1 = -pol0
            snr_db = float(rng.uniform(22.0, 30.0) if snr_regime == "high" else rng.uniform(14.0, 20.0))

            if endpoint == "amplitude_ordering":
                tpl_i = int(tpl_indices[k])
                on_a, off_a, on_b, off_b = amp_tpls[tpl_i]
                tpl_id = f"p2_{split}_amp_tpl_{tpl_i}"
                base_amp = float(10.0 ** rng.uniform(-3.0, 1.5))
                sep_db = float(rng.uniform(4.5, 14.0))
                amp_hi = base_amp * (10.0 ** (sep_db / 20.0))
                amp_lo = base_amp
                noise_std = base_amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

                f_lo, f_hi = (0.05, 0.22) if is_train_regime else (0.23, 0.40)
                fa = float(rng.choice([-1.0, 1.0]) * rng.uniform(f_lo, f_hi))
                fb = float(rng.choice([-1.0, 1.0]) * rng.uniform(f_lo, f_hi))
                if is_train_regime:
                    pha = float(rng.uniform(-math.pi, 0.0))
                    phb = float(rng.uniform(-math.pi, 0.0))
                else:
                    pha = float(rng.uniform(0.0, math.pi))
                    phb = float(rng.uniform(0.0, math.pi))

                if is_heldout_tpl:
                    rise_a = int(rng.choice([32, 64]))
                    rise_b = int(rng.choice([32, 64]))
                    env_a = _make_raised_cosine_envelope(n, on_a, off_a, rise_a)[on_a:off_a]
                    env_b = _make_raised_cosine_envelope(n, on_b, off_b, rise_b)[on_b:off_b]
                else:
                    env_a = np.ones(off_a - on_a, dtype=np.float64)
                    env_b = np.ones(off_b - on_b, dtype=np.float64)

                noise = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))

                def _amp_wave(aa: float, ab: float) -> np.ndarray:
                    w = noise.copy()
                    w[on_a:off_a] += aa * env_a * np.exp(1j * (2.0 * math.pi * fa * t[on_a:off_a] + pha))
                    w[on_b:off_b] += ab * env_b * np.exp(1j * (2.0 * math.pi * fb * t[on_b:off_b] + phb))
                    return w.astype(np.complex64)

                x0 = _amp_wave(amp_hi, amp_lo) if pol0 > 0 else _amp_wave(amp_lo, amp_hi)
                x1 = _amp_wave(amp_lo, amp_hi) if pol0 > 0 else _amp_wave(amp_hi, amp_lo)
                is_cal = bool(pair_num % 2 == 0)
                cal_off = float(rng.uniform(-35.0, 10.0)) if is_cal else None
                meta = AcquisitionMetadata(
                    sample_rate_hz=fs_hz,
                    center_freq_hz=fc_hz,
                    valid_samples=n,
                    is_calibrated=is_cal,
                    cal_scale_dbm_offset=cal_off,
                )
                assert_allowlist_clean(meta.to_allowlist_dict())
                q_ivs = ((on_a, off_a), (on_b, off_b))
                sig_base = (
                    "phase2_amp",
                    split,
                    float(fs_hz),
                    float(fc_hz),
                    tpl_i,
                    round(fa, 6),
                    round(fb, 6),
                    pair_num,
                )
                tv0: Any = pol0
                tv1: Any = pol1

            elif endpoint == "open_signed_frequency":
                n_val = int(n_val_assign[k])
                tpl_id = f"p2_{split}_freq_nv_{n_val}"
                amp = float(10.0 ** rng.uniform(-3.0, 1.5))
                f_mag = float(rng.uniform(0.04, 0.42))
                nu0 = float(pol0) * f_mag
                nu1 = -nu0
                phi0 = float(rng.uniform(-math.pi, 0.0) if is_train_regime else rng.uniform(0.0, math.pi))
                noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
                noise = noise_std * (rng.standard_normal(n_val) + 1j * rng.standard_normal(n_val))

                if is_heldout_tpl:
                    env = _make_raised_cosine_envelope(n_val, 0, n_val, 64)
                else:
                    env = np.ones(n_val, dtype=np.float64)

                x0 = np.zeros(n, dtype=np.complex64)
                x1 = np.zeros(n, dtype=np.complex64)
                x0[:n_val] = (amp * env * np.exp(1j * (2.0 * math.pi * nu0 * t[:n_val] + phi0)) + noise).astype(np.complex64)
                x1[:n_val] = (amp * env * np.exp(1j * (2.0 * math.pi * nu1 * t[:n_val] + phi0)) + noise).astype(np.complex64)
                meta = AcquisitionMetadata(
                    sample_rate_hz=fs_hz,
                    center_freq_hz=fc_hz,
                    valid_samples=n_val,
                    is_calibrated=False,
                    adc_fullscale=None,
                )
                assert_allowlist_clean(meta.to_allowlist_dict())
                q_ivs = ()
                sig_base = (
                    "phase2_freq",
                    split,
                    float(fs_hz),
                    float(fc_hz),
                    n_val,
                    round(f_mag, 6),
                    round(phi0, 5),
                    pair_num,
                )
                tv0 = nu0
                tv1 = nu1

            elif endpoint == "onset_and_offset":
                tpl_id = f"p2_{split}_timing_full_8192"
                if is_train_regime:
                    dur = int(rng.integers(576, 1601))
                    on_lo = int(rng.integers(128, 2561))
                    on_hi = int(rng.integers(max(3840, on_lo + 1024), min(6145, n - dur - 64) + 1))
                    rise = int(rng.choice([0, 8, 16]))
                    f_mag = float(rng.uniform(0.05, 0.22))
                    phi0 = float(rng.uniform(-math.pi, 0.0))
                elif split == "phase2_promotion":
                    dur = int(rng.integers(1728, 2817))
                    on_lo = int(rng.integers(256, 1793))
                    on_hi = int(rng.integers(max(2816, on_lo + 1024), min(4929, n - dur - 64) + 1))
                    rise = int(rng.choice([0, 24, 32]))
                    f_mag = float(rng.uniform(0.23, 0.40))
                    phi0 = float(rng.uniform(0.0, math.pi))
                else:
                    dur = int(rng.integers(1920, 2561))
                    on_lo = int(rng.integers(192, 1601))
                    on_hi = int(rng.integers(max(3200, on_lo + 1280), min(5121, n - dur - 64) + 1))
                    rise = int(rng.choice([48, 64, 96]))
                    f_mag = float(rng.uniform(0.23, 0.40))
                    phi0 = float(rng.uniform(0.0, math.pi))

                on_0, on_1 = (on_lo, on_hi) if pol0 > 0 else (on_hi, on_lo)
                off_0, off_1 = on_0 + dur, on_1 + dur

                amp = float(10.0 ** rng.uniform(-3.0, 1.5))
                f_norm = float(rng.choice([-1.0, 1.0]) * f_mag)
                noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

                env0 = _make_raised_cosine_envelope(n, on_0, off_0, rise)
                noise0 = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
                tone0 = amp * env0 * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0))
                x0 = (tone0 + noise0).astype(np.complex64)
                x1 = np.roll(x0, on_1 - on_0).astype(np.complex64)

                meta = AcquisitionMetadata(
                    sample_rate_hz=fs_hz,
                    center_freq_hz=fc_hz,
                    valid_samples=n,
                    is_calibrated=False,
                    adc_fullscale=None,
                )
                assert_allowlist_clean(meta.to_allowlist_dict())
                q_ivs = ()
                sig_base = (
                    "phase2_timing",
                    split,
                    float(fs_hz),
                    float(fc_hz),
                    dur,
                    on_0,
                    on_1,
                    rise,
                    pair_num,
                )
                tv0 = (on_0, off_0)
                tv1 = (on_1, off_1)

            else:  # continuous_c5_phase
                tpl_i = int(tpl_indices[k])
                on_1, off_1, on_2, off_2 = c5_tpls[tpl_i]
                tpl_id = f"p2_{split}_c5_tpl_{tpl_i}"
                w_1 = off_1 - on_1
                w_2 = off_2 - on_2
                c_1 = 0.5 * float(on_1 + off_1)
                c_2 = 0.5 * float(on_2 + off_2)
                if is_heldout_tpl:
                    p1 = _make_raised_cosine_envelope(n, on_1, off_1, min(128, w_1 // 4))
                    p2 = _make_raised_cosine_envelope(n, on_2, off_2, min(128, w_2 // 4))
                else:
                    p1 = _hann_pulse(n, c_1, w_1)
                    p2 = _hann_pulse(n, c_2, w_2)

                meta = AcquisitionMetadata(
                    sample_rate_hz=fs_hz,
                    center_freq_hz=fc_hz,
                    valid_samples=n,
                    is_calibrated=False,
                    adc_fullscale=None,
                )
                assert_allowlist_clean(meta.to_allowlist_dict())

                amp = float(10.0 ** rng.uniform(-2.0, 1.5))
                if is_train_regime:
                    f0 = float(rng.uniform(-0.22, 0.22))
                    phi0 = float(rng.uniform(-math.pi, 0.0))
                else:
                    f_mag_c5 = float(rng.uniform(0.2201, 0.36))
                    f0 = float(rng.choice([-1.0, 1.0]) * f_mag_c5)
                    phi0 = float(rng.uniform(0.0, math.pi))

                dphi0 = float(rng.uniform(-math.pi, math.pi))
                if abs(dphi0) < 1e-3:
                    dphi0 = 0.25 if pol0 > 0 else -0.25
                dphi1 = float(wrap_pi(dphi0 + math.pi))

                carr = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
                seg1 = amp * p1 * carr
                seg2 = amp * p2 * carr * np.exp(1j * dphi0)
                x0 = (seg1 + seg2).astype(np.complex64)
                x1 = (seg1 - seg2).astype(np.complex64)

                q_ivs = ((on_1, off_1), (on_2, off_2))
                sig_base = (
                    "phase2_c5",
                    split,
                    float(fs_hz),
                    float(fc_hz),
                    tpl_i,
                    round(f0, 6),
                    round(dphi0, 5),
                    pair_num,
                )
                tv0 = dphi0
                tv1 = dphi1

            m0 = Phase1Example(
                example_id=f"{pid}_m0",
                split=split,
                endpoint=endpoint,
                parent_group_id=pg_id,
                stratum_id=stratum_id,
                template_id=tpl_id,
                waveform=x0,
                metadata=meta,
                pair_id=pid,
                member_index=0,
                polarity=pol0,
                query_intervals=q_ivs,
                target_value=tv0,
                param_signature=(*sig_base, 0, pol0),
            )
            m1 = Phase1Example(
                example_id=f"{pid}_m1",
                split=split,
                endpoint=endpoint,
                parent_group_id=pg_id,
                stratum_id=stratum_id,
                template_id=tpl_id,
                waveform=x1,
                metadata=meta,
                pair_id=pid,
                member_index=1,
                polarity=pol1,
                query_intervals=q_ivs,
                target_value=tv1,
                param_signature=(*sig_base, 1, pol1),
            )
            pairs.append(
                Phase1TwinPair(
                    pair_id=pid,
                    endpoint=endpoint,
                    split=split,
                    stratum_id=stratum_id,
                    template_id=tpl_id,
                    member_0=m0,
                    member_1=m1,
                )
            )

    if endpoint == "onset_and_offset" and fe_meta_legacy is not None:
        with torch.no_grad():
            for st in range(0, len(pairs), 128):
                en = min(st + 128, len(pairs))
                bx0 = np.stack([pairs[j].member_0.waveform for j in range(st, en)], axis=0)
                bx1 = np.stack([pairs[j].member_1.waveform for j in range(st, en)], axis=0)
                bm = [pairs[j].member_0.metadata for j in range(st, en)]
                em0 = _encode_meta_only_batch(fe_meta_legacy, bx0, bm, out_dtype=torch.bfloat16)
                em1 = _encode_meta_only_batch(fe_meta_legacy, bx1, bm, out_dtype=torch.bfloat16)
                for off_j in range(en - st):
                    idx_j = st + off_j
                    if torch.equal(em0[off_j], em1[off_j]):
                        timing_meta_eq_count += 1
                    else:
                        p_orig = pairs[idx_j]
                        xw1_fixed = _equalize_timing_twin_meta_only_bf16(
                            fe_meta_legacy,
                            p_orig.member_0.waveform,
                            p_orig.member_1.waveform,
                            p_orig.member_1.metadata,
                            em0[off_j : off_j + 1],
                            p_orig.pair_id,
                        )
                        pairs[idx_j] = replace(
                            p_orig,
                            member_1=replace(p_orig.member_1, waveform=xw1_fixed),
                        )
                        timing_meta_eq_count += 1

    if endpoint == "continuous_c5_phase" and fe_power_check is not None:
        with torch.no_grad():
            for st in range(0, len(pairs), 128):
                en = min(st + 128, len(pairs))
                bx0 = np.stack([pairs[j].member_0.waveform for j in range(st, en)], axis=0)
                bx1 = np.stack([pairs[j].member_1.waveform for j in range(st, en)], axis=0)
                bm = [pairs[j].member_0.metadata for j in range(st, en)]
                ep0 = fe_power_check(bx0, bm, out_dtype=torch.bfloat16)
                ep1 = fe_power_check(bx1, bm, out_dtype=torch.bfloat16)
                for off_j in range(en - st):
                    idx_j = st + off_j
                    if torch.equal(ep0[off_j], ep1[off_j]):
                        c5_eq_count += 1
                    else:
                        raise RuntimeError(
                            f"Antipodal C5 twin failed exact BF16 power_only torch.equal: {pairs[idx_j].pair_id}"
                        )

    swapped_pairs: list[Phase1TwinPair] = []
    for s_idx in range(8):
        st = s_idx * per_stratum
        en = st + per_stratum
        sl = pairs[st:en]

        buckets: dict[tuple[Any, ...], list[int]] = {}
        for k_idx, p_item in enumerate(sl):
            if endpoint == "onset_and_offset":
                ckey: tuple[Any, ...] = (int(p_item.member_0.metadata.valid_samples), PAGE_SAMPLES)
            else:
                ckey = (int(p_item.member_0.metadata.valid_samples), p_item.template_id)
            buckets.setdefault(ckey, []).append(k_idx)

        pi_map: dict[int, int] = {}
        for ckey, b_indices in buckets.items():
            if len(b_indices) < 2:
                raise RuntimeError(f"Swap bucket {ckey} in {sl[0].stratum_id} has < 2 items")
            order = np.array(b_indices, dtype=int)
            swap_rng.shuffle(order)
            if endpoint == "onset_and_offset":

                def _has_timing_conflict(ord_arr: np.ndarray) -> bool:
                    for pos_i in range(len(ord_arr)):
                        r_p = sl[int(ord_arr[pos_i])]
                        d_p = sl[int(ord_arr[(pos_i + 1) % len(ord_arr)])]
                        on0_r, off0_r = r_p.member_0.target_value
                        on0_d, off0_d = d_p.member_0.target_value
                        on1_r, off1_r = r_p.member_1.target_value
                        on1_d, off1_d = d_p.member_1.target_value
                        if (abs(on0_d - on0_r) <= 256 and abs(off0_d - off0_r) <= 256) or (
                            abs(on1_d - on1_r) <= 256 and abs(off1_d - off1_r) <= 256
                        ):
                            return True
                    return False

                conflict = _has_timing_conflict(order)
                for _retry in range(24):
                    if not conflict:
                        break
                    swap_rng.shuffle(order)
                    conflict = _has_timing_conflict(order)
                if conflict:
                    pos_list = [i for i in b_indices if sl[i].member_0.polarity > 0]
                    neg_list = [i for i in b_indices if sl[i].member_0.polarity < 0]
                    if len(pos_list) == len(neg_list) and len(pos_list) > 0:
                        alt = []
                        for p_i, n_i in zip(pos_list, neg_list):
                            alt.append(p_i)
                            alt.append(n_i)
                        alt_arr = np.array(alt, dtype=int)
                        if not _has_timing_conflict(alt_arr):
                            order = alt_arr
            for pos_i in range(len(order)):
                pi_map[int(order[pos_i])] = int(order[(pos_i + 1) % len(order)])

        for k_idx, p_orig in enumerate(sl):
            donor = sl[pi_map[k_idx]]
            assert donor.pair_id != p_orig.pair_id
            sw_pid = f"{p_orig.pair_id}_swap"
            sw_m0 = replace(
                p_orig.member_0,
                example_id=f"{p_orig.member_0.example_id}_swap",
                waveform=donor.member_0.waveform,
                pair_id=sw_pid,
                donor_pair_id=donor.pair_id,
                donor_target_value=donor.member_0.target_value,
            )
            sw_m1 = replace(
                p_orig.member_1,
                example_id=f"{p_orig.member_1.example_id}_swap",
                waveform=donor.member_1.waveform,
                pair_id=sw_pid,
                donor_pair_id=donor.pair_id,
                donor_target_value=donor.member_1.target_value,
            )
            swapped_pairs.append(
                Phase1TwinPair(
                    pair_id=sw_pid,
                    endpoint=endpoint,
                    split=split,
                    stratum_id=p_orig.stratum_id,
                    template_id=p_orig.template_id,
                    member_0=sw_m0,
                    member_1=sw_m1,
                )
            )

    return Phase1EndpointSuite(
        endpoint=endpoint,
        split=split,
        pairs=tuple(pairs),
        swapped_pairs=tuple(swapped_pairs),
        stratum_counts=stratum_counts,
        c5_bf16_power_equal_count=c5_eq_count,
        timing_meta_equal_count=timing_meta_eq_count,
    )


def verify_phase2_split_disjointness(
    existing_split_examples: Mapping[str, Sequence[AtomicWaveformExample]],
    phase1_train_suites: Mapping[str, Phase1EndpointSuite],
    phase1_promo_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_train_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_calib_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_eval_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_heldout_suites: Mapping[str, Phase1EndpointSuite],
    phase2_ssl_eval_proxy_suites: Mapping[str, Phase1EndpointSuite],
    phase2_probe_train_suites: Mapping[str, Phase1EndpointSuite],
    phase2_promo_suites: Mapping[str, Phase1EndpointSuite],
    phase2_heldout_suites: Mapping[str, Phase1EndpointSuite],
    phase2_ssl_suites: Mapping[str, Sequence[AtomicWaveformExample]] | None = None,
) -> dict[str, Any]:
    """Verify zero overlap across all 21 splits (8 atomic + 2 Phase 1 + 4 Option A + 4 Phase 2 eval + 3 Phase 2 SSL)."""
    from .phase2_ssl_data import PHASE2_SSL_NAMESPACES, generate_phase2_ssl_parent_batch

    ns_groups: tuple[tuple[str, Mapping[str, Mapping[str, Any]]], ...] = (
        ("atomic", SPLIT_NAMESPACES),
        ("phase1", PHASE1_SPLIT_NAMESPACES),
        ("opt_a", OPT_A_SPLIT_NAMESPACES),
        ("phase2_eval", PHASE2_SPLIT_NAMESPACES),
        ("phase2_ssl", PHASE2_SSL_NAMESPACES),
    )
    key_owners: dict[str, list[str]] = {}
    all_fs: list[float] = []
    all_fc: list[float] = []
    all_seeds: list[int] = []
    all_pg: list[str] = []
    all_pid: list[str] = []
    for grp_name, ns_map in ns_groups:
        for k, ns in ns_map.items():
            key_owners.setdefault(k, []).append(grp_name)
            all_fs.extend(float(x) for x in ns["fs_pool"])
            all_fc.extend(float(x) for x in ns["fc_pool"])
            all_seeds.append(int(ns["seed_base"]))
            if "m3b_seed_base" in ns:
                all_seeds.append(int(ns["m3b_seed_base"]))
            all_pg.append(str(ns["pg_prefix"]))
            all_pid.append(str(ns["pid_prefix"]))

    dict_key_collisions = {k: v for k, v in key_owners.items() if len(v) > 1}
    pool_ok = (
        len(all_fs) == len(set(all_fs))
        and len(all_fc) == len(set(all_fc))
        and len(all_seeds) == len(set(all_seeds))
        and len(all_pg) == len(set(all_pg))
        and len(all_pid) == len(set(all_pid))
    )

    def _flatten_suites(suites: Mapping[str, Phase1EndpointSuite]) -> list[AtomicWaveformExample]:
        return [
            _to_atomic_shim(ex)
            for su in suites.values()
            for p in su.pairs
            for ex in (p.member_0, p.member_1)
        ]

    split_map: dict[str, list[AtomicWaveformExample]] = {
        k: list(v) for k, v in existing_split_examples.items()
    }
    split_map["phase1_probe_train"] = _flatten_suites(phase1_train_suites)
    split_map["phase1_promotion"] = _flatten_suites(phase1_promo_suites)
    split_map["opt_a_train"] = _flatten_suites(opt_a_train_suites)
    split_map["opt_a_calib"] = _flatten_suites(opt_a_calib_suites)
    split_map["opt_a_eval"] = _flatten_suites(opt_a_eval_suites)
    split_map["opt_a_heldout_tpl"] = _flatten_suites(opt_a_heldout_suites)
    split_map["phase2_ssl_eval_proxy"] = _flatten_suites(phase2_ssl_eval_proxy_suites)
    split_map["phase2_probe_train"] = _flatten_suites(phase2_probe_train_suites)
    split_map["phase2_promotion"] = _flatten_suites(phase2_promo_suites)
    split_map["phase2_heldout_tpl"] = _flatten_suites(phase2_heldout_suites)

    if phase2_ssl_suites is not None:
        for ssl_split in PHASE2_SSL_NAMESPACES:
            split_map[ssl_split] = list(phase2_ssl_suites[ssl_split])
    else:
        for ssl_split, ns in PHASE2_SSL_NAMESPACES.items():
            batch = generate_phase2_ssl_parent_batch(
                step_idx=0,
                batch_size=4,
                seed=int(ns["seed_base"]),
                split=ssl_split,
                parent_len_override=PAGE_SAMPLES,
            )
            ssl_exs: list[AtomicWaveformExample] = []
            x_np = batch["x_parent"].cpu().numpy()
            for b, meta in enumerate(batch["metadata"]):
                ssl_exs.append(
                    AtomicWaveformExample(
                        example_id=f"{ns['pid_prefix']}_{b:04d}",
                        split=ssl_split,
                        family="phase2_ssl_audit",
                        subfamily=ssl_split,
                        parent_group_id=f"{ns['pg_prefix']}_{b:04d}",
                        stratum_id=ssl_split,
                        pages=(x_np[b],),
                        metadata=(meta,),
                        prompt_text="",
                        required_slots=(),
                        targets=(AtomicSlotTarget(slot="audit", kind="scalar", value=0.0),),
                        gold_evidence=(),
                        gold_json="{}",
                        window_total_samples=PAGE_SAMPLES,
                        answerable=True,
                        param_signature=(
                            ssl_split,
                            int(ns["seed_base"]),
                            str(ns["pg_prefix"]),
                            str(ns["pid_prefix"]),
                            float(meta.sample_rate_hz) if meta.sample_rate_hz is not None else None,
                            float(meta.center_freq_hz) if meta.center_freq_hz is not None else None,
                            b,
                        ),
                    )
                )
            split_map[ssl_split] = ssl_exs

    multi = verify_multi_split_zero_leakage(split_map)
    return {
        "namespace_pools_disjoint": bool(pool_ok),
        "dict_key_collisions": dict_key_collisions,
        "total_splits": len(split_map),
        "multi_split_audit": multi,
        "passed": bool((not dict_key_collisions) and pool_ok and multi["passed"]),
    }


# ---------------------------------------------------------------------------
# 2. Safe Phase2ProtectedRelationalFrontend Adapters & P0 Preservation Audit
# ---------------------------------------------------------------------------


def clone_phase2_ablation_modes(
    frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
    *,
    device: torch.device | str | None = None,
    lane_mode_override: LaneMode | None = None,
    rho_override: float | None = None,
) -> dict[str, Phase2ProtectedRelationalFrontend | ReversibleIQFrontend]:
    """Safely clone ``full``, ``power_only``, and ``meta_only`` without mutating ``frontend``.

    Preserves ``orth_proj`` & ``relational_encoder`` for ``Phase2ProtectedRelationalFrontend``,
    and delegates directly to ``clone_frontend_ablation_modes`` for bare ``ReversibleIQFrontend``.
    """
    if isinstance(frontend, ReversibleIQFrontend):
        return dict(clone_frontend_ablation_modes(frontend, device=device))

    if not isinstance(frontend, Phase2ProtectedRelationalFrontend):
        raise TypeError(f"Unsupported frontend type: {type(frontend)!r}")

    dev = torch.device(device) if device is not None else _frontend_device(frontend)
    eff_rho = float(frontend.rho if rho_override is None else rho_override)
    eff_lane: LaneMode = frontend.lane_mode if lane_mode_override is None else lane_mode_override

    out: dict[str, Phase2ProtectedRelationalFrontend | ReversibleIQFrontend] = {}
    for mode in ("full", "power_only", "meta_only"):
        fe_m = copy.deepcopy(frontend)
        fe_m.ablation_mode = mode
        fe_m.rho = eff_rho
        fe_m.lane_mode = eff_lane
        fe_m.to(dev)
        fe_m.eval()
        for param in fe_m.parameters():
            param.requires_grad_(False)
        fe_m.reset_call_counters()
        out[mode] = fe_m
    return out


def clone_phase2_nuisance_lane(
    frontend: Phase2ProtectedRelationalFrontend,
    lane_mode: LaneMode,
    *,
    device: torch.device | str | None = None,
) -> Phase2ProtectedRelationalFrontend:
    """Create a matched ``full``-mode clone with ``lane_mode`` set to a nuisance control."""
    if lane_mode not in ("relational", "constant", "random", "shuffled_mismatch"):
        raise ValueError(f"Unknown lane_mode={lane_mode!r}")
    clones = clone_phase2_ablation_modes(frontend, device=device, lane_mode_override=lane_mode)
    fe_lane = clones["full"]
    assert isinstance(fe_lane, Phase2ProtectedRelationalFrontend)
    return fe_lane


def load_phase2_candidate_checkpoint(
    candidate_ckpt: Path | str,
    *,
    stage14b_ckpt: Path | str | None = None,
    expected_stage14b_sha256: str | None = None,
    device: torch.device | str = "cpu",
    rho_override: float | None = None,
) -> tuple[Phase2ProtectedRelationalFrontend, ReversibleIQFrontend, dict[str, Any]]:
    """Load a Phase 2 candidate checkpoint alongside its frozen Stage 14B QR baseline."""
    cand_p = Path(candidate_ckpt)
    if not cand_p.is_file():
        raise FileNotFoundError(f"Phase 2 candidate checkpoint not found: {cand_p.name}")

    payload = torch.load(cand_p, map_location="cpu", weights_only=True)
    if not isinstance(payload, Mapping):
        raise RuntimeError("Candidate checkpoint must be a mapping")

    # Resolve legacy QR baseline frontend
    if stage14b_ckpt is not None and str(stage14b_ckpt).strip():
        qr_fe, qr_info = load_phase1_frontend_checkpoint(
            stage14b_ckpt,
            expected_sha256=expected_stage14b_sha256,
            device=device,
        )
    elif any(k in payload for k in ("phase2_frontend_state_dict", "legacy_frontend_state_dict", "frontend_state_dict")):
        full_sd = payload.get("phase2_frontend_state_dict") or payload.get("frontend_state_dict") or {}
        if isinstance(full_sd, Mapping) and any(str(k).startswith("legacy_frontend.") for k in full_sd):
            leg_sd = {
                str(k)[len("legacy_frontend.") :]: v
                for k, v in full_sd.items()
                if str(k).startswith("legacy_frontend.")
            }
        elif "legacy_frontend_state_dict" in payload:
            leg_sd = dict(payload["legacy_frontend_state_dict"])
        elif "frontend_state_dict" in payload:
            leg_sd = dict(payload["frontend_state_dict"])
        else:
            raise RuntimeError("phase2_frontend_state_dict missing 'legacy_frontend.' keys")
        raw_w = leg_sd.get("raw_proj.raw_weight")
        hidden_size = int(raw_w.shape[0]) if isinstance(raw_w, torch.Tensor) else int(payload.get("hidden_size", 2560))
        beta_init = float(payload.get("beta_init", 0.655775))
        qr_fe = ReversibleIQFrontend(hidden_size=hidden_size, beta_init=beta_init, learn_beta=True, seed=14001)
        qr_fe.load_state_dict(leg_sd, strict=True)
        qr_fe.to(device=device).eval()
        for p in qr_fe.parameters():
            p.requires_grad_(False)
        qr_info = {
            "schema": "embedded_legacy_frontend",
            "checkpoint_name": cand_p.name,
            "hidden_size": hidden_size,
            "isometry_max_error": float(qr_fe.max_isometry_error()["max"]),
        }
    else:
        raise RuntimeError("Neither --stage14b-ckpt nor embedded legacy frontend state_dict was provided")

    ckpt_s14_sha = str(payload.get("stage14b_sha256") or "").strip()
    if ckpt_s14_sha:
        if (
            ckpt_s14_sha != "synthetic_smoke_legacy"
            and "sha256" in qr_info
            and ckpt_s14_sha != str(qr_info["sha256"]).strip()
        ):
            raise RuntimeError(
                f"Candidate stage14b_sha256={ckpt_s14_sha} != loaded stage14b sha256={qr_info['sha256']}"
            )
        if expected_stage14b_sha256 and ckpt_s14_sha != str(expected_stage14b_sha256).strip():
            raise RuntimeError(
                f"Candidate stage14b_sha256={ckpt_s14_sha} != expected_stage14b_sha256={expected_stage14b_sha256}"
            )

    d_rel = int(payload.get("d_rel", DEFAULT_D_REL))
    c_complex = int(payload.get("c_complex", DEFAULT_C_COMPLEX))
    c_real = int(payload.get("c_real", DEFAULT_C_REAL))
    num_heads = int(payload.get("num_heads", DEFAULT_NUM_HEADS))
    r_loc = int(payload.get("r_loc", DEFAULT_R_LOC))
    enc_seed = int(payload.get("seed", 24101))
    rho = float(payload.get("rho", DEFAULT_RHO) if rho_override is None else rho_override)
    orth_mode: OrthMode = str(payload.get("orth_mode", "joint"))  # type: ignore[assignment]
    lane_mode: LaneMode = str(payload.get("lane_mode", "relational"))  # type: ignore[assignment]
    encoder_mode: EncoderMode = str(payload.get("encoder_mode", "global_4layer"))  # type: ignore[assignment]

    # Clone legacy weights for candidate wrapper without mutating qr_fe
    cand_leg = clone_frontend_ablation_modes(qr_fe, device=device)["full"]
    rel_enc = ComplexRelationalEncoder(
        d_rel=d_rel,
        c_complex=c_complex,
        c_real=c_real,
        num_heads=num_heads,
        r_loc=r_loc,
        encoder_mode=encoder_mode,
        seed=enc_seed,
    ).to(device=device)

    full_sd = payload.get("phase2_frontend_state_dict") or payload.get("frontend_state_dict")
    if isinstance(full_sd, Mapping) and any(str(k).startswith("relational_encoder.") for k in full_sd):
        rel_sd = {
            str(k)[len("relational_encoder.") :]: v
            for k, v in full_sd.items()
            if str(k).startswith("relational_encoder.")
        }
        rel_enc.load_state_dict(rel_sd, strict=True)
    elif "relational_encoder_state_dict" in payload:
        rel_enc.load_state_dict(payload["relational_encoder_state_dict"], strict=True)
    else:
        raise RuntimeError("Candidate checkpoint missing relational_encoder weights")

    cand_fe = Phase2ProtectedRelationalFrontend(
        cand_leg,
        relational_encoder=rel_enc,
        rho=rho,
        d_rel=d_rel,
        orth_mode=orth_mode,
        lane_mode=lane_mode,
        freeze_legacy_raw_meta=True,
        freeze_legacy_spec=True,
    ).to(device=device)

    if isinstance(full_sd, Mapping) and any(str(k).startswith("orth_proj.") for k in full_sd):
        orth_sd = {
            str(k)[len("orth_proj.") :]: v
            for k, v in full_sd.items()
            if str(k).startswith("orth_proj.")
        }
        cand_fe.orth_proj.load_state_dict(orth_sd, strict=True)
    elif "orth_proj_state_dict" in payload:
        cand_fe.orth_proj.load_state_dict(payload["orth_proj_state_dict"], strict=True)

    cand_fe.eval()
    for p in cand_fe.parameters():
        p.requires_grad_(False)
    orth_report = cand_fe.verify_orthogonality(tol=1e-4, raise_on_fail=True)

    scr_meta = payload.get("screen_metadata", {})
    meta = {
        "candidate_checkpoint_name": cand_p.name,
        "schema": str(payload.get("schema", "")),
        "arm_name": payload.get("arm_name"),
        "step_name": payload.get("step_name"),
        "seed": payload.get("seed"),
        "hidden_size": int(cand_fe.hidden_size),
        "rho": float(cand_fe.rho),
        "d_rel": int(cand_fe.d_rel),
        "c_complex": int(rel_enc.c_complex),
        "c_real": int(rel_enc.c_real),
        "num_heads": int(rel_enc.num_heads),
        "r_loc": int(rel_enc.r_loc),
        "orth_mode": cand_fe.orth_mode,
        "lane_mode": cand_fe.lane_mode,
        "encoder_mode": cand_fe.relational_encoder.encoder_mode,
        "screen_metadata": dict(scr_meta) if isinstance(scr_meta, Mapping) else {},
        "orthogonality": orth_report,
        "stage14b_info": qr_info,
        "external_decoder_attached": False,
    }
    return cand_fe, qr_fe, meta


on_arm_complete: Callable[[Mapping[str, Any]], None] | None = None
_ORIG_FIT_OPT_A_PROBE = fit_opt_a_probe


@dataclass
class _Phase2EvalCache:
    """In-memory, zero-semantic-change evaluation cache shared across arms in a single eval run."""

    qr_factors: dict[
        tuple[str, str],
        tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor],
    ] = field(default_factory=dict)
    orth_u_cache: dict[tuple[str, str], torch.Tensor] = field(default_factory=dict)
    legacy_feats_cache: dict[tuple[Any, ...], tuple[torch.Tensor, torch.Tensor, torch.Tensor]] = field(
        default_factory=dict
    )
    legacy_emb_ep_key: Any = None
    legacy_emb_ep_cache: dict[tuple[Any, ...], tuple[torch.Tensor, torch.Tensor, torch.Tensor]] = field(
        default_factory=dict
    )
    rel_h_cache: dict[tuple[Any, ...], torch.Tensor] = field(default_factory=dict)
    dsp_cache: dict[tuple[Any, ...], dict[str, Any]] = field(default_factory=dict)
    ablation_ctrl_cache: dict[tuple[Any, ...], dict[str, Any]] = field(default_factory=dict)
    lane_probe_cache: dict[tuple[Any, ...], dict[str, Any]] = field(default_factory=dict)
    full_probe_cache: dict[tuple[Any, ...], dict[str, Any]] = field(default_factory=dict)
    p0_legacy_stress_cache: dict[tuple[Any, ...], dict[str, Any]] = field(default_factory=dict)
    p0_stress_suite_cache: dict[int, tuple[np.ndarray, list[AcquisitionMetadata], list[Any]]] = field(
        default_factory=dict
    )
    p0_stress_feats_cache: dict[tuple[Any, ...], tuple[torch.Tensor, torch.Tensor, torch.Tensor]] = field(
        default_factory=dict
    )
    p0_leg_stress_emb_cache: dict[tuple[Any, ...], tuple[torch.Tensor, np.ndarray]] = field(
        default_factory=dict
    )
    p0_c5_dict_cache: dict[tuple[Any, ...], dict[str, Any]] = field(default_factory=dict)
    p0_ctrl_suites_cache: dict[tuple[Any, ...], dict[str, Any]] = field(default_factory=dict)
    coord_mask_cache: dict[
        tuple[Any, ...],
        tuple[
            torch.Tensor,
            torch.Tensor,
            torch.Tensor,
            torch.Tensor,
            torch.Tensor,
            torch.Tensor,
            torch.Tensor,
        ],
    ] = field(default_factory=dict)


def _tensor_sha256(t: torch.Tensor) -> str:
    tc = t.detach().cpu().contiguous()
    if tc.dtype == torch.bfloat16:
        arr = tc.view(torch.uint8).numpy()
    elif tc.dtype == torch.bool:
        arr = tc.to(torch.uint8).numpy()
    else:
        arr = tc.numpy()
    h = hashlib.sha256()
    h.update(f"{tuple(tc.shape)}:{tc.dtype}:".encode("utf-8"))
    h.update(arr.tobytes())
    return h.hexdigest()


def _module_state_sha256(mod: nn.Module) -> str:
    h = hashlib.sha256()
    for name, val in sorted(mod.state_dict().items(), key=lambda kv: str(kv[0])):
        h.update(str(name).encode("utf-8"))
        h.update(_tensor_sha256(val).encode("ascii"))
    return h.hexdigest()


def _get_cached_legacy_qr(
    legacy: ReversibleIQFrontend,
    eval_cache: _Phase2EvalCache | None,
    legacy_sha: str,
    dev: torch.device,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    key = (legacy_sha, str(dev))
    if eval_cache is not None and key in eval_cache.qr_factors:
        return eval_cache.qr_factors[key]
    with torch.inference_mode():
        q_r = legacy.raw_proj.orthogonal_weight().detach()
        q_s = legacy.spec_proj.orthogonal_weight().detach()
        q_m = legacy.meta_proj.orthogonal_weight().detach()
        beta_r = legacy.raw_proj.beta.detach()
        beta_s = legacy.spec_proj.beta.detach()
        beta_m = legacy.meta_proj.beta.detach()
    bundle = (q_r, q_s, q_m, beta_r, beta_s, beta_m)
    if eval_cache is not None:
        eval_cache.qr_factors[key] = bundle
    return bundle


def _get_cached_orth_u(
    fe: Phase2ProtectedRelationalFrontend,
    eval_cache: _Phase2EvalCache | None,
    legacy_sha: str,
    dev: torch.device,
) -> tuple[torch.Tensor, str]:
    u_param_sha = _tensor_sha256(fe.orth_proj.raw_u_weight)
    u_key_str = f"{legacy_sha}:{fe.orth_proj.orth_mode}:{int(fe.d_rel)}:{u_param_sha}"
    cache_key = (u_key_str, str(dev))
    if eval_cache is not None and cache_key in eval_cache.orth_u_cache:
        return eval_cache.orth_u_cache[cache_key], u_key_str
    with torch.inference_mode():
        u = fe.orth_proj.orthogonal_u().detach()
    if eval_cache is not None:
        eval_cache.orth_u_cache[cache_key] = u
    return u, u_key_str


def _fit_opt_a_probe_fast(
    *,
    endpoint: str,
    probe_kind: str,
    train_tokens: torch.Tensor,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example],
    d_model: int,
    coord_scale: float = 1.0,
    initial_state_dict: Mapping[str, torch.Tensor] | None = None,
    device: torch.device | str = "cpu",
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    seed: int = 2_241_900,
    y_all: torch.Tensor | None = None,
) -> tuple[nn.Module, dict[str, Any]]:
    """Zero-semantic-change fast path for ``fit_opt_a_probe`` deferring CUDA ``.item()`` syncs."""
    if fit_opt_a_probe is not _ORIG_FIT_OPT_A_PROBE:
        return fit_opt_a_probe(
            endpoint=endpoint,
            probe_kind=probe_kind,
            train_tokens=train_tokens,
            train_coords=train_coords,
            train_mask=train_mask,
            train_examples=train_examples,
            d_model=d_model,
            coord_scale=coord_scale,
            initial_state_dict=initial_state_dict,
            device=device,
            epochs=epochs,
            batch_size=batch_size,
            lr=lr,
            weight_decay=weight_decay,
            seed=seed,
            y_all=y_all,
        )

    torch.manual_seed(int(seed))
    dev = torch.device(device)
    out_dim = _endpoint_out_dim(endpoint)
    if probe_kind == "linear":
        probe: nn.Module = Phase1LinearProbe(d_model=d_model, out_dim=out_dim)
    elif probe_kind == "shallow":
        probe = CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=out_dim, coord_scale=coord_scale)
    else:
        raise ValueError(f"Unknown probe_kind={probe_kind!r}")

    if initial_state_dict is not None:
        sd_to_load = {k: v.clone() for k, v in initial_state_dict.items()}
        if isinstance(probe, CalibratedPhase1ShallowProbe) and "coord_scale" in sd_to_load:
            sd_to_load["coord_scale"] = torch.tensor(float(coord_scale), dtype=torch.float32)
        probe.load_state_dict(sd_to_load, strict=True)
        if isinstance(probe, CalibratedPhase1ShallowProbe):
            probe.set_coord_scale(float(coord_scale))

    n_params = count_trainable_params(probe)
    if n_params > PHASE1_MAX_READER_PARAMS:
        raise ValueError(f"Probe param count {n_params} exceeded cap {PHASE1_MAX_READER_PARAMS}")

    probe.to(dev)
    probe.train()
    n_samples = int(train_tokens.shape[0])

    own_tokens = train_tokens.device != dev
    own_coords = train_coords.device != dev
    own_mask = train_mask.device != dev
    staged_tokens = train_tokens.to(dev) if own_tokens else train_tokens
    staged_coords = train_coords.to(dev) if own_coords else train_coords
    staged_mask = train_mask.to(dev) if own_mask else train_mask
    if y_all is None:
        y_src = _build_targets_tensor(endpoint, train_examples)
        own_y = True
        staged_y = y_src.to(dev) if y_src.device != dev else y_src
    else:
        own_y = y_all.device != dev
        staged_y = y_all.to(dev) if own_y else y_all

    opt = torch.optim.AdamW(probe.parameters(), lr=float(lr), weight_decay=float(weight_decay))
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_samples + bsz - 1) // bsz)
    total_steps = n_epochs * steps_per_ep
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=total_steps, eta_min=float(lr) * 0.05)

    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    is_shallow = isinstance(probe, CalibratedPhase1ShallowProbe)
    loss_vec = torch.empty((total_steps,), dtype=torch.float32, device=dev)
    tw_vec = torch.empty((total_steps,), dtype=torch.float32, device=dev) if is_shallow else None
    tb_vec = torch.empty((total_steps,), dtype=torch.float32, device=dev) if is_shallow else None
    cw_vec = torch.empty((total_steps,), dtype=torch.float32, device=dev) if is_shallow else None
    zero_scalar = torch.zeros((), dtype=torch.float32, device=dev)

    step_idx = 0
    try:
        for _ep_idx in range(1, n_epochs + 1):
            perm = torch.randperm(n_samples, generator=gen)
            if dev.type != "cpu":
                perm = perm.to(dev)
            for st in range(0, n_samples, bsz):
                idx0 = step_idx
                step_idx += 1
                idx = perm[st : st + bsz]
                bx = staged_tokens[idx]
                bc = staged_coords[idx]
                bm = staged_mask[idx]
                by = staged_y[idx]

                opt.zero_grad(set_to_none=True)
                pred = probe(bx, bc, bm)
                loss = _compute_probe_loss(endpoint, pred, by)
                loss_vec[idx0] = loss.detach()
                loss.backward()
                torch.nn.utils.clip_grad_norm_(probe.parameters(), 1.0)

                if is_shallow:
                    assert tw_vec is not None and tb_vec is not None and cw_vec is not None
                    tw_vec[idx0] = (
                        probe.tok_proj.weight.grad.norm()
                        if probe.tok_proj.weight.grad is not None
                        else zero_scalar
                    )
                    tb_vec[idx0] = (
                        probe.tok_proj.bias.grad.norm()
                        if probe.tok_proj.bias.grad is not None
                        else zero_scalar
                    )
                    cw_vec[idx0] = (
                        probe.coord_proj.weight.grad.norm()
                        if probe.coord_proj.weight.grad is not None
                        else zero_scalar
                    )

                opt.step()
                sched.step()

        all_finite_t = torch.isfinite(loss_vec).all()
        if is_shallow:
            assert tw_vec is not None and tb_vec is not None and cw_vec is not None
            all_finite_t = (
                all_finite_t
                & torch.isfinite(tw_vec).all()
                & torch.isfinite(tb_vec).all()
                & torch.isfinite(cw_vec).all()
            )
        all_finite = bool(all_finite_t.item())
    finally:
        if own_tokens:
            del staged_tokens
        if own_coords:
            del staged_coords
        if own_mask:
            del staged_mask
        if own_y:
            del staged_y
        if dev.type == "cuda" and own_tokens:
            torch.cuda.empty_cache()

    if not all_finite:
        return fit_opt_a_probe(
            endpoint=endpoint,
            probe_kind=probe_kind,
            train_tokens=train_tokens,
            train_coords=train_coords,
            train_mask=train_mask,
            train_examples=train_examples,
            d_model=d_model,
            coord_scale=coord_scale,
            initial_state_dict=initial_state_dict,
            device=device,
            epochs=epochs,
            batch_size=batch_size,
            lr=lr,
            weight_decay=weight_decay,
            seed=seed,
            y_all=y_all,
        )

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)

    final_loss = float(loss_vec[-1].item())
    grad_snapshots: dict[str, dict[str, float]] = {}
    mean_tw = 0.0
    mean_tb = 0.0
    mean_cw = 0.0
    if is_shallow:
        assert tw_vec is not None and tb_vec is not None and cw_vec is not None
        tw_arr = tw_vec.detach().cpu().numpy().astype(np.float64)
        tb_arr = tb_vec.detach().cpu().numpy().astype(np.float64)
        cw_arr = cw_vec.detach().cpu().numpy().astype(np.float64)
        mean_tw = float(np.mean(tw_arr)) if len(tw_arr) > 0 else 0.0
        mean_tb = float(np.mean(tb_arr)) if len(tb_arr) > 0 else 0.0
        mean_cw = float(np.mean(cw_arr)) if len(cw_arr) > 0 else 0.0

        def _snap(i: int) -> dict[str, float]:
            g_tw = float(tw_arr[i])
            g_tb = float(tb_arr[i])
            g_cw = float(cw_arr[i])
            return {
                "tok_proj_weight": g_tw,
                "tok_proj_bias": g_tb,
                "coord_proj_weight": g_cw,
                "ratio_tok_to_coord": g_tw / max(g_cw, 1e-12),
            }

        if total_steps >= 1:
            grad_snapshots["step_1"] = _snap(0)
        milestone_epochs = {1, max(1, n_epochs // 2), n_epochs}
        for ep_idx in sorted(milestone_epochs):
            last_idx = ep_idx * steps_per_ep - 1
            if 0 <= last_idx < total_steps:
                grad_snapshots[f"epoch_{ep_idx}"] = _snap(last_idx)

    telemetry = {
        "n_params": int(n_params),
        "total_steps": int(step_idx),
        "final_loss": float(final_loss),
        "grad_snapshots": grad_snapshots,
        "grad_mean": {
            "tok_proj_weight": mean_tw,
            "tok_proj_bias": mean_tb,
            "coord_proj_weight": mean_cw,
            "ratio_tok_to_coord": mean_tw / max(mean_cw, 1e-12),
        },
    }
    return probe, telemetry


def run_phase2_p0_preservation_audit(
    frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
    *,
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
    num_c5_pairs: int = 32,
    batch_size: int = 64,
    split_for_controls: str = "phase2_promotion",
    eval_cache: _Phase2EvalCache | None = None,
    use_eval_cache: bool = True,
) -> dict[str, Any]:
    """Run P0 preservation & structural invariant audit for Phase 2 (delegating legacy P0 stress)."""
    frontend.eval()
    legacy = _unwrap_legacy_frontend(frontend)
    dev = _frontend_device(frontend)
    is_phase2 = isinstance(frontend, Phase2ProtectedRelationalFrontend)
    cache = eval_cache if (use_eval_cache and eval_cache is not None) else None
    legacy_sha = _module_state_sha256(legacy) if cache is not None else ""

    # 1. Delegate legacy P0 stress checks strictly to legacy_frontend (cached across arms)
    stress_key = (
        legacy_sha,
        int(num_stress_pages),
        int(num_weak_cases),
        int(num_c5_pairs),
        int(batch_size),
        str(dev),
    )
    if cache is not None and stress_key in cache.p0_legacy_stress_cache:
        legacy_stress = copy.deepcopy(cache.p0_legacy_stress_cache[stress_key])
    else:
        legacy_stress = run_phase1_p0_stress_checks(
            legacy,
            num_stress_pages=int(num_stress_pages),
            num_weak_cases=int(num_weak_cases),
            num_c5_pairs=int(num_c5_pairs),
            batch_size=int(batch_size),
        )
        if cache is not None:
            cache.p0_legacy_stress_cache[stress_key] = copy.deepcopy(legacy_stress)

    clones = clone_phase2_ablation_modes(frontend, device=dev)
    fe_full = clones["full"]
    fe_pow = clones["power_only"]
    fe_meta = clones["meta_only"]

    if is_phase2:
        assert isinstance(frontend, Phase2ProtectedRelationalFrontend)
        orth_report = frontend.verify_orthogonality(tol=1e-4, raise_on_fail=False)
        orth_ok = bool(orth_report["passed"])
    else:
        iso = legacy.max_isometry_error()
        orth_report = {
            "passed": bool(iso["max"] < 1e-4),
            "orth_mode": "legacy_qr",
            "max_isometry_error": float(iso["max"]),
            "max_cross_u_error": 0.0,
        }
        orth_ok = bool(orth_report["passed"])

    # 2. Verify bitwise BF16 raw+meta equality & reconstruction parity + Phase 2 NRMSE/silence
    n_stress_i = int(num_stress_pages)
    if cache is not None and n_stress_i in cache.p0_stress_suite_cache:
        pages, metas, recs = cache.p0_stress_suite_cache[n_stress_i]
    else:
        pages, metas, recs = generate_stress_suite_1000(num_pages=n_stress_i, seed=14001)
        if cache is not None:
            cache.p0_stress_suite_cache[n_stress_i] = (pages, metas, recs)

    bsz_stress = max(1, int(batch_size))
    leg_emb_key = (legacy_sha, n_stress_i, bsz_stress, str(dev))
    feats_key = (legacy_sha, n_stress_i, bsz_stress)

    if cache is not None and leg_emb_key in cache.p0_leg_stress_emb_cache:
        emb_leg_cpu, recon_leg_np = cache.p0_leg_stress_emb_cache[leg_emb_key]
    else:
        emb_leg_chunks: list[torch.Tensor] = []
        recon_leg_np = np.zeros_like(pages)
        with torch.inference_mode():
            for st in range(0, len(pages), bsz_stress):
                en = min(st + bsz_stress, len(pages))
                emb_leg_b = legacy(pages[st:en], metas[st:en], out_dtype=torch.bfloat16)
                rec_leg_b = legacy.reconstruct_raw_from_embeddings(emb_leg_b)
                emb_leg_chunks.append(emb_leg_b.cpu())
                recon_leg_np[st:en] = rec_leg_b.cpu().numpy()
        emb_leg_cpu = torch.cat(emb_leg_chunks, dim=0)
        if cache is not None:
            cache.p0_leg_stress_emb_cache[leg_emb_key] = (emb_leg_cpu, recon_leg_np)

    recon_p2 = np.zeros_like(pages)
    raw_meta_bf16_equal = True
    recon_bitwise_equal = True
    meta_st = NUM_RAW_TOKENS + NUM_SPEC_TOKENS

    is_qr_equiv_full = (not is_phase2) or (
        isinstance(fe_full, Phase2ProtectedRelationalFrontend) and float(fe_full.rho) == 0.0
    )

    with torch.inference_mode():
        can_shortcut_qr_full = False
        if cache is not None and is_qr_equiv_full and len(pages) > 0:
            en0 = min(bsz_stress, len(pages))
            emb_p2_0 = fe_full(pages[:en0], metas[:en0], out_dtype=torch.bfloat16).cpu()
            rec_p2_0 = fe_full.reconstruct_raw_from_embeddings(emb_p2_0.to(dev)).cpu().numpy()
            if torch.equal(emb_p2_0, emb_leg_cpu[:en0]) and np.array_equal(rec_p2_0, recon_leg_np[:en0]):
                can_shortcut_qr_full = True
                raw_meta_bf16_equal = True
                recon_bitwise_equal = True
                recon_p2 = recon_leg_np.copy()

        if not can_shortcut_qr_full:
            if cache is not None and isinstance(fe_full, Phase2ProtectedRelationalFrontend) and float(fe_full.rho) > 0.0:
                q_r, q_s, q_m, beta_r, beta_s, beta_m = _get_cached_legacy_qr(legacy, cache, legacy_sha, dev)
                u, _ = _get_cached_orth_u(fe_full, cache, legacy_sha, dev)
                if feats_key in cache.p0_stress_feats_cache:
                    rf_all, sf_all, mf_all = cache.p0_stress_feats_cache[feats_key]
                else:
                    rf_l, sf_l, mf_l = [], [], []
                    for st in range(0, len(pages), bsz_stress):
                        en = min(st + bsz_stress, len(pages))
                        iq_t = _as_complex_page_tensor(pages[st:en], device=dev)
                        rf_b, sf_b, mf_b = legacy.encode_features(iq_t, metas[st:en])
                        rf_l.append(rf_b.cpu())
                        sf_l.append(sf_b.cpu())
                        mf_l.append(mf_b.cpu())
                    rf_all = torch.cat(rf_l, dim=0)
                    sf_all = torch.cat(sf_l, dim=0)
                    mf_all = torch.cat(mf_l, dim=0)
                    cache.p0_stress_feats_cache[feats_key] = (rf_all, sf_all, mf_all)

                rel_sha_p0 = (
                    _module_state_sha256(fe_full.relational_encoder)
                    if fe_full.lane_mode in ("relational", "shuffled_mismatch")
                    else ""
                )
                rel_key_p0 = ("p0_stress", rel_sha_p0, n_stress_i, bsz_stress)
                h_stress_all: torch.Tensor | None = None
                if fe_full.lane_mode in ("relational", "shuffled_mismatch"):
                    if rel_key_p0 in cache.rel_h_cache:
                        h_stress_all = cache.rel_h_cache[rel_key_p0]
                    else:
                        h_chunks: list[torch.Tensor] = []
                        for st in range(0, len(pages), bsz_stress):
                            en = min(st + bsz_stress, len(pages))
                            iq_t = _as_complex_page_tensor(pages[st:en], device=dev)
                            valid_s = torch.tensor(
                                [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in metas[st:en]],
                                device=dev,
                                dtype=torch.long,
                            )
                            h_b = fe_full.relational_encoder(
                                iq_t.unsqueeze(1),
                                valid_samples=valid_s.unsqueeze(1),
                                metadata_pages=[[m] for m in metas[st:en]],
                            )
                            h_chunks.append(h_b.cpu())
                        h_stress_all = torch.cat(h_chunks, dim=0)
                        cache.rel_h_cache[rel_key_p0] = h_stress_all

                a = math.sqrt(1.0 - float(fe_full.rho) ** 2)
                for st in range(0, len(pages), bsz_stress):
                    en = min(st + bsz_stress, len(pages))
                    cur_bsz = en - st
                    raw_emb_b = F.linear(rf_all[st:en].to(dev, dtype=torch.float32), q_r) * beta_r
                    meta_emb_b = F.linear(mf_all[st:en].to(dev, dtype=torch.float32), q_m) * beta_m
                    spec_base_b = F.linear(sf_all[st:en].to(dev, dtype=torch.float32), q_s)
                    if fe_full.lane_mode == "relational":
                        assert h_stress_all is not None
                        h_b = h_stress_all[st:en].to(dev)
                    elif fe_full.lane_mode == "shuffled_mismatch":
                        assert h_stress_all is not None
                        perm = torch.tensor([(b + 1) % cur_bsz for b in range(cur_bsz)], device=dev, dtype=torch.long)
                        h_b = h_stress_all[st:en].to(dev).index_select(0, perm)
                    elif fe_full.lane_mode == "constant":
                        base = fe_full.const_nuisance.to(device=dev, dtype=torch.float32)
                        h_b = base.unsqueeze(0).expand(cur_bsz, NUM_SPEC_TOKENS, fe_full.d_rel)
                    else:
                        gen = torch.Generator(device="cpu").manual_seed(fe_full.nuisance_seed)
                        raw_h = torch.randn((cur_bsz, NUM_SPEC_TOKENS, fe_full.d_rel), generator=gen, dtype=torch.float32)
                        h_b = (raw_h / raw_h.norm(dim=-1, keepdim=True).clamp(min=1e-12)).to(device=dev)
                    rel_orth_b = F.linear(h_b.to(dtype=torch.float32), u)
                    spec_emb_b = beta_s * (a * spec_base_b + float(fe_full.rho) * rel_orth_b)
                    emb_p2 = torch.cat([raw_emb_b, spec_emb_b, meta_emb_b], dim=1).to(dtype=torch.bfloat16)
                    emb_leg = emb_leg_cpu[st:en].to(dev)

                    raw_eq = torch.equal(emb_p2[:, :NUM_RAW_TOKENS, :], emb_leg[:, :NUM_RAW_TOKENS, :])
                    raw_int_eq = torch.equal(
                        emb_p2[:, :NUM_RAW_TOKENS, :].contiguous().view(torch.int16),
                        emb_leg[:, :NUM_RAW_TOKENS, :].contiguous().view(torch.int16),
                    )
                    meta_eq = torch.equal(emb_p2[:, meta_st:, :], emb_leg[:, meta_st:, :])
                    meta_int_eq = torch.equal(
                        emb_p2[:, meta_st:, :].contiguous().view(torch.int16),
                        emb_leg[:, meta_st:, :].contiguous().view(torch.int16),
                    )
                    if not (raw_eq and raw_int_eq and meta_eq and meta_int_eq):
                        raw_meta_bf16_equal = False

                    if st == 0 or not (raw_eq and raw_int_eq):
                        rec_p2_t = fe_full.reconstruct_raw_from_embeddings(emb_p2)
                        rec_p2_np = rec_p2_t.cpu().numpy()
                        if not np.array_equal(rec_p2_np, recon_leg_np[st:en]):
                            recon_bitwise_equal = False
                        recon_p2[st:en] = rec_p2_np
                    else:
                        recon_p2[st:en] = recon_leg_np[st:en]
            else:
                for st in range(0, len(pages), bsz_stress):
                    en = min(st + bsz_stress, len(pages))
                    sub_p = pages[st:en]
                    sub_m = metas[st:en]
                    emb_p2 = fe_full(sub_p, sub_m, out_dtype=torch.bfloat16)
                    emb_leg = emb_leg_cpu[st:en].to(dev)

                    raw_eq = torch.equal(emb_p2[:, :NUM_RAW_TOKENS, :], emb_leg[:, :NUM_RAW_TOKENS, :])
                    raw_int_eq = torch.equal(
                        emb_p2[:, :NUM_RAW_TOKENS, :].contiguous().view(torch.int16),
                        emb_leg[:, :NUM_RAW_TOKENS, :].contiguous().view(torch.int16),
                    )
                    meta_eq = torch.equal(emb_p2[:, meta_st:, :], emb_leg[:, meta_st:, :])
                    meta_int_eq = torch.equal(
                        emb_p2[:, meta_st:, :].contiguous().view(torch.int16),
                        emb_leg[:, meta_st:, :].contiguous().view(torch.int16),
                    )
                    if not (raw_eq and raw_int_eq and meta_eq and meta_int_eq):
                        raw_meta_bf16_equal = False

                    rec_p2_t = fe_full.reconstruct_raw_from_embeddings(emb_p2)
                    rec_p2_np = rec_p2_t.cpu().numpy()
                    if not np.array_equal(rec_p2_np, recon_leg_np[st:en]):
                        recon_bitwise_equal = False
                    recon_p2[st:en] = rec_p2_np

    nz_nrmse = [
        float(
            np.linalg.norm(recon_p2[i].astype(np.complex128) - pages[i].astype(np.complex128))
            / np.linalg.norm(pages[i].astype(np.complex128))
        )
        for i, r in enumerate(recs)
        if r.is_nonzero and r.in_operating_range
    ]
    sil_vals = [float(np.max(np.abs(recon_p2[i]))) for i, r in enumerate(recs) if not r.is_nonzero]
    p2_nrmse_lt_2pct_frac = float(np.mean(np.array(nz_nrmse, dtype=np.float64) < 0.02)) if nz_nrmse else 0.0
    p2_silence_max_abs = float(max(sil_vals)) if sil_vals else 0.0

    # 3. Early-cutoff & exact equality audits for power_only & meta_only
    if isinstance(fe_pow, Phase2ProtectedRelationalFrontend):
        fe_pow.reset_call_counters()
    if isinstance(fe_meta, Phase2ProtectedRelationalFrontend):
        fe_meta.reset_call_counters()

    n_c5_req = max(4, int(num_c5_pairs))
    c5_dict_key = (legacy_sha, n_c5_req, str(dev))
    if cache is not None and c5_dict_key in cache.p0_c5_dict_cache:
        c5_cached = cache.p0_c5_dict_cache[c5_dict_key]
        sp_p, sp_m, sp_meta = c5_cached["sp"]
        ep0_f32_cached, ep1_f32_cached = c5_cached["ep_pow"]
        with torch.inference_mode():
            ep0_chk = fe_pow(sp_p[:1], sp_meta[:1])
            if torch.equal(ep0_chk.cpu(), ep0_f32_cached[:1].cpu()):
                c5_sep_power_max_diff = float(c5_cached["c5_sep_power_max_diff"])
            else:
                ep0_f32 = fe_pow(sp_p, sp_meta)
                ep1_f32 = fe_pow(sp_m, sp_meta)
                c5_sep_power_max_diff = float((ep0_f32 - ep1_f32).abs().max().item())
            ef0_bf16 = fe_full(sp_p, sp_meta, out_dtype=torch.bfloat16)
            ef1_bf16 = fe_full(sp_m, sp_meta, out_dtype=torch.bfloat16)
            c5_sep_full_mean_l2 = float((ef0_bf16.float() - ef1_bf16.float()).flatten(1).norm(dim=-1).mean().item())
    else:
        c5_dict = generate_c5_phase_collision_pairs(num_pairs=n_c5_req, seed=14555)
        sp_p, sp_m, sp_meta = c5_dict["separated_pulse_pairs"]
        with torch.inference_mode():
            ep0_f32 = fe_pow(sp_p, sp_meta)
            ep1_f32 = fe_pow(sp_m, sp_meta)
            ef0_bf16 = fe_full(sp_p, sp_meta, out_dtype=torch.bfloat16)
            ef1_bf16 = fe_full(sp_m, sp_meta, out_dtype=torch.bfloat16)
            c5_sep_power_max_diff = float((ep0_f32 - ep1_f32).abs().max().item())
            c5_sep_full_mean_l2 = float((ef0_bf16.float() - ef1_bf16.float()).flatten(1).norm(dim=-1).mean().item())
        if cache is not None:
            cache.p0_c5_dict_cache[c5_dict_key] = {
                "sp": (sp_p, sp_m, sp_meta),
                "ep_pow": (ep0_f32.cpu(), ep1_f32.cpu()),
                "c5_sep_power_max_diff": c5_sep_power_max_diff,
            }

    ctrl_key = (legacy_sha, split_for_controls, max(16, int(num_c5_pairs)), str(dev))
    if cache is not None and ctrl_key in cache.p0_ctrl_suites_cache:
        cs = cache.p0_ctrl_suites_cache[ctrl_key]
        c5_m0, c5_m1 = cs["c5_m0"], cs["c5_m1"]
        tm_m0, tm_m1 = cs["tm_m0"], cs["tm_m1"]
        with torch.inference_mode():
            b_chk = min(len(c5_m0), bsz_stress)
            c5_p0_chk = fe_pow(
                np.stack([e.waveform for e in c5_m0[:b_chk]], axis=0),
                [e.metadata for e in c5_m0[:b_chk]],
                out_dtype=torch.bfloat16,
            ).cpu()
            tm_e0_chk = fe_meta(
                np.stack([e.waveform for e in tm_m0[:b_chk]], axis=0),
                [e.metadata for e in tm_m0[:b_chk]],
                out_dtype=torch.bfloat16,
            ).cpu()
        if torch.equal(c5_p0_chk, cs["c5_p0"][:b_chk]):
            c5_pow_bf16_eq_all = bool(cs["c5_pow_bf16_eq_all"])
        else:
            with torch.inference_mode():
                c5_p0 = fe_pow(np.stack([e.waveform for e in c5_m0], axis=0), [e.metadata for e in c5_m0], out_dtype=torch.bfloat16).cpu()
                c5_p1 = fe_pow(np.stack([e.waveform for e in c5_m1], axis=0), [e.metadata for e in c5_m1], out_dtype=torch.bfloat16).cpu()
            c5_pow_bf16_eq_all = all(
                torch.equal(c5_p0[i], c5_p1[i]) and torch.equal(cs["c5_mk0"][i], cs["c5_mk1"][i]) and torch.equal(cs["c5_c0"][i], cs["c5_c1"][i])
                for i in range(len(c5_m0))
            )
        if torch.equal(tm_e0_chk, cs["tm_e0"][:b_chk]):
            timing_meta_bf16_eq_all = bool(cs["timing_meta_bf16_eq_all"])
        else:
            with torch.inference_mode():
                tm_e0 = fe_meta(np.stack([e.waveform for e in tm_m0], axis=0), [e.metadata for e in tm_m0], out_dtype=torch.bfloat16).cpu()
                tm_e1 = fe_meta(np.stack([e.waveform for e in tm_m1], axis=0), [e.metadata for e in tm_m1], out_dtype=torch.bfloat16).cpu()
            timing_meta_bf16_eq_all = all(
                torch.equal(tm_e0[i], tm_e1[i]) and torch.equal(cs["tm_mk0"][i], cs["tm_mk1"][i]) and torch.equal(cs["tm_c0"][i], cs["tm_c1"][i])
                for i in range(len(tm_m0))
            )
        coords_10_14_zero_leak_ok = bool(cs["coords_10_14_zero_leak_ok"])
    else:
        c5_suite = generate_phase2_endpoint_suite(
            "continuous_c5_phase",
            split=split_for_controls,
            num_pairs=max(16, int(num_c5_pairs)),
            fe_power_check=fe_pow,
        )
        c5_m0 = [p.member_0 for p in c5_suite.pairs]
        c5_m1 = [p.member_1 for p in c5_suite.pairs]
        c5_c0 = build_phase1_coord_features(c5_m0)
        c5_c1 = build_phase1_coord_features(c5_m1)
        c5_mk0 = build_phase1_token_valid_mask(c5_m0)
        c5_mk1 = build_phase1_token_valid_mask(c5_m1)
        with torch.inference_mode():
            c5_p0 = fe_pow(np.stack([e.waveform for e in c5_m0], axis=0), [e.metadata for e in c5_m0], out_dtype=torch.bfloat16).cpu()
            c5_p1 = fe_pow(np.stack([e.waveform for e in c5_m1], axis=0), [e.metadata for e in c5_m1], out_dtype=torch.bfloat16).cpu()
        c5_pow_bf16_eq_all = all(
            torch.equal(c5_p0[i], c5_p1[i]) and torch.equal(c5_mk0[i], c5_mk1[i]) and torch.equal(c5_c0[i], c5_c1[i])
            for i in range(len(c5_suite.pairs))
        )

        timing_suite = generate_phase2_endpoint_suite(
            "onset_and_offset",
            split=split_for_controls,
            num_pairs=max(16, int(num_c5_pairs)),
            fe_meta_check=fe_meta,
        )
        tm_m0 = [p.member_0 for p in timing_suite.pairs]
        tm_m1 = [p.member_1 for p in timing_suite.pairs]
        tm_c0 = build_phase1_coord_features(tm_m0)
        tm_c1 = build_phase1_coord_features(tm_m1)
        tm_mk0 = build_phase1_token_valid_mask(tm_m0)
        tm_mk1 = build_phase1_token_valid_mask(tm_m1)
        with torch.inference_mode():
            tm_e0 = fe_meta(np.stack([e.waveform for e in tm_m0], axis=0), [e.metadata for e in tm_m0], out_dtype=torch.bfloat16).cpu()
            tm_e1 = fe_meta(np.stack([e.waveform for e in tm_m1], axis=0), [e.metadata for e in tm_m1], out_dtype=torch.bfloat16).cpu()
        timing_meta_bf16_eq_all = all(
            torch.equal(tm_e0[i], tm_e1[i]) and torch.equal(tm_mk0[i], tm_mk1[i]) and torch.equal(tm_c0[i], tm_c1[i])
            for i in range(len(timing_suite.pairs))
        )

        freq_suite = generate_phase2_endpoint_suite(
            "open_signed_frequency",
            split=split_for_controls,
            num_pairs=max(16, int(num_c5_pairs)),
        )
        fr_c0 = build_phase1_coord_features([p.member_0 for p in freq_suite.pairs])
        fr_c1 = build_phase1_coord_features([p.member_1 for p in freq_suite.pairs])
        coords_10_14_zero_leak_ok = bool(
            float(tm_c0[:, :, 10:14].abs().max().item()) == 0.0
            and float(tm_c1[:, :, 10:14].abs().max().item()) == 0.0
            and float(fr_c0[:, :, 10:14].abs().max().item()) == 0.0
            and float(fr_c1[:, :, 10:14].abs().max().item()) == 0.0
        )
        if cache is not None:
            cache.p0_ctrl_suites_cache[ctrl_key] = {
                "c5_m0": c5_m0,
                "c5_m1": c5_m1,
                "c5_c0": c5_c0,
                "c5_c1": c5_c1,
                "c5_mk0": c5_mk0,
                "c5_mk1": c5_mk1,
                "c5_p0": c5_p0,
                "c5_pow_bf16_eq_all": c5_pow_bf16_eq_all,
                "tm_m0": tm_m0,
                "tm_m1": tm_m1,
                "tm_c0": tm_c0,
                "tm_c1": tm_c1,
                "tm_mk0": tm_mk0,
                "tm_mk1": tm_mk1,
                "tm_e0": tm_e0,
                "timing_meta_bf16_eq_all": timing_meta_bf16_eq_all,
                "coords_10_14_zero_leak_ok": coords_10_14_zero_leak_ok,
            }

    pow_rel_calls = int(fe_pow.relation_calls) if isinstance(fe_pow, Phase2ProtectedRelationalFrontend) else 0
    pow_orth_calls = int(fe_pow.orth_mix_calls) if isinstance(fe_pow, Phase2ProtectedRelationalFrontend) else 0
    meta_rel_calls = int(fe_meta.relation_calls) if isinstance(fe_meta, Phase2ProtectedRelationalFrontend) else 0
    meta_orth_calls = int(fe_meta.orth_mix_calls) if isinstance(fe_meta, Phase2ProtectedRelationalFrontend) else 0

    passed = bool(
        legacy_stress.get("passed", False)
        and orth_ok
        and raw_meta_bf16_equal
        and recon_bitwise_equal
        and p2_nrmse_lt_2pct_frac >= 0.99
        and p2_silence_max_abs == 0.0
        and c5_sep_power_max_diff < 5e-5
        and c5_sep_full_mean_l2 > 0.5
        and pow_rel_calls == 0
        and pow_orth_calls == 0
        and meta_rel_calls == 0
        and meta_orth_calls == 0
        and c5_pow_bf16_eq_all
        and timing_meta_bf16_eq_all
        and coords_10_14_zero_leak_ok
    )

    return {
        "passed": passed,
        "is_phase2_wrapper": bool(is_phase2),
        "legacy_p0_stress": legacy_stress,
        "orthogonality": orth_report,
        "raw_meta_bf16_bitwise_equal": bool(raw_meta_bf16_equal),
        "reconstruct_bitwise_equal": bool(recon_bitwise_equal),
        "phase2_bf16_nrmse_lt_2pct_frac": float(p2_nrmse_lt_2pct_frac),
        "phase2_silence_max_abs": float(p2_silence_max_abs),
        "c5_sep_power_max_diff": float(c5_sep_power_max_diff),
        "c5_sep_full_mean_l2": float(c5_sep_full_mean_l2),
        "power_only_relation_calls": pow_rel_calls,
        "power_only_orth_mix_calls": pow_orth_calls,
        "meta_only_relation_calls": meta_rel_calls,
        "meta_only_orth_mix_calls": meta_orth_calls,
        "power_only_c5_bf16_equal_all": bool(c5_pow_bf16_eq_all),
        "meta_only_timing_bf16_equal_all": bool(timing_meta_bf16_eq_all),
        "coords_10_14_zero_leak_ok": bool(coords_10_14_zero_leak_ok),
    }


# ---------------------------------------------------------------------------
# 3. Frozen-Token Encoding, Matched Probe Fitting & Paired Statistics
# ---------------------------------------------------------------------------


def _encode_phase2_examples(
    frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
    examples: Sequence[Phase1Example],
    *,
    out_dtype: torch.dtype,
    row_mode: str,
    batch_size: int = 128,
) -> torch.Tensor:
    """Encode examples through a Phase 2 or legacy frontend with early cutoff and row masking."""
    dev = _frontend_device(frontend)
    bsz = max(2, int(batch_size))
    # Avoid remainder batch of size 1 for shuffled_mismatch nuisance lane
    if len(examples) > 1 and (len(examples) % bsz) == 1:
        bsz = max(2, bsz - 1)

    chunks: list[torch.Tensor] = []
    with torch.inference_mode():
        for st in range(0, len(examples), bsz):
            sub = examples[st : st + bsz]
            bx = np.stack([ex.waveform for ex in sub], axis=0)
            bm = [ex.metadata for ex in sub]
            emb = frontend(bx, bm, out_dtype=out_dtype)
            emb = apply_probe_row_mask(emb, row_mode)
            chunks.append(emb.cpu())
            if dev.type == "cuda":
                del emb
    return torch.cat(chunks, dim=0)


def _encode_phase2_examples_cached(
    frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
    examples: Sequence[Phase1Example],
    *,
    out_dtype: torch.dtype,
    row_mode: str,
    batch_size: int = 128,
    eval_cache: _Phase2EvalCache | None = None,
    suite_role_key: tuple[Any, ...] | None = None,
    legacy_sha: str | None = None,
) -> torch.Tensor:
    """Zero-semantic-change cached encoder reusing QR, U, legacy feats/embs, and h_full."""
    if (
        eval_cache is None
        or suite_role_key is None
        or not isinstance(frontend, (ReversibleIQFrontend, Phase2ProtectedRelationalFrontend))
    ):
        return _encode_phase2_examples(
            frontend,
            examples,
            out_dtype=out_dtype,
            row_mode=row_mode,
            batch_size=batch_size,
        )

    dev = _frontend_device(frontend)
    legacy = _unwrap_legacy_frontend(frontend)
    l_sha = legacy_sha or _module_state_sha256(legacy)
    bsz = max(2, int(batch_size))
    if len(examples) > 1 and (len(examples) % bsz) == 1:
        bsz = max(2, bsz - 1)

    is_p2 = isinstance(frontend, Phase2ProtectedRelationalFrontend)
    ablation = str(frontend.ablation_mode)

    # 1. Early-cutoff paths (power_only / meta_only / raw_only / rho == 0.0)
    if ablation == "power_only":
        if getattr(legacy, "ablation_mode", None) != "power_only":
            return _encode_phase2_examples(
                frontend, examples, out_dtype=out_dtype, row_mode=row_mode, batch_size=batch_size
            )
        with torch.inference_mode():
            sub0 = examples[: min(bsz, len(examples))]
            bx0 = np.stack([ex.waveform for ex in sub0], axis=0)
            bm0 = [ex.metadata for ex in sub0]
            chk_wrap = frontend(bx0, bm0, out_dtype=out_dtype)
            chk_fast = _encode_power_only_batch(legacy, bx0, bm0, out_dtype=out_dtype)
            if not torch.equal(chk_wrap, chk_fast):
                return _encode_phase2_examples(
                    frontend, examples, out_dtype=out_dtype, row_mode=row_mode, batch_size=batch_size
                )
            chunks = [apply_probe_row_mask(chk_fast, row_mode).cpu()]
            for st in range(bsz, len(examples), bsz):
                sub = examples[st : st + bsz]
                bx = np.stack([ex.waveform for ex in sub], axis=0)
                bm = [ex.metadata for ex in sub]
                emb = _encode_power_only_batch(legacy, bx, bm, out_dtype=out_dtype)
                emb = apply_probe_row_mask(emb, row_mode)
                chunks.append(emb.cpu())
        return torch.cat(chunks, dim=0)

    if ablation == "meta_only":
        if getattr(legacy, "ablation_mode", None) != "meta_only":
            return _encode_phase2_examples(
                frontend, examples, out_dtype=out_dtype, row_mode=row_mode, batch_size=batch_size
            )
        with torch.inference_mode():
            sub0 = examples[: min(bsz, len(examples))]
            bx0 = np.stack([ex.waveform for ex in sub0], axis=0)
            bm0 = [ex.metadata for ex in sub0]
            chk_wrap = frontend(bx0, bm0, out_dtype=out_dtype)
            chk_fast = _encode_meta_only_batch(legacy, bx0, bm0, out_dtype=out_dtype)
            if not torch.equal(chk_wrap, chk_fast):
                return _encode_phase2_examples(
                    frontend, examples, out_dtype=out_dtype, row_mode=row_mode, batch_size=batch_size
                )
            chunks = [apply_probe_row_mask(chk_fast, row_mode).cpu()]
            for st in range(bsz, len(examples), bsz):
                sub = examples[st : st + bsz]
                bx = np.stack([ex.waveform for ex in sub], axis=0)
                bm = [ex.metadata for ex in sub]
                emb = _encode_meta_only_batch(legacy, bx, bm, out_dtype=out_dtype)
                emb = apply_probe_row_mask(emb, row_mode)
                chunks.append(emb.cpu())
        return torch.cat(chunks, dim=0)

    if ablation == "raw_only":
        return _encode_phase2_examples(
            frontend, examples, out_dtype=out_dtype, row_mode=row_mode, batch_size=batch_size
        )

    # Full mode (either legacy/rho==0.0 or active Phase 2 rho > 0.0)
    q_r, q_s, q_m, beta_r, beta_s, beta_m = _get_cached_legacy_qr(legacy, eval_cache, l_sha, dev)
    feats_key = (l_sha, suite_role_key, bsz)

    with torch.inference_mode():
        if feats_key in eval_cache.legacy_feats_cache:
            rf_all, sf_all, mf_all = eval_cache.legacy_feats_cache[feats_key]
        else:
            rf_l, sf_l, mf_l = [], [], []
            for st in range(0, len(examples), bsz):
                sub = examples[st : st + bsz]
                bx = np.stack([ex.waveform for ex in sub], axis=0)
                bm = [ex.metadata for ex in sub]
                rf_b, sf_b, mf_b = legacy.encode_features(bx, bm)
                rf_l.append(rf_b.cpu())
                sf_l.append(sf_b.cpu())
                mf_l.append(mf_b.cpu())
            rf_all = torch.cat(rf_l, dim=0)
            sf_all = torch.cat(sf_l, dim=0)
            mf_all = torch.cat(mf_l, dim=0)
            eval_cache.legacy_feats_cache[feats_key] = (rf_all, sf_all, mf_all)

        emb_key = (l_sha, suite_role_key, bsz, str(dev))
        if emb_key in eval_cache.legacy_emb_ep_cache:
            raw_emb_all, spec_base_all, meta_emb_all = eval_cache.legacy_emb_ep_cache[emb_key]
        else:
            raw_l, sb_l, meta_l = [], [], []
            for st in range(0, len(examples), bsz):
                en = min(st + bsz, len(examples))
                re_b = F.linear(rf_all[st:en].to(dev, dtype=torch.float32), q_r) * beta_r
                sb_b = F.linear(sf_all[st:en].to(dev, dtype=torch.float32), q_s)
                me_b = F.linear(mf_all[st:en].to(dev, dtype=torch.float32), q_m) * beta_m
                raw_l.append(re_b.cpu())
                sb_l.append(sb_b.cpu())
                meta_l.append(me_b.cpu())
            raw_emb_all = torch.cat(raw_l, dim=0)
            spec_base_all = torch.cat(sb_l, dim=0)
            meta_emb_all = torch.cat(meta_l, dim=0)
            eval_cache.legacy_emb_ep_cache[emb_key] = (raw_emb_all, spec_base_all, meta_emb_all)

        is_qr_full = (not is_p2) or (float(frontend.rho) == 0.0)
        if is_qr_full:
            chunks = []
            for st in range(0, len(examples), bsz):
                en = min(st + bsz, len(examples))
                spec_emb_b = spec_base_all[st:en].to(dev) * beta_s
                emb_b = torch.cat(
                    [raw_emb_all[st:en].to(dev), spec_emb_b, meta_emb_all[st:en].to(dev)],
                    dim=1,
                )
                if out_dtype is not None:
                    emb_b = emb_b.to(dtype=out_dtype)
                emb_b = apply_probe_row_mask(emb_b, row_mode)
                chunks.append(emb_b.cpu())
            return torch.cat(chunks, dim=0)

        assert isinstance(frontend, Phase2ProtectedRelationalFrontend)
        u, _ = _get_cached_orth_u(frontend, eval_cache, l_sha, dev)
        h_all: torch.Tensor | None = None
        if frontend.lane_mode in ("relational", "shuffled_mismatch"):
            rel_sha = _module_state_sha256(frontend.relational_encoder)
            rel_key = (rel_sha, suite_role_key, bsz)
            if rel_key in eval_cache.rel_h_cache:
                h_all = eval_cache.rel_h_cache[rel_key]
            else:
                h_chunks: list[torch.Tensor] = []
                for st in range(0, len(examples), bsz):
                    sub = examples[st : st + bsz]
                    bx = np.stack([ex.waveform for ex in sub], axis=0)
                    bm = [ex.metadata for ex in sub]
                    iq_t = _as_complex_page_tensor(bx, device=dev)
                    valid_s = torch.tensor(
                        [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in bm],
                        device=dev,
                        dtype=torch.long,
                    )
                    h_b = frontend.relational_encoder(
                        iq_t.unsqueeze(1),
                        valid_samples=valid_s.unsqueeze(1),
                        metadata_pages=[[m] for m in bm],
                    )
                    h_chunks.append(h_b.cpu())
                h_all = torch.cat(h_chunks, dim=0)
                eval_cache.rel_h_cache[rel_key] = h_all

        a = math.sqrt(1.0 - float(frontend.rho) ** 2)
        rho_f = float(frontend.rho)
        chunks = []
        for st in range(0, len(examples), bsz):
            en = min(st + bsz, len(examples))
            cur_bsz = en - st
            if frontend.lane_mode == "relational":
                assert h_all is not None
                h_b = h_all[st:en].to(dev)
            elif frontend.lane_mode == "shuffled_mismatch":
                assert h_all is not None
                if cur_bsz < 2:
                    raise ValueError(f"shuffled_mismatch nuisance lane requires batch_size >= 2, got {cur_bsz}")
                perm = torch.tensor([(b + 1) % cur_bsz for b in range(cur_bsz)], device=dev, dtype=torch.long)
                h_b = h_all[st:en].to(dev).index_select(0, perm)
            elif frontend.lane_mode == "constant":
                base = frontend.const_nuisance.to(device=dev, dtype=torch.float32)
                h_b = base.unsqueeze(0).expand(cur_bsz, NUM_SPEC_TOKENS, frontend.d_rel)
            elif frontend.lane_mode == "random":
                gen = torch.Generator(device="cpu").manual_seed(frontend.nuisance_seed)
                raw_h = torch.randn((cur_bsz, NUM_SPEC_TOKENS, frontend.d_rel), generator=gen, dtype=torch.float32)
                h_b = (raw_h / raw_h.norm(dim=-1, keepdim=True).clamp(min=1e-12)).to(device=dev)
            else:
                raise ValueError(f"Unknown lane_mode={frontend.lane_mode!r}")

            rel_orth_b = F.linear(h_b.to(dtype=torch.float32), u)
            spec_emb_b = beta_s * (a * spec_base_all[st:en].to(dev) + rho_f * rel_orth_b)
            emb_b = torch.cat(
                [raw_emb_all[st:en].to(dev), spec_emb_b, meta_emb_all[st:en].to(dev)],
                dim=1,
            )
            if out_dtype is not None:
                emb_b = emb_b.to(dtype=out_dtype)
            emb_b = apply_probe_row_mask(emb_b, row_mode)
            chunks.append(emb_b.cpu())
            if dev.type == "cuda":
                del emb_b
        return torch.cat(chunks, dim=0)


def _compact_control_records(
    eval_res: Mapping[str, Any],
    donor_pairs: Sequence[Phase1TwinPair] | None = None,
) -> dict[str, Any]:
    recs = eval_res["per_pair_records"]
    out_c: dict[str, Any] = {
        "ok_0": [r["ok_0"] for r in recs],
        "ok_1": [r["ok_1"] for r in recs],
        "both_correct": [r["both_correct"] for r in recs],
        "pred_0": [r["pred_0"] for r in recs],
        "pred_1": [r["pred_1"] for r in recs],
        "raw_out_0": [
            round(r["raw_out_0"], 4)
            if isinstance(r["raw_out_0"], float)
            else [round(v, 4) for v in r["raw_out_0"]]
            for r in recs
        ],
        "raw_out_1": [
            round(r["raw_out_1"], 4)
            if isinstance(r["raw_out_1"], float)
            else [round(v, 4) for v in r["raw_out_1"]]
            for r in recs
        ],
        "margin_0": [round(r["margin_0"], 4) for r in recs],
        "margin_1": [round(r["margin_1"], 4) for r in recs],
        "delta_logit": [round(r["delta_logit"], 4) for r in recs],
        "straddle_zero": [int(r["straddle_zero"]) for r in recs],
    }
    for opt_k in (
        "sign_ok_0",
        "sign_ok_1",
        "onset_err_0",
        "onset_err_1",
        "offset_err_0",
        "offset_err_1",
        "phase_err_0",
        "phase_err_1",
    ):
        if recs and opt_k in recs[0]:
            out_c[opt_k] = [r[opt_k] for r in recs]
    if donor_pairs is not None:
        out_c["donor_pair_id"] = [dp.member_0.donor_pair_id for dp in donor_pairs]
    return out_c


def compute_phase2_paired_comparison(
    cand_outcomes: Sequence[int],
    qr_outcomes: Sequence[int],
    swap_outcomes: Sequence[int],
    meta_outcomes: Sequence[int],
    power_outcomes: Sequence[int],
    stratum_ids: Sequence[str],
    *,
    nuisance_outcomes: Mapping[str, Sequence[int]] | None = None,
    n_boot: int = 20_000,
    alpha: float = 0.10,
    num_endpoints: int = 4,
    seed: int = PHASE2_BOOTSTRAP_SEED,
) -> dict[str, Any]:
    """Compute 4-cell QR breakdown, stratified bootstrap LCB90, 3-way control & nuisance leads."""
    c_arr = np.asarray(cand_outcomes, dtype=np.float64)
    q_arr = np.asarray(qr_outcomes, dtype=np.float64)
    s_arr = np.asarray(swap_outcomes, dtype=np.float64)
    m_arr = np.asarray(meta_outcomes, dtype=np.float64)
    p_arr = np.asarray(power_outcomes, dtype=np.float64)
    n_pairs = int(c_arr.shape[0])
    if (
        n_pairs == 0
        or q_arr.shape[0] != n_pairs
        or s_arr.shape[0] != n_pairs
        or m_arr.shape[0] != n_pairs
        or p_arr.shape[0] != n_pairs
        or len(stratum_ids) != n_pairs
    ):
        raise ValueError("Mismatched or empty arrays for compute_phase2_paired_comparison")

    nuisance_arrs: dict[str, np.ndarray] = {}
    for lane_name, lane_seq in (nuisance_outcomes or {}).items():
        arr_n = np.asarray(lane_seq, dtype=np.float64)
        if arr_n.shape[0] != n_pairs:
            raise ValueError(f"Mismatched nuisance lane {lane_name!r} length {arr_n.shape[0]} != {n_pairs}")
        nuisance_arrs[str(lane_name)] = arr_n

    # 4-cell paired outcome breakdown vs QR baseline
    c_int = (c_arr > 0.5).astype(np.int64)
    q_int = (q_arr > 0.5).astype(np.int64)
    both_wrong = int(np.sum((q_int == 0) & (c_int == 0)))
    fixed = int(np.sum((q_int == 0) & (c_int == 1)))
    broken = int(np.sum((q_int == 1) & (c_int == 0)))
    both_right = int(np.sum((q_int == 1) & (c_int == 1)))

    sorted_strata = sorted(set(stratum_ids))
    stratum_indices = [
        np.array([i for i, sid in enumerate(stratum_ids) if sid == st], dtype=np.int64)
        for st in sorted_strata
    ]

    rng = np.random.default_rng(int(seed))
    boot_c = np.zeros(int(n_boot), dtype=np.float64)
    boot_q = np.zeros(int(n_boot), dtype=np.float64)
    boot_s = np.zeros(int(n_boot), dtype=np.float64)
    boot_m = np.zeros(int(n_boot), dtype=np.float64)
    boot_p = np.zeros(int(n_boot), dtype=np.float64)
    boot_nuis: dict[str, np.ndarray] = {k: np.zeros(int(n_boot), dtype=np.float64) for k in nuisance_arrs}

    for idxs in stratum_indices:
        m_s = len(idxs)
        draw = rng.integers(0, m_s, size=(int(n_boot), m_s))
        picked = idxs[draw]
        boot_c += c_arr[picked].sum(axis=1)
        boot_q += q_arr[picked].sum(axis=1)
        boot_s += s_arr[picked].sum(axis=1)
        boot_m += m_arr[picked].sum(axis=1)
        boot_p += p_arr[picked].sum(axis=1)
        for k, arr_n in nuisance_arrs.items():
            boot_nuis[k] += arr_n[picked].sum(axis=1)

    boot_c /= float(n_pairs)
    boot_q /= float(n_pairs)
    boot_s /= float(n_pairs)
    boot_m /= float(n_pairs)
    boot_p /= float(n_pairs)
    for k in boot_nuis:
        boot_nuis[k] /= float(n_pairs)

    q_low = 100.0 * float(alpha)
    sim_q_low = 100.0 * (float(alpha) / float(max(1, num_endpoints)))

    lcb90_bf16 = float(np.percentile(boot_c, q_low))
    sim_lcb90_bf16 = float(np.percentile(boot_c, sim_q_low))
    lcb90_delta_vs_qr = float(np.percentile(boot_c - boot_q, q_low))
    sim_lcb90_delta_vs_qr = float(np.percentile(boot_c - boot_q, sim_q_low))

    lcb90_lead_swap = float(np.percentile(boot_c - boot_s, q_low))
    lcb90_lead_meta = float(np.percentile(boot_c - boot_m, q_low))
    lcb90_lead_power = float(np.percentile(boot_c - boot_p, q_low))
    sim_lcb90_lead_swap = float(np.percentile(boot_c - boot_s, sim_q_low))
    sim_lcb90_lead_meta = float(np.percentile(boot_c - boot_m, sim_q_low))
    sim_lcb90_lead_power = float(np.percentile(boot_c - boot_p, sim_q_low))

    c_mean = float(c_arr.mean())
    q_mean = float(q_arr.mean())
    s_mean = float(s_arr.mean())
    m_mean = float(m_arr.mean())
    p_mean = float(p_arr.mean())

    # Explicitly include power_only in 3-way stronger control!
    ctrl_3way = max(
        [
            ("swap", s_mean, lcb90_lead_swap, boot_s),
            ("metadata_only", m_mean, lcb90_lead_meta, boot_m),
            ("power_only", p_mean, lcb90_lead_power, boot_p),
        ],
        key=lambda x: (x[1], -x[2]),
    )
    lcb90_lead_stronger_3way = float(np.percentile(boot_c - ctrl_3way[3], q_low))
    sim_lcb90_lead_stronger_3way = float(np.percentile(boot_c - ctrl_3way[3], sim_q_low))

    nuisance_acc: dict[str, float] = {}
    lcb90_lead_nuisance_by_lane: dict[str, float] = {}
    for k, arr_n in nuisance_arrs.items():
        nuisance_acc[k] = float(arr_n.mean())
        lcb90_lead_nuisance_by_lane[k] = float(np.percentile(boot_c - boot_nuis[k], q_low))
    lcb90_lead_nuisance: float | None = (
        min(lcb90_lead_nuisance_by_lane.values()) if lcb90_lead_nuisance_by_lane else None
    )

    wilson_res = wilson_ci(int(c_arr.sum()), n_pairs, alpha=float(alpha), one_sided=True)
    hoeffding_qr = compute_hoeffding_lcb90(cand_outcomes, qr_outcomes, alpha=alpha)
    hoeffding_power = compute_hoeffding_lcb90(cand_outcomes, power_outcomes, alpha=alpha)

    lcb90_lead_min_3way = min(lcb90_lead_swap, lcb90_lead_meta, lcb90_lead_power)
    sim_lcb90_lead_min_3way = min(sim_lcb90_lead_swap, sim_lcb90_lead_meta, sim_lcb90_lead_power)
    lcb90_lead_3way_guarded = min(lcb90_lead_stronger_3way, lcb90_lead_min_3way)

    return {
        "n_pairs": n_pairs,
        "n_strata": len(sorted_strata),
        "n_boot": int(n_boot),
        "alpha": float(alpha),
        "cand_acc": c_mean,
        "qr_acc": q_mean,
        "delta_vs_qr": c_mean - q_mean,
        "swap_acc": s_mean,
        "meta_acc": m_mean,
        "power_acc": p_mean,
        "four_cell_vs_qr": {
            "both_wrong": both_wrong,
            "fixed": fixed,
            "broken": broken,
            "both_right": both_right,
        },
        "lcb90_bf16": lcb90_bf16,
        "sim_lcb90_bf16": sim_lcb90_bf16,
        "wilson_lcb90": float(wilson_res["lcb"]),
        "lcb90_delta_vs_qr": lcb90_delta_vs_qr,
        "sim_lcb90_delta_vs_qr": sim_lcb90_delta_vs_qr,
        "lcb90_lead_swap": lcb90_lead_swap,
        "lcb90_lead_meta": lcb90_lead_meta,
        "lcb90_lead_power": lcb90_lead_power,
        "sim_lcb90_lead_swap": sim_lcb90_lead_swap,
        "sim_lcb90_lead_meta": sim_lcb90_lead_meta,
        "sim_lcb90_lead_power": sim_lcb90_lead_power,
        "stronger_control_3way": ctrl_3way[0],
        "stronger_control_3way_acc": float(ctrl_3way[1]),
        "lcb90_lead_stronger_3way": lcb90_lead_stronger_3way,
        "sim_lcb90_lead_stronger_3way": sim_lcb90_lead_stronger_3way,
        "lcb90_lead_min_3way": lcb90_lead_min_3way,
        "sim_lcb90_lead_min_3way": sim_lcb90_lead_min_3way,
        "lcb90_lead_3way_guarded": lcb90_lead_3way_guarded,
        "passes_3way_lead_guard_15pp": bool(math.isfinite(lcb90_lead_3way_guarded) and lcb90_lead_3way_guarded >= 0.15),
        "nuisance_acc": nuisance_acc,
        "lcb90_lead_nuisance_by_lane": lcb90_lead_nuisance_by_lane,
        "lcb90_lead_nuisance": lcb90_lead_nuisance,
        "hoeffding_lcb90_vs_qr": float(hoeffding_qr["hoeffding_lcb90"]),
        "hoeffding_lcb90_vs_power": float(hoeffding_power["hoeffding_lcb90"]),
    }


def _reconstruct_shallow_probe_from_sd(
    sd: Mapping[str, torch.Tensor],
    *,
    d_model: int,
    out_dim: int,
    coord_scale: float,
    dev: torch.device,
) -> CalibratedPhase1ShallowProbe:
    probe = CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=out_dim, coord_scale=coord_scale)
    sd_load = {k: v.clone() for k, v in sd.items()}
    if "coord_scale" in sd_load:
        sd_load["coord_scale"] = torch.tensor(float(coord_scale), dtype=torch.float32)
    probe.load_state_dict(sd_load, strict=True)
    probe.set_coord_scale(float(coord_scale))
    probe.to(dev)
    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)
    return probe


def _lane_probe_cache_key(
    fe_obj: Phase2ProtectedRelationalFrontend,
    *,
    legacy_sha: str,
    orth_u_key: str,
    rel_enc_sha: str | None,
    const_buf_sha: str | None,
    train_split: str,
    eval_split: str,
    ep: str,
    n_train_exs: int,
    n_eval_m0: int,
    probe_fit_seed: int,
    epochs: int,
    batch_size: int,
    lr: float,
    weight_decay: float,
    alpha_min: float,
    alpha_max: float,
    eps: float,
) -> tuple[Any, ...]:
    lm = str(fe_obj.lane_mode)
    if lm == "constant":
        lane_sig: Any = ("constant", const_buf_sha or _tensor_sha256(fe_obj.const_nuisance))
    elif lm == "random":
        lane_sig = ("random", int(fe_obj.nuisance_seed), int(fe_obj.d_rel), int(batch_size))
    elif lm == "shuffled_mismatch":
        lane_sig = (
            "shuffled_mismatch",
            rel_enc_sha or _module_state_sha256(fe_obj.relational_encoder),
            int(batch_size),
        )
    else:
        lane_sig = (
            "relational",
            rel_enc_sha or _module_state_sha256(fe_obj.relational_encoder),
            int(batch_size),
        )
    return (
        legacy_sha,
        orth_u_key,
        round(float(fe_obj.rho), 12),
        lane_sig,
        train_split,
        eval_split,
        ep,
        int(n_train_exs),
        int(n_eval_m0),
        int(probe_fit_seed),
        int(epochs),
        int(batch_size),
        float(lr),
        float(weight_decay),
        float(alpha_min),
        float(alpha_max),
        float(eps),
    )


def evaluate_frontend_legibility(
    frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
    *,
    train_split: str = "phase2_probe_train",
    eval_split: str = "phase2_promotion",
    num_train_pairs: int | None = None,
    num_eval_pairs: int | None = None,
    probe_fit_seed: int = PHASE2_PROBE_FIT_SEED,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    alpha_min: float = OPT_A_ALPHA_MIN,
    alpha_max: float = OPT_A_ALPHA_MAX,
    eps: float = OPT_A_CALIB_EPS,
    n_boot: int = 20_000,
    device: torch.device | str | None = None,
    eval_nuisance_lanes: bool | None = None,
    eval_ablation_controls: bool = True,
    qr_baseline_frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend | None = None,
    suites_cache: Mapping[tuple[str, str], Phase1EndpointSuite] | None = None,
    precomputed_qr_legibility: Mapping[str, Any] | None = None,
    eval_cache: _Phase2EvalCache | None = None,
    use_eval_cache: bool = True,
) -> dict[str, Any]:
    """Evaluate frozen-token legibility for a Phase 2 or QR frontend with matched probes & controls."""
    frontend.eval()
    dev = torch.device(device) if device is not None else _frontend_device(frontend)
    if dev.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False

    legacy = _unwrap_legacy_frontend(frontend)
    d_model = int(legacy.hidden_size)
    is_phase2_active = isinstance(frontend, Phase2ProtectedRelationalFrontend) and float(frontend.rho) > 0.0
    run_nuisance = bool(is_phase2_active if eval_nuisance_lanes is None else eval_nuisance_lanes)

    cache = (eval_cache if eval_cache is not None else _Phase2EvalCache()) if use_eval_cache else None
    fit_fn = _fit_opt_a_probe_fast if use_eval_cache else fit_opt_a_probe
    legacy_sha = _module_state_sha256(legacy) if cache is not None else ""

    clones = clone_phase2_ablation_modes(frontend, device=dev)
    fe_full = clones["full"]
    fe_pow = clones["power_only"]
    fe_meta = clones["meta_only"]
    legacy_pow_ref: ReversibleIQFrontend | None = None
    legacy_meta_ref: ReversibleIQFrontend | None = None
    if eval_ablation_controls and cache is not None:
        legacy_pow_ref = copy.deepcopy(legacy)
        legacy_pow_ref.ablation_mode = "power_only"
        legacy_pow_ref.to(dev)
        legacy_pow_ref.eval()
        for param in legacy_pow_ref.parameters():
            param.requires_grad_(False)
        legacy_meta_ref = copy.deepcopy(legacy)
        legacy_meta_ref.ablation_mode = "meta_only"
        legacy_meta_ref.to(dev)
        legacy_meta_ref.eval()
        for param in legacy_meta_ref.parameters():
            param.requires_grad_(False)

    is_qr_equiv_full = isinstance(fe_full, ReversibleIQFrontend) or (
        isinstance(fe_full, Phase2ProtectedRelationalFrontend) and float(fe_full.rho) == 0.0
    )
    orth_u_key = ""
    rel_enc_sha = ""
    const_buf_sha = ""
    if cache is not None and isinstance(fe_full, Phase2ProtectedRelationalFrontend) and float(fe_full.rho) > 0.0:
        _, orth_u_key = _get_cached_orth_u(fe_full, cache, legacy_sha, dev)
        rel_enc_sha = _module_state_sha256(fe_full.relational_encoder)
        const_buf_sha = _tensor_sha256(fe_full.const_nuisance)

    nuisance_frontends: dict[str, Phase2ProtectedRelationalFrontend] = {}
    if run_nuisance:
        if not isinstance(frontend, Phase2ProtectedRelationalFrontend):
            raise ValueError("eval_nuisance_lanes=True requires a Phase2ProtectedRelationalFrontend")
        for lane in PHASE2_NUISANCE_LANES:
            nuisance_frontends[lane] = clone_phase2_nuisance_lane(frontend, lane, device=dev)  # type: ignore[arg-type]

    # Verify reader parameter cap <= 250k
    probe_param_counts: dict[str, dict[str, int]] = {}
    for ep in PHASE1_ENDPOINTS:
        od = _endpoint_out_dim(ep)
        lp_cnt = count_trainable_params(Phase1LinearProbe(d_model, od))
        sp_cnt = count_trainable_params(CalibratedPhase1ShallowProbe(d_model, od))
        if lp_cnt > PHASE1_MAX_READER_PARAMS or sp_cnt > PHASE1_MAX_READER_PARAMS:
            raise ValueError(f"Reader param cap exceeded on {ep}: linear={lp_cnt}, shallow={sp_cnt}")
        probe_param_counts[ep] = {"linear": lp_cnt, "shallow": sp_cnt}

    endpoints_out: dict[str, Any] = {}
    per_pair_records_out: dict[str, Any] = {}
    local_suites_cache: dict[tuple[str, str], Phase1EndpointSuite] = dict(suites_cache or {})

    for ep_idx, ep in enumerate(PHASE1_ENDPOINTS):
        if (train_split, ep) in local_suites_cache:
            tr_suite = local_suites_cache[(train_split, ep)]
        else:
            tr_suite = generate_phase2_endpoint_suite(
                ep,
                split=train_split,
                num_pairs=num_train_pairs,
                fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
                fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
            )
            local_suites_cache[(train_split, ep)] = tr_suite

        if (eval_split, ep) in local_suites_cache:
            ev_suite = local_suites_cache[(eval_split, ep)]
        else:
            ev_suite = generate_phase2_endpoint_suite(
                ep,
                split=eval_split,
                num_pairs=num_eval_pairs,
                fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
                fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
            )
            local_suites_cache[(eval_split, ep)] = ev_suite

        tr_exs = [ex for p in tr_suite.pairs for ex in (p.member_0, p.member_1)]
        ev_m0 = [p.member_0 for p in ev_suite.pairs]
        ev_m1 = [p.member_1 for p in ev_suite.pairs]
        sw_m0 = [p.member_0 for p in ev_suite.swapped_pairs]
        sw_m1 = [p.member_1 for p in ev_suite.swapped_pairs]

        if cache is not None:
            ep_scope_key = (train_split, eval_split, ep, len(tr_exs), len(ev_m0))
            if cache.legacy_emb_ep_key != ep_scope_key:
                cache.legacy_emb_ep_cache.clear()
                cache.legacy_emb_ep_key = ep_scope_key

        cm_key = (train_split, eval_split, ep, len(tr_exs), len(ev_m0), len(ev_m1))
        if cache is not None and cm_key in cache.coord_mask_cache:
            tr_coords, tr_mask, ev_c0, ev_c1, ev_mk0, ev_mk1, tr_y_all = cache.coord_mask_cache[cm_key]
        else:
            tr_coords = build_phase1_coord_features(tr_exs)
            tr_mask = build_phase1_token_valid_mask(tr_exs)
            ev_c0 = build_phase1_coord_features(ev_m0)
            ev_c1 = build_phase1_coord_features(ev_m1)
            ev_mk0 = build_phase1_token_valid_mask(ev_m0)
            ev_mk1 = build_phase1_token_valid_mask(ev_m1)
            tr_y_all = _build_targets_tensor(ep, tr_exs)
            if cache is not None:
                cache.coord_mask_cache[cm_key] = (
                    tr_coords,
                    tr_mask,
                    ev_c0,
                    ev_c1,
                    ev_mk0,
                    ev_mk1,
                    tr_y_all,
                )

        coords_10_14_zero_leak_ok = True
        if ep in ("onset_and_offset", "open_signed_frequency"):
            coords_10_14_zero_leak_ok = bool(
                float(tr_coords[:, :, 10:14].abs().max().item()) == 0.0
                and float(ev_c0[:, :, 10:14].abs().max().item()) == 0.0
                and float(ev_c1[:, :, 10:14].abs().max().item()) == 0.0
            )
            if not coords_10_14_zero_leak_ok:
                raise RuntimeError(f"Coordinate boundary leak detected on {ep}")

        # Shared initial state dicts for matched probe training across lanes/controls
        torch.manual_seed(int(probe_fit_seed))
        init_sh_probe = CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=_endpoint_out_dim(ep), coord_scale=1.0)
        shared_sh_sd = {k: v.detach().cpu().clone() for k, v in init_sh_probe.state_dict().items()}

        torch.manual_seed(int(probe_fit_seed))
        init_lin_probe = Phase1LinearProbe(d_model=d_model, out_dim=_endpoint_out_dim(ep))
        shared_lin_sd = {k: v.detach().cpu().clone() for k, v in init_lin_probe.state_dict().items()}

        tr_coords_dev = tr_coords if dev.type == "cpu" else tr_coords.to(dev)
        tr_mask_dev = tr_mask if dev.type == "cpu" else tr_mask.to(dev)
        tr_y_dev = tr_y_all if dev.type == "cpu" else tr_y_all.to(dev)
        ev_c0_dev = ev_c0 if dev.type == "cpu" else ev_c0.to(dev)
        ev_c1_dev = ev_c1 if dev.type == "cpu" else ev_c1.to(dev)
        ev_mk0_dev = ev_mk0 if dev.type == "cpu" else ev_mk0.to(dev)
        ev_mk1_dev = ev_mk1 if dev.type == "cpu" else ev_mk1.to(dev)

        # 1. Full path: FP32 train, FP32 + BF16 eval, BF16 swap, DSP references
        full_key = (
            legacy_sha,
            train_split,
            eval_split,
            ep,
            len(tr_exs),
            len(ev_m0),
            int(probe_fit_seed),
            int(epochs),
            int(batch_size),
            float(lr),
            float(weight_decay),
            float(alpha_min),
            float(alpha_max),
            float(eps),
        )
        dsp_key = (eval_split, ep, len(ev_suite.pairs), int(batch_size), legacy_sha)

        if cache is not None and is_qr_equiv_full and full_key in cache.full_probe_cache:
            cf = cache.full_probe_cache[full_key]
            dsp_res = cache.dsp_cache[dsp_key]
            calib_full = copy.deepcopy(cf["calib_full"])
            alpha_full = float(calib_full["alpha"])
            sh_tel = copy.deepcopy(cf["sh_tel"])
            lin_tel = copy.deepcopy(cf["lin_tel"])
            sh_fp32 = copy.deepcopy(cf["sh_fp32"])
            sh_bf16 = copy.deepcopy(cf["sh_bf16"])
            lin_fp32 = copy.deepcopy(cf["lin_fp32"])
            lin_bf16 = copy.deepcopy(cf["lin_bf16"])
            sh_swap = None
            if eval_ablation_controls:
                sh_probe = _reconstruct_shallow_probe_from_sd(
                    cf["sh_probe_sd"],
                    d_model=d_model,
                    out_dim=_endpoint_out_dim(ep),
                    coord_scale=alpha_full,
                    dev=dev,
                )
                sw0_full_bf16 = _encode_phase2_examples_cached(
                    fe_full,
                    sw_m0,
                    out_dtype=torch.bfloat16,
                    row_mode="full",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "sw_m0", len(sw_m0)),
                    legacy_sha=legacy_sha,
                )
                sw1_full_bf16 = _encode_phase2_examples_cached(
                    fe_full,
                    sw_m1,
                    out_dtype=torch.bfloat16,
                    row_mode="full",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "sw_m1", len(sw_m1)),
                    legacy_sha=legacy_sha,
                )
                sh_swap = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep,
                    probe=sh_probe,
                    pairs=ev_suite.swapped_pairs,
                    tokens_m0=sw0_full_bf16,
                    tokens_m1=sw1_full_bf16,
                    coords_m0=ev_c0_dev,
                    coords_m1=ev_c1_dev,
                    mask_m0=ev_mk0_dev,
                    mask_m1=ev_mk1_dev,
                    collect_ln_diagnostics=False,
                )
                del sw0_full_bf16, sw1_full_bf16, sh_probe
        else:
            tr_full_fp32 = _encode_phase2_examples_cached(
                fe_full,
                tr_exs,
                out_dtype=torch.float32,
                row_mode="full",
                batch_size=batch_size,
                eval_cache=cache,
                suite_role_key=(train_split, ep, "tr_exs", len(tr_exs)),
                legacy_sha=legacy_sha,
            )
            ev0_full_fp32 = _encode_phase2_examples_cached(
                fe_full,
                ev_m0,
                out_dtype=torch.float32,
                row_mode="full",
                batch_size=batch_size,
                eval_cache=cache,
                suite_role_key=(eval_split, ep, "ev_m0", len(ev_m0)),
                legacy_sha=legacy_sha,
            )
            ev1_full_fp32 = _encode_phase2_examples_cached(
                fe_full,
                ev_m1,
                out_dtype=torch.float32,
                row_mode="full",
                batch_size=batch_size,
                eval_cache=cache,
                suite_role_key=(eval_split, ep, "ev_m1", len(ev_m1)),
                legacy_sha=legacy_sha,
            )
            ev0_full_bf16 = ev0_full_fp32.to(dtype=torch.bfloat16)
            ev1_full_bf16 = ev1_full_fp32.to(dtype=torch.bfloat16)

            if cache is not None and dsp_key in cache.dsp_cache:
                dsp_res = cache.dsp_cache[dsp_key]
            else:
                dsp_res = evaluate_dsp_references_for_suite(
                    ev_suite,
                    legacy,
                    batch_size=batch_size,
                    bf16_emb_m0=ev0_full_bf16,
                    bf16_emb_m1=ev1_full_bf16,
                )
                if cache is not None:
                    cache.dsp_cache[dsp_key] = dsp_res

            full_lane_key = (
                _lane_probe_cache_key(
                    fe_full,
                    legacy_sha=legacy_sha,
                    orth_u_key=orth_u_key,
                    rel_enc_sha=rel_enc_sha,
                    const_buf_sha=const_buf_sha,
                    train_split=train_split,
                    eval_split=eval_split,
                    ep=ep,
                    n_train_exs=len(tr_exs),
                    n_eval_m0=len(ev_m0),
                    probe_fit_seed=int(probe_fit_seed),
                    epochs=int(epochs),
                    batch_size=int(batch_size),
                    lr=float(lr),
                    weight_decay=float(weight_decay),
                    alpha_min=float(alpha_min),
                    alpha_max=float(alpha_max),
                    eps=float(eps),
                )
                if (cache is not None and isinstance(fe_full, Phase2ProtectedRelationalFrontend) and float(fe_full.rho) > 0.0)
                else None
            )

            tr_full_dev = tr_full_fp32 if dev.type == "cpu" else tr_full_fp32.to(dev)
            if cache is not None and full_lane_key is not None and full_lane_key in cache.lane_probe_cache:
                cl = cache.lane_probe_cache[full_lane_key]
                calib_full = {**cl["calib"], "calib_split_id": str(train_split)}
                alpha_full = float(calib_full["alpha"])
                sh_tel = copy.deepcopy(cl["sh_tel"])
                sh_probe = _reconstruct_shallow_probe_from_sd(
                    cl["sh_probe_sd"],
                    d_model=d_model,
                    out_dim=_endpoint_out_dim(ep),
                    coord_scale=alpha_full,
                    dev=dev,
                )
            else:
                calib_full = compute_train_only_coord_scale(
                    init_sh_probe,
                    tr_full_fp32,
                    tr_coords,
                    tr_mask,
                    eps=eps,
                    alpha_min=alpha_min,
                    alpha_max=alpha_max,
                    calib_split_id=train_split,
                )
                alpha_full = float(calib_full["alpha"])
                sh_probe, sh_tel = fit_fn(
                    endpoint=ep,
                    probe_kind="shallow",
                    train_tokens=tr_full_dev,
                    train_coords=tr_coords_dev,
                    train_mask=tr_mask_dev,
                    train_examples=tr_exs,
                    d_model=d_model,
                    coord_scale=alpha_full,
                    initial_state_dict=shared_sh_sd,
                    device=dev,
                    epochs=epochs,
                    batch_size=batch_size,
                    lr=lr,
                    weight_decay=weight_decay,
                    seed=int(probe_fit_seed),
                    y_all=tr_y_dev,
                )

            lin_probe, lin_tel = fit_fn(
                endpoint=ep,
                probe_kind="linear",
                train_tokens=tr_full_dev,
                train_coords=tr_coords_dev,
                train_mask=tr_mask_dev,
                train_examples=tr_exs,
                d_model=d_model,
                initial_state_dict=shared_lin_sd,
                device=dev,
                epochs=epochs,
                batch_size=batch_size,
                lr=lr,
                weight_decay=weight_decay,
                seed=int(probe_fit_seed),
                y_all=tr_y_dev,
            )
            del tr_full_dev, tr_full_fp32

            sh_fp32 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep,
                probe=sh_probe,
                pairs=ev_suite.pairs,
                tokens_m0=ev0_full_fp32,
                tokens_m1=ev1_full_fp32,
                coords_m0=ev_c0_dev,
                coords_m1=ev_c1_dev,
                mask_m0=ev_mk0_dev,
                mask_m1=ev_mk1_dev,
            )
            lin_fp32 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep,
                probe=lin_probe,
                pairs=ev_suite.pairs,
                tokens_m0=ev0_full_fp32,
                tokens_m1=ev1_full_fp32,
                coords_m0=ev_c0_dev,
                coords_m1=ev_c1_dev,
                mask_m0=ev_mk0_dev,
                mask_m1=ev_mk1_dev,
                collect_ln_diagnostics=False,
            )
            del ev0_full_fp32, ev1_full_fp32

            sh_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep,
                probe=sh_probe,
                pairs=ev_suite.pairs,
                tokens_m0=ev0_full_bf16,
                tokens_m1=ev1_full_bf16,
                coords_m0=ev_c0_dev,
                coords_m1=ev_c1_dev,
                mask_m0=ev_mk0_dev,
                mask_m1=ev_mk1_dev,
            )
            lin_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep,
                probe=lin_probe,
                pairs=ev_suite.pairs,
                tokens_m0=ev0_full_bf16,
                tokens_m1=ev1_full_bf16,
                coords_m0=ev_c0_dev,
                coords_m1=ev_c1_dev,
                mask_m0=ev_mk0_dev,
                mask_m1=ev_mk1_dev,
                collect_ln_diagnostics=False,
            )
            del ev0_full_bf16, ev1_full_bf16

            if cache is not None:
                sh_probe_sd_cpu = {k: v.detach().cpu().clone() for k, v in sh_probe.state_dict().items()}
                if is_qr_equiv_full and full_key not in cache.full_probe_cache:
                    cache.full_probe_cache[full_key] = {
                        "calib_full": copy.deepcopy(calib_full),
                        "sh_tel": copy.deepcopy(sh_tel),
                        "lin_tel": copy.deepcopy(lin_tel),
                        "sh_fp32": copy.deepcopy(sh_fp32),
                        "sh_bf16": copy.deepcopy(sh_bf16),
                        "lin_fp32": copy.deepcopy(lin_fp32),
                        "lin_bf16": copy.deepcopy(lin_bf16),
                        "sh_probe_sd": sh_probe_sd_cpu,
                    }
                if full_lane_key is not None and full_lane_key not in cache.lane_probe_cache:
                    cache.lane_probe_cache[full_lane_key] = {
                        "alpha": float(alpha_full),
                        "calib": copy.deepcopy(calib_full),
                        "sh_tel": copy.deepcopy(sh_tel),
                        "sh_probe_sd": sh_probe_sd_cpu,
                        "bf16_acc": float(sh_bf16["both_correct_acc"]),
                        "pair_outcomes": list(sh_bf16["pair_outcomes"]),
                    }

            sh_swap = None
            if eval_ablation_controls:
                sw0_full_bf16 = _encode_phase2_examples_cached(
                    fe_full,
                    sw_m0,
                    out_dtype=torch.bfloat16,
                    row_mode="full",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "sw_m0", len(sw_m0)),
                    legacy_sha=legacy_sha,
                )
                sw1_full_bf16 = _encode_phase2_examples_cached(
                    fe_full,
                    sw_m1,
                    out_dtype=torch.bfloat16,
                    row_mode="full",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "sw_m1", len(sw_m1)),
                    legacy_sha=legacy_sha,
                )
                sh_swap = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep,
                    probe=sh_probe,
                    pairs=ev_suite.swapped_pairs,
                    tokens_m0=sw0_full_bf16,
                    tokens_m1=sw1_full_bf16,
                    coords_m0=ev_c0_dev,
                    coords_m1=ev_c1_dev,
                    mask_m0=ev_mk0_dev,
                    mask_m1=ev_mk1_dev,
                    collect_ln_diagnostics=False,
                )
                del sw0_full_bf16, sw1_full_bf16
            del sh_probe, lin_probe

        pow_bf16: dict[str, Any] | None = None
        pow_rel_calls = 0
        pow_orth_calls = 0
        c5_power_eq_all: bool | None = None

        meta_bf16: dict[str, Any] | None = None
        meta_rel_calls = 0
        meta_orth_calls = 0
        timing_meta_eq_all: bool | None = None

        if eval_ablation_controls:
            ctrl_key = (
                legacy_sha,
                train_split,
                eval_split,
                ep,
                len(tr_exs),
                len(ev_m0),
                int(probe_fit_seed),
                int(epochs),
                int(batch_size),
                float(lr),
                float(weight_decay),
                float(alpha_min),
                float(alpha_max),
                float(eps),
            )
            bsz_chk = max(2, int(batch_size))
            if len(ev_m0) > 1 and (len(ev_m0) % bsz_chk) == 1:
                bsz_chk = max(2, bsz_chk - 1)
            n_chk = min(bsz_chk, len(ev_m0))

            # 2. power_only early-cutoff control (1-batch wrapper verification + shared cache)
            if isinstance(fe_pow, Phase2ProtectedRelationalFrontend):
                fe_pow.reset_call_counters()
            fe_pow_leg = _unwrap_legacy_frontend(fe_pow)
            pow_mode_ok = (
                getattr(fe_pow, "ablation_mode", None) == "power_only"
                and getattr(fe_pow_leg, "ablation_mode", None) == "power_only"
            )
            bx0_chk = np.stack([ex.waveform for ex in ev_m0[:n_chk]], axis=0)
            bm0_chk = [ex.metadata for ex in ev_m0[:n_chk]]
            pow_cache_hit = False
            if cache is not None and ("power_only", *ctrl_key) in cache.ablation_ctrl_cache:
                if pow_mode_ok:
                    assert legacy_pow_ref is not None
                    with torch.inference_mode():
                        ep0_wrap = fe_pow(bx0_chk, bm0_chk, out_dtype=torch.bfloat16)
                        ep0_fast = _encode_power_only_batch(fe_pow_leg, bx0_chk, bm0_chk, out_dtype=torch.bfloat16)
                        ep0_ref = _encode_power_only_batch(legacy_pow_ref, bx0_chk, bm0_chk, out_dtype=torch.bfloat16)
                        wrap_ok = torch.equal(ep0_wrap, ep0_fast) and torch.equal(ep0_wrap, ep0_ref)
                        if wrap_ok and ep == "continuous_c5_phase":
                            bx1_chk = np.stack([ex.waveform for ex in ev_m1[:n_chk]], axis=0)
                            bm1_chk = [ex.metadata for ex in ev_m1[:n_chk]]
                            ep1_wrap = fe_pow(bx1_chk, bm1_chk, out_dtype=torch.bfloat16)
                            wrap_ok = torch.equal(ep0_wrap, ep1_wrap)
                        if wrap_ok and isinstance(fe_pow, Phase2ProtectedRelationalFrontend):
                            wrap_ok = (fe_pow.relation_calls == 0) and (fe_pow.orth_mix_calls == 0)
                else:
                    wrap_ok = False
                if wrap_ok:
                    pow_rel_calls = int(fe_pow.relation_calls) if isinstance(fe_pow, Phase2ProtectedRelationalFrontend) else 0
                    pow_orth_calls = int(fe_pow.orth_mix_calls) if isinstance(fe_pow, Phase2ProtectedRelationalFrontend) else 0
                    cp = cache.ablation_ctrl_cache[("power_only", *ctrl_key)]
                    pow_bf16 = copy.deepcopy(cp["pow_bf16"])
                    c5_power_eq_all = cp["c5_power_eq_all"]
                    pow_cache_hit = True
                elif isinstance(fe_pow, Phase2ProtectedRelationalFrontend):
                    fe_pow.reset_call_counters()

            if not pow_cache_hit:
                tr_pow_fp32 = _encode_phase2_examples_cached(
                    fe_pow,
                    tr_exs,
                    out_dtype=torch.float32,
                    row_mode="power_only",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(train_split, ep, "tr_exs_pow", len(tr_exs)),
                    legacy_sha=legacy_sha,
                )
                ev0_pow_bf16 = _encode_phase2_examples_cached(
                    fe_pow,
                    ev_m0,
                    out_dtype=torch.bfloat16,
                    row_mode="power_only",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "ev_m0_pow", len(ev_m0)),
                    legacy_sha=legacy_sha,
                )
                ev1_pow_bf16 = _encode_phase2_examples_cached(
                    fe_pow,
                    ev_m1,
                    out_dtype=torch.bfloat16,
                    row_mode="power_only",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "ev_m1_pow", len(ev_m1)),
                    legacy_sha=legacy_sha,
                )

                pow_rel_calls = int(fe_pow.relation_calls) if isinstance(fe_pow, Phase2ProtectedRelationalFrontend) else 0
                pow_orth_calls = int(fe_pow.orth_mix_calls) if isinstance(fe_pow, Phase2ProtectedRelationalFrontend) else 0

                c5_power_eq_all = True
                if ep == "continuous_c5_phase":
                    c5_power_eq_all = all(
                        torch.equal(ev0_pow_bf16[i], ev1_pow_bf16[i])
                        and torch.equal(ev_mk0[i], ev_mk1[i])
                        and torch.equal(ev_c0[i], ev_c1[i])
                        for i in range(len(ev_suite.pairs))
                    )

                pow_calib = compute_train_only_coord_scale(
                    init_sh_probe,
                    tr_pow_fp32,
                    tr_coords,
                    tr_mask,
                    eps=eps,
                    alpha_min=alpha_min,
                    alpha_max=alpha_max,
                    calib_split_id=f"{train_split}_power_only",
                )
                tr_pow_dev = tr_pow_fp32 if dev.type == "cpu" else tr_pow_fp32.to(dev)
                pow_probe, _ = fit_fn(
                    endpoint=ep,
                    probe_kind="shallow",
                    train_tokens=tr_pow_dev,
                    train_coords=tr_coords_dev,
                    train_mask=tr_mask_dev,
                    train_examples=tr_exs,
                    d_model=d_model,
                    coord_scale=float(pow_calib["alpha"]),
                    initial_state_dict=shared_sh_sd,
                    device=dev,
                    epochs=epochs,
                    batch_size=batch_size,
                    lr=lr,
                    weight_decay=weight_decay,
                    seed=int(probe_fit_seed),
                    y_all=tr_y_dev,
                )
                del tr_pow_dev, tr_pow_fp32
                pow_bf16 = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep,
                    probe=pow_probe,
                    pairs=ev_suite.pairs,
                    tokens_m0=ev0_pow_bf16,
                    tokens_m1=ev1_pow_bf16,
                    coords_m0=ev_c0_dev,
                    coords_m1=ev_c1_dev,
                    mask_m0=ev_mk0_dev,
                    mask_m1=ev_mk1_dev,
                    collect_ln_diagnostics=False,
                )
                if cache is not None and pow_mode_ok and pow_rel_calls == 0 and pow_orth_calls == 0:
                    assert legacy_pow_ref is not None
                    with torch.inference_mode():
                        ep0_ref_chk = _encode_power_only_batch(
                            legacy_pow_ref, bx0_chk, bm0_chk, out_dtype=torch.bfloat16
                        ).cpu()
                    pow_write_ok = torch.equal(ev0_pow_bf16[:n_chk].cpu(), ep0_ref_chk) and (
                        c5_power_eq_all if ep == "continuous_c5_phase" else True
                    )
                    if pow_write_ok:
                        cache.ablation_ctrl_cache[("power_only", *ctrl_key)] = {
                            "pow_bf16": copy.deepcopy(pow_bf16),
                            "c5_power_eq_all": c5_power_eq_all,
                        }
                del ev0_pow_bf16, ev1_pow_bf16, pow_probe

            # 3. metadata_only early-cutoff control (1-batch wrapper verification + shared cache)
            if isinstance(fe_meta, Phase2ProtectedRelationalFrontend):
                fe_meta.reset_call_counters()
            fe_meta_leg = _unwrap_legacy_frontend(fe_meta)
            meta_mode_ok = (
                getattr(fe_meta, "ablation_mode", None) == "meta_only"
                and getattr(fe_meta_leg, "ablation_mode", None) == "meta_only"
            )
            meta_cache_hit = False
            if cache is not None and ("meta_only", *ctrl_key) in cache.ablation_ctrl_cache:
                if meta_mode_ok:
                    assert legacy_meta_ref is not None
                    with torch.inference_mode():
                        em0_wrap = fe_meta(bx0_chk, bm0_chk, out_dtype=torch.bfloat16)
                        em0_fast = _encode_meta_only_batch(fe_meta_leg, bx0_chk, bm0_chk, out_dtype=torch.bfloat16)
                        em0_ref = _encode_meta_only_batch(legacy_meta_ref, bx0_chk, bm0_chk, out_dtype=torch.bfloat16)
                        wrap_ok = torch.equal(em0_wrap, em0_fast) and torch.equal(em0_wrap, em0_ref)
                        if wrap_ok and ep == "onset_and_offset":
                            bx1_chk = np.stack([ex.waveform for ex in ev_m1[:n_chk]], axis=0)
                            bm1_chk = [ex.metadata for ex in ev_m1[:n_chk]]
                            em1_wrap = fe_meta(bx1_chk, bm1_chk, out_dtype=torch.bfloat16)
                            wrap_ok = torch.equal(em0_wrap, em1_wrap)
                        if wrap_ok and isinstance(fe_meta, Phase2ProtectedRelationalFrontend):
                            wrap_ok = (fe_meta.relation_calls == 0) and (fe_meta.orth_mix_calls == 0)
                else:
                    wrap_ok = False
                if wrap_ok:
                    meta_rel_calls = int(fe_meta.relation_calls) if isinstance(fe_meta, Phase2ProtectedRelationalFrontend) else 0
                    meta_orth_calls = int(fe_meta.orth_mix_calls) if isinstance(fe_meta, Phase2ProtectedRelationalFrontend) else 0
                    cm = cache.ablation_ctrl_cache[("meta_only", *ctrl_key)]
                    meta_bf16 = copy.deepcopy(cm["meta_bf16"])
                    timing_meta_eq_all = cm["timing_meta_eq_all"]
                    meta_cache_hit = True
                elif isinstance(fe_meta, Phase2ProtectedRelationalFrontend):
                    fe_meta.reset_call_counters()

            if not meta_cache_hit:
                tr_meta_fp32 = _encode_phase2_examples_cached(
                    fe_meta,
                    tr_exs,
                    out_dtype=torch.float32,
                    row_mode="metadata_only",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(train_split, ep, "tr_exs_meta", len(tr_exs)),
                    legacy_sha=legacy_sha,
                )
                ev0_meta_bf16 = _encode_phase2_examples_cached(
                    fe_meta,
                    ev_m0,
                    out_dtype=torch.bfloat16,
                    row_mode="metadata_only",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "ev_m0_meta", len(ev_m0)),
                    legacy_sha=legacy_sha,
                )
                ev1_meta_bf16 = _encode_phase2_examples_cached(
                    fe_meta,
                    ev_m1,
                    out_dtype=torch.bfloat16,
                    row_mode="metadata_only",
                    batch_size=batch_size,
                    eval_cache=cache,
                    suite_role_key=(eval_split, ep, "ev_m1_meta", len(ev_m1)),
                    legacy_sha=legacy_sha,
                )

                meta_rel_calls = int(fe_meta.relation_calls) if isinstance(fe_meta, Phase2ProtectedRelationalFrontend) else 0
                meta_orth_calls = int(fe_meta.orth_mix_calls) if isinstance(fe_meta, Phase2ProtectedRelationalFrontend) else 0

                timing_meta_eq_all = True
                if ep == "onset_and_offset":
                    timing_meta_eq_all = all(
                        torch.equal(ev0_meta_bf16[i], ev1_meta_bf16[i])
                        and torch.equal(ev_mk0[i], ev_mk1[i])
                        and torch.equal(ev_c0[i], ev_c1[i])
                        for i in range(len(ev_suite.pairs))
                    )

                meta_calib = compute_train_only_coord_scale(
                    init_sh_probe,
                    tr_meta_fp32,
                    tr_coords,
                    tr_mask,
                    eps=eps,
                    alpha_min=alpha_min,
                    alpha_max=alpha_max,
                    calib_split_id=f"{train_split}_meta_only",
                )
                tr_meta_dev = tr_meta_fp32 if dev.type == "cpu" else tr_meta_fp32.to(dev)
                meta_probe, _ = fit_fn(
                    endpoint=ep,
                    probe_kind="shallow",
                    train_tokens=tr_meta_dev,
                    train_coords=tr_coords_dev,
                    train_mask=tr_mask_dev,
                    train_examples=tr_exs,
                    d_model=d_model,
                    coord_scale=float(meta_calib["alpha"]),
                    initial_state_dict=shared_sh_sd,
                    device=dev,
                    epochs=epochs,
                    batch_size=batch_size,
                    lr=lr,
                    weight_decay=weight_decay,
                    seed=int(probe_fit_seed),
                    y_all=tr_y_dev,
                )
                del tr_meta_dev, tr_meta_fp32
                meta_bf16 = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep,
                    probe=meta_probe,
                    pairs=ev_suite.pairs,
                    tokens_m0=ev0_meta_bf16,
                    tokens_m1=ev1_meta_bf16,
                    coords_m0=ev_c0_dev,
                    coords_m1=ev_c1_dev,
                    mask_m0=ev_mk0_dev,
                    mask_m1=ev_mk1_dev,
                    collect_ln_diagnostics=False,
                )
                if cache is not None and meta_mode_ok and meta_rel_calls == 0 and meta_orth_calls == 0:
                    assert legacy_meta_ref is not None
                    with torch.inference_mode():
                        em0_ref_chk = _encode_meta_only_batch(
                            legacy_meta_ref, bx0_chk, bm0_chk, out_dtype=torch.bfloat16
                        ).cpu()
                    meta_write_ok = torch.equal(ev0_meta_bf16[:n_chk].cpu(), em0_ref_chk) and (
                        timing_meta_eq_all if ep == "onset_and_offset" else True
                    )
                    if meta_write_ok:
                        cache.ablation_ctrl_cache[("meta_only", *ctrl_key)] = {
                            "meta_bf16": copy.deepcopy(meta_bf16),
                            "timing_meta_eq_all": timing_meta_eq_all,
                        }
                del ev0_meta_bf16, ev1_meta_bf16, meta_probe

        # 4. Same-rho=0.5 nuisance lanes (constant, random, shuffled_mismatch)
        nuisance_results: dict[str, dict[str, Any]] = {}
        nuisance_outcomes_map: dict[str, list[int]] = {}
        for lane_name, fe_lane in nuisance_frontends.items():
            n_lane_key = (
                _lane_probe_cache_key(
                    fe_lane,
                    legacy_sha=legacy_sha,
                    orth_u_key=orth_u_key,
                    rel_enc_sha=rel_enc_sha,
                    const_buf_sha=const_buf_sha,
                    train_split=train_split,
                    eval_split=eval_split,
                    ep=ep,
                    n_train_exs=len(tr_exs),
                    n_eval_m0=len(ev_m0),
                    probe_fit_seed=int(probe_fit_seed),
                    epochs=int(epochs),
                    batch_size=int(batch_size),
                    lr=float(lr),
                    weight_decay=float(weight_decay),
                    alpha_min=float(alpha_min),
                    alpha_max=float(alpha_max),
                    eps=float(eps),
                )
                if cache is not None
                else None
            )
            if cache is not None and n_lane_key is not None and n_lane_key in cache.lane_probe_cache:
                cn = cache.lane_probe_cache[n_lane_key]
                nuisance_results[lane_name] = {
                    "bf16_acc": float(cn["bf16_acc"]),
                    "pair_outcomes": list(cn["pair_outcomes"]),
                    "alpha": float(cn["alpha"]),
                }
                nuisance_outcomes_map[lane_name] = list(cn["pair_outcomes"])
                continue

            tr_n_fp32 = _encode_phase2_examples_cached(
                fe_lane,
                tr_exs,
                out_dtype=torch.float32,
                row_mode="full",
                batch_size=batch_size,
                eval_cache=cache,
                suite_role_key=(train_split, ep, "tr_exs", len(tr_exs)),
                legacy_sha=legacy_sha,
            )
            ev0_n_bf16 = _encode_phase2_examples_cached(
                fe_lane,
                ev_m0,
                out_dtype=torch.bfloat16,
                row_mode="full",
                batch_size=batch_size,
                eval_cache=cache,
                suite_role_key=(eval_split, ep, "ev_m0", len(ev_m0)),
                legacy_sha=legacy_sha,
            )
            ev1_n_bf16 = _encode_phase2_examples_cached(
                fe_lane,
                ev_m1,
                out_dtype=torch.bfloat16,
                row_mode="full",
                batch_size=batch_size,
                eval_cache=cache,
                suite_role_key=(eval_split, ep, "ev_m1", len(ev_m1)),
                legacy_sha=legacy_sha,
            )

            n_calib = compute_train_only_coord_scale(
                init_sh_probe,
                tr_n_fp32,
                tr_coords,
                tr_mask,
                eps=eps,
                alpha_min=alpha_min,
                alpha_max=alpha_max,
                calib_split_id=f"{train_split}_nuisance_{lane_name}",
            )
            tr_n_dev = tr_n_fp32 if dev.type == "cpu" else tr_n_fp32.to(dev)
            n_probe, n_tel = fit_fn(
                endpoint=ep,
                probe_kind="shallow",
                train_tokens=tr_n_dev,
                train_coords=tr_coords_dev,
                train_mask=tr_mask_dev,
                train_examples=tr_exs,
                d_model=d_model,
                coord_scale=float(n_calib["alpha"]),
                initial_state_dict=shared_sh_sd,
                device=dev,
                epochs=epochs,
                batch_size=batch_size,
                lr=lr,
                weight_decay=weight_decay,
                seed=int(probe_fit_seed),
                y_all=tr_y_dev,
            )
            del tr_n_dev, tr_n_fp32
            n_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep,
                probe=n_probe,
                pairs=ev_suite.pairs,
                tokens_m0=ev0_n_bf16,
                tokens_m1=ev1_n_bf16,
                coords_m0=ev_c0_dev,
                coords_m1=ev_c1_dev,
                mask_m0=ev_mk0_dev,
                mask_m1=ev_mk1_dev,
                collect_ln_diagnostics=False,
            )
            if cache is not None and n_lane_key is not None:
                cache.lane_probe_cache[n_lane_key] = {
                    "alpha": float(n_calib["alpha"]),
                    "calib": copy.deepcopy(n_calib),
                    "sh_tel": copy.deepcopy(n_tel),
                    "sh_probe_sd": {k: v.detach().cpu().clone() for k, v in n_probe.state_dict().items()},
                    "bf16_acc": float(n_bf16["both_correct_acc"]),
                    "pair_outcomes": list(n_bf16["pair_outcomes"]),
                }
            del ev0_n_bf16, ev1_n_bf16, n_probe
            nuisance_results[lane_name] = {
                "bf16_acc": float(n_bf16["both_correct_acc"]),
                "pair_outcomes": list(n_bf16["pair_outcomes"]),
                "alpha": float(n_calib["alpha"]),
            }
            nuisance_outcomes_map[lane_name] = list(n_bf16["pair_outcomes"])

        stratum_ids = [p.stratum_id for p in ev_suite.pairs]
        bf16_deg_pp = float((sh_fp32["both_correct_acc"] - sh_bf16["both_correct_acc"]) * 100.0)

        ep_rec: dict[str, Any] = {
            "num_train_pairs": len(tr_suite.pairs),
            "num_eval_pairs": len(ev_suite.pairs),
            "raw_dsp_reference": float(dsp_res["raw_dsp_acc"]),
            "bf16_inverted_reference": float(dsp_res["bf16_inverted_acc"]),
            "bf16_inversion_drop_pp": float(dsp_res["bf16_inversion_drop_pp"]),
            "shallow_fp32": float(sh_fp32["both_correct_acc"]),
            "shallow_bf16": float(sh_bf16["both_correct_acc"]),
            "bf16_degradation_pp": bf16_deg_pp,
            "linear_fp32": float(lin_fp32["both_correct_acc"]),
            "linear_bf16": float(lin_bf16["both_correct_acc"]),
            "power_only_bf16": float(pow_bf16["both_correct_acc"]) if pow_bf16 is not None else None,
            "metadata_only_bf16": float(meta_bf16["both_correct_acc"]) if meta_bf16 is not None else None,
            "swap_bf16": float(sh_swap["both_correct_acc"]) if sh_swap is not None else None,
            "nuisance_lanes": nuisance_results,
            "no_constant_pair_output": bool(sh_bf16["no_constant_pair_output"]),
            "delta_logit_stats": sh_bf16["delta_logit_stats"],
            "ln_diagnostics": sh_bf16.get("ln_diagnostics", {}),
            "calibration": calib_full,
            "train_telemetry": {"shallow": sh_tel, "linear": lin_tel},
            "power_only_bf16_equal_all": bool(c5_power_eq_all) if c5_power_eq_all is not None else None,
            "meta_only_bf16_equal_all": bool(timing_meta_eq_all) if timing_meta_eq_all is not None else None,
            "coords_10_14_zero_leak_ok": bool(coords_10_14_zero_leak_ok),
            "power_only_relation_calls": pow_rel_calls,
            "power_only_orth_mix_calls": pow_orth_calls,
            "meta_only_relation_calls": meta_rel_calls,
            "meta_only_orth_mix_calls": meta_orth_calls,
            "stratum_ids": stratum_ids,
            "shallow_bf16_pair_outcomes": list(sh_bf16["pair_outcomes"]),
            "shallow_fp32_pair_outcomes": list(sh_fp32["pair_outcomes"]),
            "linear_bf16_pair_outcomes": list(lin_bf16["pair_outcomes"]),
            "power_only_bf16_pair_outcomes": list(pow_bf16["pair_outcomes"]) if pow_bf16 is not None else [],
            "metadata_only_bf16_pair_outcomes": list(meta_bf16["pair_outcomes"]) if meta_bf16 is not None else [],
            "swap_bf16_pair_outcomes": list(sh_swap["pair_outcomes"]) if sh_swap is not None else [],
            "nuisance_pair_outcomes": nuisance_outcomes_map,
        }

        ep_pp_rec: dict[str, Any] = {
            "shallow_bf16": sh_bf16["per_pair_records"],
            "linear_bf16": _compact_control_records(lin_bf16),
        }
        if pow_bf16 is not None:
            ep_pp_rec["power_only_bf16"] = _compact_control_records(pow_bf16)
        if meta_bf16 is not None:
            ep_pp_rec["metadata_only_bf16"] = _compact_control_records(meta_bf16)
        if sh_swap is not None:
            ep_pp_rec["swap_bf16"] = _compact_control_records(sh_swap, ev_suite.swapped_pairs)
        per_pair_records_out[ep] = ep_pp_rec

        del tr_coords, tr_mask, tr_y_all, tr_coords_dev, tr_mask_dev, tr_y_dev
        del ev_c0, ev_c1, ev_mk0, ev_mk1, ev_c0_dev, ev_c1_dev, ev_mk0_dev, ev_mk1_dev
        gc.collect()
        if dev.type == "cuda":
            torch.cuda.empty_cache()

        endpoints_out[ep] = ep_rec

    out: dict[str, Any] = {
        "schema": "phase2_frontend_legibility_v1",
        "train_split": train_split,
        "eval_split": eval_split,
        "probe_fit_seed": int(probe_fit_seed),
        "d_model": d_model,
        "is_phase2_active": bool(is_phase2_active),
        "eval_ablation_controls": bool(eval_ablation_controls),
        "probe_param_counts": probe_param_counts,
        "endpoints": endpoints_out,
        "per_pair_records": per_pair_records_out,
    }

    if qr_baseline_frontend is not None:
        if precomputed_qr_legibility is not None:
            qr_leg = dict(precomputed_qr_legibility)
        else:
            qr_leg = evaluate_frontend_legibility(
                qr_baseline_frontend,
                train_split=train_split,
                eval_split=eval_split,
                num_train_pairs=num_train_pairs,
                num_eval_pairs=num_eval_pairs,
                probe_fit_seed=probe_fit_seed,
                epochs=epochs,
                batch_size=batch_size,
                lr=lr,
                weight_decay=weight_decay,
                alpha_min=alpha_min,
                alpha_max=alpha_max,
                eps=eps,
                n_boot=n_boot,
                device=dev,
                eval_nuisance_lanes=False,
                eval_ablation_controls=False,
                qr_baseline_frontend=None,
                suites_cache=local_suites_cache,
                eval_cache=cache,
                use_eval_cache=use_eval_cache,
            )
        out["qr_baseline_legibility"] = qr_leg
        for ep_idx, ep in enumerate(PHASE1_ENDPOINTS):
            cand_ep = out["endpoints"][ep]
            qr_ep = qr_leg["endpoints"][ep]
            cand_ep["paired_comparison"] = compute_phase2_paired_comparison(
                cand_ep["shallow_bf16_pair_outcomes"],
                qr_ep["shallow_bf16_pair_outcomes"],
                cand_ep["swap_bf16_pair_outcomes"],
                cand_ep["metadata_only_bf16_pair_outcomes"],
                cand_ep["power_only_bf16_pair_outcomes"],
                cand_ep["stratum_ids"],
                nuisance_outcomes=cand_ep["nuisance_pair_outcomes"] or None,
                n_boot=int(n_boot),
                alpha=0.10,
                num_endpoints=len(PHASE1_ENDPOINTS),
                seed=PHASE2_BOOTSTRAP_SEED + ep_idx,
            )

    return out


# ---------------------------------------------------------------------------
# 4. Single-Seed Promotion Gate, Simpler-Encoder Rule & 2nd-Seed Verification
# ---------------------------------------------------------------------------


def evaluate_phase2_promotion_gate(
    endpoint_metrics: Mapping[str, Mapping[str, Any]],
    p0_audit: Mapping[str, Any],
    *,
    blocking_endpoints: Sequence[str] = DEFAULT_BLOCKING_ENDPOINTS,
    require_nuisance_lanes: bool = True,
) -> dict[str, Any]:
    """Evaluate all Section 4.3 P0, P1 absolute, and relative-to-QR Phase 2 promotion gates."""
    missing = [ep for ep in PHASE1_ENDPOINTS if ep not in endpoint_metrics]
    if missing:
        raise ValueError(f"Missing endpoints in endpoint_metrics: {missing}")

    blocking_set = tuple(ep for ep in blocking_endpoints if ep in PHASE1_ENDPOINTS)
    if not blocking_set:
        raise ValueError("blocking_endpoints must contain at least one valid Phase 1 endpoint")

    p0_audit_ok = bool(p0_audit.get("passed", False))
    raw_failed: list[str] = []
    bf16_inv_failed: list[str] = []
    early_cutoff_failed: list[str] = []
    p1_failed: list[str] = []
    rel_qr_failed: list[str] = []
    nuisance_failed: list[str] = []
    endpoint_pass_map: dict[str, bool] = {}

    for ep in PHASE1_ENDPOINTS:
        em = endpoint_metrics[ep]
        raw_val = float(em["raw_dsp_reference"])
        inv_val = float(em["bf16_inverted_reference"])
        raw_ok = math.isfinite(raw_val) and raw_val >= 0.95
        inv_ok = math.isfinite(raw_val) and math.isfinite(inv_val) and (raw_val - inv_val) <= (0.02 + 1e-12)
        if not raw_ok:
            raw_failed.append(ep)
        if not inv_ok:
            bf16_inv_failed.append(ep)

        cutoff_ok = True
        if ep == "continuous_c5_phase":
            if not bool(em.get("power_only_bf16_equal_all", False)):
                cutoff_ok = False
            if int(em.get("power_only_relation_calls", 0)) != 0 or int(em.get("power_only_orth_mix_calls", 0)) != 0:
                cutoff_ok = False
        if ep == "onset_and_offset":
            if not bool(em.get("meta_only_bf16_equal_all", False)):
                cutoff_ok = False
            if int(em.get("meta_only_relation_calls", 0)) != 0 or int(em.get("meta_only_orth_mix_calls", 0)) != 0:
                cutoff_ok = False
        if ep in ("onset_and_offset", "open_signed_frequency"):
            if not bool(em.get("coords_10_14_zero_leak_ok", True)):
                cutoff_ok = False
        if not cutoff_ok:
            early_cutoff_failed.append(ep)

        pc = em.get("paired_comparison", em)
        lcb90_bf16 = float(pc["lcb90_bf16"])
        lead_3way = float(pc["lcb90_lead_stronger_3way"])
        lead_3way_min = float(pc.get("lcb90_lead_min_3way", lead_3way))
        lead_3way_guarded = min(lead_3way, lead_3way_min)
        deg_pp = float(em["bf16_degradation_pp"])
        no_const = bool(em.get("no_constant_pair_output", False))

        p1_ok = bool(
            math.isfinite(lcb90_bf16)
            and lcb90_bf16 >= 0.75
            and math.isfinite(lead_3way_guarded)
            and lead_3way_guarded >= 0.15
            and math.isfinite(deg_pp)
            and deg_pp <= (2.0 + 1e-9)
            and no_const
        )
        if not p1_ok:
            p1_failed.append(ep)

        cand_acc = float(pc["cand_acc"])
        qr_acc = float(pc["qr_acc"])
        delta_qr = cand_acc - qr_acc
        lcb90_delta_qr = float(pc["lcb90_delta_vs_qr"])

        if ep in blocking_set:
            rel_ok = bool(
                math.isfinite(delta_qr)
                and delta_qr >= (0.10 - 1e-12)
                and math.isfinite(lcb90_delta_qr)
                and lcb90_delta_qr > 0.0
            )
            nuis_lead = pc.get("lcb90_lead_nuisance")
            if nuis_lead is None:
                nuis_ok = not require_nuisance_lanes
            else:
                nuis_ok = bool(math.isfinite(float(nuis_lead)) and float(nuis_lead) > 0.0)
            if not nuis_ok:
                nuisance_failed.append(ep)
        else:
            rel_ok = bool(math.isfinite(delta_qr) and delta_qr >= (-0.03 - 1e-12))
            nuis_ok = True

        if not rel_ok:
            rel_qr_failed.append(ep)

        ep_ok = bool(raw_ok and inv_ok and cutoff_ok and p1_ok and rel_ok and nuis_ok)
        endpoint_pass_map[ep] = ep_ok

    p0_passed = bool(
        p0_audit_ok
        and len(raw_failed) == 0
        and len(bf16_inv_failed) == 0
        and len(early_cutoff_failed) == 0
    )
    single_seed_passed = bool(
        p0_passed
        and len(p1_failed) == 0
        and len(rel_qr_failed) == 0
        and len(nuisance_failed) == 0
    )

    return {
        "single_seed_passed": single_seed_passed,
        "p0_passed": p0_passed,
        "p0_audit_passed": p0_audit_ok,
        "raw_failed_endpoints": raw_failed,
        "bf16_inv_failed_endpoints": bf16_inv_failed,
        "early_cutoff_failed_endpoints": early_cutoff_failed,
        "p1_failed_endpoints": p1_failed,
        "rel_qr_failed_endpoints": rel_qr_failed,
        "nuisance_failed_endpoints": nuisance_failed,
        "blocking_endpoints": list(blocking_set),
        "endpoint_pass_map": endpoint_pass_map,
    }


def _evaluate_precomputed_outcomes_promotion(
    precomputed_endpoint_outcomes: Mapping[str, Mapping[str, Any]],
    *,
    p0_audit: Mapping[str, Any] | None = None,
    blocking_endpoints: Sequence[str] = DEFAULT_BLOCKING_ENDPOINTS,
    n_boot: int = 20_000,
    seed: int = PHASE2_BOOTSTRAP_SEED,
) -> dict[str, Any]:
    """Evaluate single-seed Phase 2 promotion directly on precomputed outcome arrays."""
    p0_res = dict(p0_audit) if p0_audit is not None else {"passed": True}
    endpoints_out: dict[str, Any] = {}
    for ep_idx, ep in enumerate(PHASE1_ENDPOINTS):
        item = precomputed_endpoint_outcomes[ep]
        cand_out = list(item["cand_outcomes"])
        qr_out = list(item["qr_outcomes"])
        swap_out = list(item["swap_outcomes"])
        meta_out = list(item["meta_outcomes"])
        pow_out = list(item["power_outcomes"])
        stratum_ids = list(item["stratum_ids"])
        nuis_out = item.get("nuisance_outcomes")

        pc = compute_phase2_paired_comparison(
            cand_out,
            qr_out,
            swap_out,
            meta_out,
            pow_out,
            stratum_ids,
            nuisance_outcomes=nuis_out,
            n_boot=int(n_boot),
            alpha=0.10,
            num_endpoints=len(PHASE1_ENDPOINTS),
            seed=int(seed) + ep_idx,
        )
        cand_fp32 = float(item.get("cand_fp32_acc", pc["cand_acc"]))
        bf16_deg_pp = float((cand_fp32 - pc["cand_acc"]) * 100.0)
        endpoints_out[ep] = {
            "num_eval_pairs": len(cand_out),
            "raw_dsp_reference": float(item.get("raw_dsp_reference", 1.0)),
            "bf16_inverted_reference": float(item.get("bf16_inverted_reference", 1.0)),
            "bf16_inversion_drop_pp": float((item.get("raw_dsp_reference", 1.0) - item.get("bf16_inverted_reference", 1.0)) * 100.0),
            "shallow_fp32": cand_fp32,
            "shallow_bf16": float(pc["cand_acc"]),
            "bf16_degradation_pp": bf16_deg_pp,
            "linear_bf16": float(item.get("linear_bf16", pc["cand_acc"])),
            "power_only_bf16": float(pc["power_acc"]),
            "metadata_only_bf16": float(pc["meta_acc"]),
            "swap_bf16": float(pc["swap_acc"]),
            "no_constant_pair_output": bool(item.get("no_constant_pair_output", True)),
            "power_only_bf16_equal_all": bool(item.get("power_only_bf16_equal_all", True)),
            "meta_only_bf16_equal_all": bool(item.get("meta_only_bf16_equal_all", True)),
            "coords_10_14_zero_leak_ok": bool(item.get("coords_10_14_zero_leak_ok", True)),
            "power_only_relation_calls": int(item.get("power_only_relation_calls", 0)),
            "power_only_orth_mix_calls": int(item.get("power_only_orth_mix_calls", 0)),
            "meta_only_relation_calls": int(item.get("meta_only_relation_calls", 0)),
            "meta_only_orth_mix_calls": int(item.get("meta_only_orth_mix_calls", 0)),
            "stratum_ids": stratum_ids,
            "shallow_bf16_pair_outcomes": cand_out,
            "cand_pair_outcomes": cand_out,
            "qr_pair_outcomes": qr_out,
            "paired_comparison": pc,
        }

    gate = evaluate_phase2_promotion_gate(
        endpoints_out,
        p0_res,
        blocking_endpoints=blocking_endpoints,
        require_nuisance_lanes=any(bool(precomputed_endpoint_outcomes[ep].get("nuisance_outcomes")) for ep in PHASE1_ENDPOINTS),
    )
    return {
        "schema": "phase2_single_seed_promotion_v1",
        "single_seed_passed": bool(gate["single_seed_passed"]),
        "external_readers_ship_with_candidate": False,
        "p0_audit": p0_res,
        "gate": gate,
        "endpoints": endpoints_out,
    }


def evaluate_phase2_single_seed_promotion(
    candidate_frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend | None = None,
    qr_baseline_frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend | None = None,
    *,
    blocking_endpoints: Sequence[str] = DEFAULT_BLOCKING_ENDPOINTS,
    train_split: str = "phase2_probe_train",
    eval_split: str = "phase2_promotion",
    num_train_pairs: int | None = 2048,
    num_promo_pairs: int | None = 512,
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
    num_c5_stress_pairs: int = 32,
    probe_fit_seed: int = PHASE2_PROBE_FIT_SEED,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    n_boot: int = 20_000,
    device: torch.device | str | None = None,
    precomputed_endpoint_outcomes: Mapping[str, Mapping[str, Any]] | None = None,
    precomputed_p0_audit: Mapping[str, Any] | None = None,
    suites_cache: Mapping[tuple[str, str], Phase1EndpointSuite] | None = None,
    precomputed_qr_legibility: Mapping[str, Any] | None = None,
    eval_cache: _Phase2EvalCache | None = None,
    use_eval_cache: bool = True,
) -> dict[str, Any]:
    """Execute the locked Section 4.3 single-seed Phase 2 promotion gate."""
    if precomputed_endpoint_outcomes is not None:
        return _evaluate_precomputed_outcomes_promotion(
            precomputed_endpoint_outcomes,
            p0_audit=precomputed_p0_audit,
            blocking_endpoints=blocking_endpoints,
            n_boot=n_boot,
        )

    if candidate_frontend is None:
        raise ValueError("candidate_frontend is required when precomputed_endpoint_outcomes is None")
    if qr_baseline_frontend is None:
        qr_baseline_frontend = _unwrap_legacy_frontend(candidate_frontend)

    dev = torch.device(device) if device is not None else _frontend_device(candidate_frontend)
    cache = (eval_cache if eval_cache is not None else _Phase2EvalCache()) if use_eval_cache else None

    p0_audit = (
        dict(precomputed_p0_audit)
        if precomputed_p0_audit is not None
        else run_phase2_p0_preservation_audit(
            candidate_frontend,
            num_stress_pages=int(num_stress_pages),
            num_weak_cases=int(num_weak_cases),
            num_c5_pairs=int(num_c5_stress_pairs),
            batch_size=min(64, int(batch_size)),
            split_for_controls=eval_split,
            eval_cache=cache,
            use_eval_cache=use_eval_cache,
        )
    )

    leg_res = evaluate_frontend_legibility(
        candidate_frontend,
        train_split=train_split,
        eval_split=eval_split,
        num_train_pairs=num_train_pairs,
        num_eval_pairs=num_promo_pairs,
        probe_fit_seed=probe_fit_seed,
        epochs=epochs,
        batch_size=batch_size,
        lr=lr,
        n_boot=n_boot,
        device=dev,
        qr_baseline_frontend=qr_baseline_frontend,
        suites_cache=suites_cache,
        precomputed_qr_legibility=precomputed_qr_legibility,
        eval_cache=cache,
        use_eval_cache=use_eval_cache,
    )

    gate = evaluate_phase2_promotion_gate(
        leg_res["endpoints"],
        p0_audit,
        blocking_endpoints=blocking_endpoints,
        require_nuisance_lanes=bool(leg_res.get("is_phase2_active", False)),
    )

    return {
        "schema": "phase2_single_seed_promotion_v1",
        "single_seed_passed": bool(gate["single_seed_passed"]),
        "external_readers_ship_with_candidate": False,
        "train_split": train_split,
        "eval_split": eval_split,
        "probe_fit_seed": int(probe_fit_seed),
        "p0_audit": p0_audit,
        "gate": gate,
        "endpoints": leg_res["endpoints"],
        "qr_baseline_legibility": leg_res.get("qr_baseline_legibility"),
        "per_pair_records": leg_res["per_pair_records"],
    }


def _infer_arm_simplicity_meta(arm_name: str, entry: Mapping[str, Any]) -> dict[str, Any]:
    lname = arm_name.lower()
    encoder_mode = str(
        entry.get(
            "encoder_mode",
            "local_only" if ("local" in lname and "global" not in lname) else "global_4layer",
        )
    )
    if "objective_mode" in entry:
        objective_mode = str(entry["objective_mode"])
    elif "use_op_losses" in entry:
        objective_mode = "recon_plus_op" if bool(entry["use_op_losses"]) else "recon_only"
    else:
        objective_mode = (
            "recon_plus_op"
            if any(t in lname for t in ("plus_op", "recon_op", "operator", "hw", "winning_obj"))
            else "recon_only"
        )

    if "data_regime" in entry:
        data_regime = str(entry["data_regime"])
    elif "use_real_rf_mix" in entry:
        data_regime = "mixed_80_20_real" if bool(entry["use_real_rf_mix"]) else "synth_only"
    else:
        data_regime = (
            "mixed_80_20_real"
            if any(t in lname for t in ("80_20", "real", "mixed"))
            else "synth_only"
        )
    complexity_rank = (
        1 if data_regime == "mixed_80_20_real" else 0,
        1 if encoder_mode == "global_4layer" else 0,
        1 if objective_mode == "recon_plus_op" else 0,
    )
    return {
        "arm_name": arm_name,
        "encoder_mode": encoder_mode,
        "objective_mode": objective_mode,
        "data_regime": data_regime,
        "complexity_rank": complexity_rank,
    }


def _unwrap_seed_result(entry: Mapping[str, Any]) -> Mapping[str, Any]:
    if "single_seed_result" in entry and isinstance(entry["single_seed_result"], Mapping):
        return entry["single_seed_result"]
    return entry


def _extract_cand_outcomes(seed_res: Mapping[str, Any], ep: str) -> tuple[list[int], list[str]]:
    ep_d = seed_res["endpoints"][ep]
    if "shallow_bf16_pair_outcomes" in ep_d:
        out = [int(x) for x in ep_d["shallow_bf16_pair_outcomes"]]
    elif "cand_pair_outcomes" in ep_d:
        out = [int(x) for x in ep_d["cand_pair_outcomes"]]
    else:
        raise KeyError(f"Endpoint {ep!r} missing pair outcomes for mechanism increment check")
    strata = list(ep_d["stratum_ids"])
    return out, strata


def _check_mechanism_increment(
    complex_res: Mapping[str, Any],
    simple_res: Mapping[str, Any],
    *,
    blocking_endpoints: Sequence[str],
    n_boot: int = 20_000,
    alpha: float = 0.10,
    seed: int = PHASE2_BOOTSTRAP_SEED + 500,
) -> dict[str, Any]:
    """Verify paired lcb90(complex - simple) > 0 on >= 1 blocking endpoint and <= 3 pp drop elsewhere."""
    per_ep: dict[str, Any] = {}
    any_blocking_lcb_pos = False
    no_regression = True

    for ep_idx, ep in enumerate(PHASE1_ENDPOINTS):
        c_out, strata_c = _extract_cand_outcomes(complex_res, ep)
        s_out, strata_s = _extract_cand_outcomes(simple_res, ep)
        if len(c_out) != len(s_out) or len(c_out) == 0:
            raise ValueError(f"Mismatched outcome lengths for mechanism increment on {ep}")
        if strata_c != strata_s:
            raise ValueError(f"Mismatched stratum_ids for mechanism increment on {ep}")

        c_arr = np.asarray(c_out, dtype=np.float64)
        s_arr = np.asarray(s_out, dtype=np.float64)
        n_pairs = len(c_out)
        sorted_strata = sorted(set(strata_c))
        stratum_indices = [
            np.array([i for i, sid in enumerate(strata_c) if sid == st], dtype=np.int64)
            for st in sorted_strata
        ]
        rng = np.random.default_rng(int(seed) + ep_idx)
        boot_diff = np.zeros(int(n_boot), dtype=np.float64)
        for idxs in stratum_indices:
            m_s = len(idxs)
            draw = rng.integers(0, m_s, size=(int(n_boot), m_s))
            picked = idxs[draw]
            boot_diff += (c_arr[picked] - s_arr[picked]).sum(axis=1)
        boot_diff /= float(n_pairs)

        delta_point = float(c_arr.mean() - s_arr.mean())
        lcb90_diff = float(np.percentile(boot_diff, 100.0 * float(alpha)))
        if delta_point < (-0.03 - 1e-12):
            no_regression = False
        if ep in blocking_endpoints and lcb90_diff > 0.0:
            any_blocking_lcb_pos = True

        per_ep[ep] = {
            "complex_acc": float(c_arr.mean()),
            "simple_acc": float(s_arr.mean()),
            "delta_acc": delta_point,
            "lcb90_diff": lcb90_diff,
        }

    passed = bool(no_regression and any_blocking_lcb_pos)
    return {
        "passed": passed,
        "no_regression_le_3pp": no_regression,
        "any_blocking_lcb90_gt_0": any_blocking_lcb_pos,
        "endpoints": per_ep,
    }


def _invoke_seed2_verifier(
    seed2_verifier_fn: Any,
    arm_name: str,
    arm_entry: Mapping[str, Any],
) -> Mapping[str, Any]:
    sig = inspect.signature(seed2_verifier_fn)
    positional = [
        p
        for p in sig.parameters.values()
        if p.kind in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)
    ]
    has_varargs = any(p.kind == inspect.Parameter.VAR_POSITIONAL for p in sig.parameters.values())
    if has_varargs or len(positional) >= 2:
        return seed2_verifier_fn(arm_name, arm_entry)
    return seed2_verifier_fn(arm_name)


def _compact_arm_summary_for_report(seed_res: Mapping[str, Any]) -> dict[str, Any]:
    cleaned = _strip_per_pair_records_from_summary(dict(seed_res))
    cleaned.pop("qr_baseline_legibility", None)
    return cleaned


def _infer_arm_meta_from_ckpt(
    arm_name: str,
    ckpt_meta: Mapping[str, Any] | None,
    default_enc_mode: str,
) -> tuple[str, str, str]:
    if ckpt_meta is not None:
        scr_meta = ckpt_meta.get("screen_metadata", {})
        if not isinstance(scr_meta, Mapping):
            scr_meta = {}
        enc_mode = str(ckpt_meta.get("encoder_mode", default_enc_mode))
        if "use_op_losses" in scr_meta:
            obj_mode = "recon_plus_op" if bool(scr_meta["use_op_losses"]) else "recon_only"
        elif "objective_mode" in scr_meta:
            obj_mode = str(scr_meta["objective_mode"])
        else:
            obj_mode = _infer_arm_simplicity_meta(arm_name, {})["objective_mode"]
        if "use_real_rf_mix" in scr_meta:
            data_reg = "mixed_80_20_real" if bool(scr_meta["use_real_rf_mix"]) else "synth_only"
        elif "data_regime" in scr_meta:
            data_reg = str(scr_meta["data_regime"])
        else:
            data_reg = _infer_arm_simplicity_meta(arm_name, {})["data_regime"]
        return enc_mode, obj_mode, data_reg
    return str(default_enc_mode), "recon_only", "synth_only"


def _compute_seed1_selection_chain(
    ablation_meta: Mapping[str, Mapping[str, Any]],
    ablation_results: Mapping[str, Mapping[str, Any]],
    *,
    blocking_endpoints: Sequence[str],
    n_boot: int,
) -> tuple[list[str], str | None, list[str], dict[str, Any], bool]:
    eligible_arms = [n for n, m in ablation_meta.items() if bool(m.get("single_seed_passed", False))]
    eligible_sorted = sorted(eligible_arms, key=lambda n: (ablation_meta[n]["complexity_rank"], n))
    seed1_increment_checks: dict[str, Any] = {}
    if not eligible_sorted:
        return eligible_sorted, None, [], seed1_increment_checks, False

    simplest_arm = eligible_sorted[0]
    seed1_winner = simplest_arm
    promotion_chain: list[str] = [simplest_arm]

    for cand_arm in eligible_sorted[1:]:
        if ablation_meta[cand_arm]["complexity_rank"] == ablation_meta[seed1_winner]["complexity_rank"]:
            continue
        inc = _check_mechanism_increment(
            ablation_results[cand_arm],
            ablation_results[seed1_winner],
            blocking_endpoints=blocking_endpoints,
            n_boot=n_boot,
            seed=PHASE2_BOOTSTRAP_SEED + 600,
        )
        key = f"{cand_arm}__vs__{seed1_winner}"
        seed1_increment_checks[key] = inc
        if inc["passed"]:
            seed1_winner = cand_arm
            promotion_chain.append(cand_arm)

    had_demoted_complex_on_seed1 = (
        (seed1_winner == simplest_arm)
        and (len(eligible_sorted) > 1)
        and any(
            ablation_meta[a]["complexity_rank"] > ablation_meta[simplest_arm]["complexity_rank"]
            for a in eligible_sorted
        )
    )
    return eligible_sorted, seed1_winner, promotion_chain, seed1_increment_checks, had_demoted_complex_on_seed1


def select_phase2_step_winner_from_report(
    report_or_path: Mapping[str, Any] | Path | str,
    *,
    step: str,
    win_op_losses: bool | None = None,
    win_encoder_mode: str | None = None,
    blocking_endpoints: Sequence[str] = DEFAULT_BLOCKING_ENDPOINTS,
    n_boot: int = 5000,
) -> bool | str:
    """Programmatically select Step 2/3/4 Phase 2 winner from a phase2_eval report JSON.

    Matches ``select_phase2_winner_and_verify_seed2`` simplicity-first & paired LCB90 > 0
    mechanism-increment rules using ``selected_arm`` / ``seed1_recommended_arm`` / ``arm_results``.
    """
    if isinstance(report_or_path, (Path, str)):
        report: Mapping[str, Any] = json.loads(Path(report_or_path).read_text(encoding="utf-8"))
    else:
        report = report_or_path

    if step == "step2":
        simpler_arm = "global_recon_only"
        complex_arm = "global_recon_plus_op"
        simpler_val: bool | str = False
        complex_val: bool | str = True
    elif step == "step3":
        if win_op_losses is None:
            raise ValueError("win_op_losses is required when step == 'step3'")
        simpler_arm = "local_only_winning_obj"
        complex_arm = "global_recon_plus_op" if bool(win_op_losses) else "global_recon_only"
        simpler_val = "local_only"
        complex_val = "global_4layer"
    elif step == "step4":
        if win_op_losses is None or win_encoder_mode is None:
            raise ValueError("win_op_losses and win_encoder_mode are required when step == 'step4'")
        win_global = "global_recon_plus_op" if bool(win_op_losses) else "global_recon_only"
        simpler_arm = "local_only_winning_obj" if str(win_encoder_mode) == "local_only" else win_global
        complex_arm = "winning_mixed_80_20_real"
        simpler_val = False
        complex_val = True
    else:
        raise ValueError(f"step must be in ('step2', 'step3', 'step4'), got {step!r}")

    rec_arm = report.get("selected_arm") or report.get("seed1_recommended_arm")
    if rec_arm == simpler_arm:
        return simpler_val
    if rec_arm == complex_arm:
        return complex_val

    arm_results = report.get("arm_results", {})
    if not isinstance(arm_results, Mapping):
        return simpler_val

    s_res = arm_results.get(simpler_arm)
    c_res = arm_results.get(complex_arm)
    if not isinstance(s_res, Mapping) or not isinstance(c_res, Mapping):
        return simpler_val

    s_passed = bool(s_res.get("single_seed_passed", False))
    c_passed = bool(c_res.get("single_seed_passed", False))
    if s_passed and not c_passed:
        return simpler_val
    if c_passed and not s_passed:
        return complex_val

    # Check paired mechanism increment (complex vs simpler) via precomputed check or outcome arrays
    inc_checks = report.get("seed1_increment_checks", {})
    inc_key = f"{complex_arm}__vs__{simpler_arm}"
    inc: Mapping[str, Any] | None = inc_checks.get(inc_key) if isinstance(inc_checks, Mapping) else None
    if not isinstance(inc, Mapping):
        try:
            inc = _check_mechanism_increment(
                c_res,
                s_res,
                blocking_endpoints=blocking_endpoints,
                n_boot=int(n_boot),
                seed=PHASE2_BOOTSTRAP_SEED + 610,
            )
        except Exception:
            return simpler_val

    s_ep_pass = sum(
        1 for ok in (s_res.get("gate", {}) or {}).get("endpoint_pass_map", {}).values() if ok
    )
    c_ep_pass = sum(
        1 for ok in (c_res.get("gate", {}) or {}).get("endpoint_pass_map", {}).values() if ok
    )
    if bool(inc.get("passed", False)) and c_ep_pass >= s_ep_pass:
        return complex_val
    return simpler_val


@torch.no_grad()
def evaluate_dev_real_rf_transfer(
    candidate_frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
    qr_baseline_frontend: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
    *,
    public_cache_dir: Path | str | None = None,
    allow_remote_fetch: bool = False,
    batch_size: int = 16,
) -> dict[str, Any]:
    """Safely evaluate non-leaking held-out dev real-RF summary stats via CleanRealRFTrainMixer."""
    from .phase2_ssl_data import (
        CleanRealRFTrainMixer,
        _find_local_asset_file,
        get_clean_phase2_dev_real_rf_asset_ids,
        get_clean_phase2_train_real_rf_asset_ids,
    )
    from .public_datasets import default_external_cache_dir

    cache_p = (
        Path(public_cache_dir).expanduser()
        if public_cache_dir is not None and str(public_cache_dir).strip()
        else (default_external_cache_dir() / "public_datasets")
    )
    all_train_ids = get_clean_phase2_train_real_rf_asset_ids()
    all_dev_ids = get_clean_phase2_dev_real_rf_asset_ids()

    mixer: CleanRealRFTrainMixer | None = None
    try:
        cached_train = [aid for aid in all_train_ids if _find_local_asset_file(cache_p, aid) is not None]
        cached_dev = [aid for aid in all_dev_ids if _find_local_asset_file(cache_p, aid) is not None]
        if cached_train and cached_dev:
            mixer = CleanRealRFTrainMixer(
                train_asset_ids=cached_train,
                dev_asset_ids=cached_dev,
                local_real_dir=cache_p,
                cache_dir=cache_p,
                max_pages_per_asset=16,
                allow_remote_fetch=False,
            )
    except Exception:
        mixer = None

    if (mixer is None or not mixer.dev_pages) and allow_remote_fetch:
        try:
            train_sub = (
                [aid for aid in all_train_ids if _find_local_asset_file(cache_p, aid) is not None][:1]
                or [aid for aid in all_train_ids if aid.startswith("camras_satnogs_")][:1]
                or list(all_train_ids[:1])
            )
            dev_camras = [aid for aid in all_dev_ids if aid.startswith("camras_satnogs_")][:4]
            dev_cached_cttc = [
                aid
                for aid in all_dev_ids
                if (not aid.startswith("camras_satnogs_")) and _find_local_asset_file(cache_p, aid) is not None
            ]
            dev_sub = sorted(set(dev_camras + dev_cached_cttc)) or list(all_dev_ids[:4])
            mixer = CleanRealRFTrainMixer(
                train_asset_ids=train_sub,
                dev_asset_ids=dev_sub,
                local_real_dir=cache_p,
                cache_dir=cache_p,
                max_pages_per_asset=16,
                allow_remote_fetch=True,
            )
        except Exception as exc:
            return {
                "enabled": True,
                "status": f"unavailable:{type(exc).__name__}",
                "dev_pages_count": 0,
                "dev_assets_loaded": 0,
                "summary_var": None,
                "zero_overlap_passed": None,
            }

    if mixer is None or not mixer.dev_pages:
        return {
            "enabled": True,
            "status": "no_dev_pages_available",
            "dev_pages_count": 0,
            "dev_assets_loaded": 0,
            "summary_var": None,
            "zero_overlap_passed": bool(mixer.cross_split_overlap_audit.get("zero_overlap_passed", False))
            if mixer is not None
            else None,
        }

    bsz = max(1, min(int(batch_size), len(mixer.dev_pages)))
    batch = mixer.get_dev_transfer_batch(batch_size=bsz)
    candidate_frontend.eval()
    qr_baseline_frontend.eval()
    if isinstance(candidate_frontend, Phase2ProtectedRelationalFrontend):
        tok_bf16, h_sum, _ = candidate_frontend.forward_with_summaries(
            batch["x_parent"], batch["metadata"], out_dtype=torch.bfloat16
        )
    else:
        tok_bf16 = candidate_frontend(batch["x_parent"], batch["metadata"], out_dtype=torch.bfloat16)
        h_sum = None
    qr_tok_bf16 = qr_baseline_frontend(batch["x_parent"], batch["metadata"], out_dtype=torch.bfloat16)

    spec_slice = slice(NUM_RAW_TOKENS, NUM_RAW_TOKENS + NUM_SPEC_TOKENS)
    spec_var = float(tok_bf16[:, spec_slice, :].float().var(dim=0, unbiased=False).mean().item())
    delta_vs_qr_spec_l2 = float(
        (tok_bf16[:, spec_slice, :].float() - qr_tok_bf16[:, spec_slice, :].float()).norm(dim=-1).mean().item()
    )
    summary_var = (
        float(h_sum.float().var(dim=0, unbiased=False).mean().item()) if h_sum is not None else None
    )
    return {
        "enabled": True,
        "status": "ok",
        "split": str(batch.get("split", "phase2_ssl_dev")),
        "dev_pages_count": int(len(mixer.dev_pages)),
        "dev_assets_loaded": int(mixer.dev_audit.get("num_assets_loaded", 0)),
        "batch_size": int(bsz),
        "summary_var": summary_var,
        "spec_token_var": spec_var,
        "delta_vs_qr_spec_l2": delta_vs_qr_spec_l2,
        "bf16_all_finite": bool(torch.isfinite(tok_bf16).all().item()),
        "zero_overlap_passed": bool(mixer.cross_split_overlap_audit.get("zero_overlap_passed", False)),
    }


def format_phase2_promotion_markdown(report: Mapping[str, Any]) -> str:
    """Format the Phase 2 Promotion & 2nd-Seed Report as clean Markdown."""
    lines = [
        "# Phase 2 Frozen-Token Promotion & 2nd-Seed Verification Report",
        "",
        f"- **Verdict**: `{report['verdict']}`",
        f"- **Eval Split**: `{report.get('eval_split', 'phase2_promotion')}`",
        *(
            [f"- **Primary Arm**: `{report.get('primary_arm')}`"]
            if report.get("primary_arm") is not None
            else []
        ),
        f"- **Selected Arm**: `{report.get('selected_arm')}`",
        f"- **Demoted to Simpler**: `{report.get('demoted_to_simpler', False)}`",
        f"- **External Readers Ship With Candidate**: `{report['external_readers_ship_with_candidate']}`",
        f"- **Modality Label**: `{report['csi_hook']['modality_label']}` (`{report['csi_hook']['status']}`)",
        "",
        "## Ablation Ladder Summary (Seed 1)",
        "",
        "| Arm | Encoder | Objective | Data | Passed S1 |",
        "|---|---|---|---|---|",
    ]
    for arm_name, arm_meta in report.get("ablation_summary", {}).items():
        lines.append(
            f"| `{arm_name}` | `{arm_meta['encoder_mode']}` | `{arm_meta['objective_mode']}` | "
            f"`{arm_meta['data_regime']}` | `{arm_meta['single_seed_passed']}` |"
        )

    dev_tr = report.get("dev_real_transfer")
    if isinstance(dev_tr, Mapping):
        lines.extend(
            [
                "",
                "## Dev Real-RF Transfer Summary (Non-Leaking)",
                "",
                f"- **Status**: `{dev_tr.get('status')}`",
                f"- **Dev Pages Count**: `{dev_tr.get('dev_pages_count')}` (`assets={dev_tr.get('dev_assets_loaded')}`)",
                f"- **Summary Var**: `{dev_tr.get('summary_var')}`",
                f"- **Spec Token Var**: `{dev_tr.get('spec_token_var')}`",
                f"- **Zero Overlap Passed**: `{dev_tr.get('zero_overlap_passed')}`",
            ]
        )

    for seed_tag in ("seed1_selected_result", "seed2_selected_result"):
        sr = report.get(seed_tag)
        if not isinstance(sr, Mapping):
            continue
        ep_map = sr.get("endpoints", {})
        if not isinstance(ep_map, Mapping) or not all(ep in ep_map for ep in PHASE1_ENDPOINTS):
            lines.extend(
                [
                    "",
                    f"## {seed_tag} (`passed={sr.get('single_seed_passed')}`)",
                    "",
                    f"- **Note**: `{sr.get('reason', 'No endpoint metrics recorded.')}`",
                ]
            )
            continue
        lines.extend(
            [
                "",
                f"## {seed_tag} (`passed={sr.get('single_seed_passed')}`)",
                "",
                "| Endpoint | Raw DSP | BF16 Inv | QR BF16 | Cand BF16 | Delta vs QR (LCB90) | 4-Cell (WW/Fix/Brk/RR) | LCB90 (>=75%) | 3-Way Ctrl Lead LCB90 (>=15pp) | Nuisance Lead LCB90 | Pass |",
                "|---|---|---|---|---|---|---|---|---|---|---|",
            ]
        )
        gate_map = sr.get("gate", {}).get("endpoint_pass_map", {})
        for ep in PHASE1_ENDPOINTS:
            em = ep_map[ep]
            pc = em.get("paired_comparison", em)
            fc = pc["four_cell_vs_qr"]
            fc_str = f"{fc['both_wrong']}/{fc['fixed']}/{fc['broken']}/{fc['both_right']}"
            nuis_v = pc.get("lcb90_lead_nuisance")
            nuis_str = f"{float(nuis_v)*100.0:+.2f} pp" if nuis_v is not None else "N/A"
            lines.append(
                f"| `{ep}` | {em['raw_dsp_reference']*100.0:.2f}% | {em['bf16_inverted_reference']*100.0:.2f}% | "
                f"{pc['qr_acc']*100.0:.2f}% | {pc['cand_acc']*100.0:.2f}% | "
                f"{pc['delta_vs_qr']*100.0:+.2f} pp ({pc['lcb90_delta_vs_qr']*100.0:+.2f}) | "
                f"{fc_str} | {pc['lcb90_bf16']*100.0:.2f}% | "
                f"`{pc['stronger_control_3way']}` {pc['lcb90_lead_stronger_3way']*100.0:+.2f} pp | "
                f"{nuis_str} | `{gate_map.get(ep)}` |"
            )

    return "\n".join(lines) + "\n"


def select_phase2_winner_and_verify_seed2(
    ablation_candidates: Mapping[str, Mapping[str, Any]],
    seed2_verifier_fn: Any,
    *,
    blocking_endpoints: Sequence[str] = DEFAULT_BLOCKING_ENDPOINTS,
    n_boot: int = 20_000,
    out_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
    csi_spec: TypedCSIProbeSpec | None = None,
    report_stem: str = "phase2_promotion_report",
    eval_split: str = "phase2_promotion",
    extra_report_fields: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Select simplest eligible Phase 2 encoder/objective and verify on an independent 2nd seed."""
    if not ablation_candidates:
        raise ValueError("ablation_candidates cannot be empty")
    stem = _validate_report_stem(report_stem)
    json_name, md_name, pp_name = _report_filenames(stem)

    ablation_meta: dict[str, dict[str, Any]] = {}
    ablation_results: dict[str, Mapping[str, Any]] = {}

    for arm_name, entry in ablation_candidates.items():
        res = _unwrap_seed_result(entry)
        meta = _infer_arm_simplicity_meta(arm_name, entry)
        passed_s1 = bool(res.get("single_seed_passed", False))
        ablation_meta[arm_name] = {**meta, "single_seed_passed": passed_s1}
        ablation_results[arm_name] = res

    (
        eligible_sorted,
        seed1_winner,
        promotion_chain,
        seed1_increment_checks,
        had_demoted_complex_on_seed1,
    ) = _compute_seed1_selection_chain(
        ablation_meta,
        ablation_results,
        blocking_endpoints=blocking_endpoints,
        n_boot=n_boot,
    )

    seed2_results: dict[str, Mapping[str, Any]] = {}
    seed2_increment_checks: dict[str, Any] = {}

    verdict = VERDICT_STOP_FAILED
    selected_arm: str | None = None
    demoted_to_simpler = False
    reason = ""

    if not eligible_sorted:
        verdict = VERDICT_STOP_FAILED
        reason = "No candidate arm passed Seed 1 Section 4.3 P0/P1/QR promotion gates."
    else:
        assert seed1_winner is not None
        simplest_arm = eligible_sorted[0]

        # Verify independent 2nd encoder seed across the promotion chain
        def _get_s2(arm: str) -> tuple[Mapping[str, Any], bool]:
            if arm not in seed2_results:
                seed2_results[arm] = _invoke_seed2_verifier(
                    seed2_verifier_fn, arm, ablation_candidates[arm]
                )
            res_s2 = seed2_results[arm]
            return res_s2, bool(res_s2.get("single_seed_passed", False))

        idx = len(promotion_chain) - 1
        hop_idx = 0
        while idx >= 0:
            cur = promotion_chain[idx]
            s2_cur_res, s2_cur_ok = _get_s2(cur)
            if not s2_cur_ok:
                idx -= 1
                continue

            if idx == 0:
                selected_arm = cur
                if cur != seed1_winner or had_demoted_complex_on_seed1:
                    verdict = VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE
                    demoted_to_simpler = True
                    if cur != seed1_winner:
                        reason = (
                            f"More complex arm(s) failed Seed 2 verification or mechanism increment; "
                            f"demoted to {cur} which passed Seed 1 & Seed 2."
                        )
                    else:
                        reason = (
                            f"More complex eligible arm(s) showed no paired LCB90 > 0 increment over "
                            f"{cur} on Seed 1; demoted to {cur} which passed Seed 2."
                        )
                else:
                    verdict = VERDICT_PROMOTE_TO_PHASE3
                    reason = f"Simplest eligible arm {cur} passed all Section 4.3 gates on Seed 1 & Seed 2."
                break

            prev_idx: int | None = None
            for j in range(idx - 1, -1, -1):
                _, s2_prev_ok = _get_s2(promotion_chain[j])
                if s2_prev_ok:
                    prev_idx = j
                    break

            if prev_idx is None:
                selected_arm = cur
                simpler_arms = promotion_chain[:idx]
                missing_s2_arms = [
                    a
                    for a in simpler_arms
                    if (
                        seed2_results.get(a, {}).get("seed2_evaluated") is False
                        or "no seed-2 checkpoint" in str(seed2_results.get(a, {}).get("reason", "")).lower()
                        or "not evaluated on seed 2" in str(seed2_results.get(a, {}).get("reason", "")).lower()
                    )
                ]
                failed_s2_arms = [a for a in simpler_arms if a not in missing_s2_arms]
                if failed_s2_arms and missing_s2_arms:
                    simpler_status_clause = (
                        f"simpler chain member(s) {failed_s2_arms} failed Seed 2 and "
                        f"{missing_s2_arms} lacked a Seed-2 checkpoint / were not evaluated on Seed 2"
                    )
                elif missing_s2_arms:
                    simpler_status_clause = (
                        f"simpler chain member(s) {missing_s2_arms} lacked a Seed-2 checkpoint / "
                        f"were not evaluated on Seed 2"
                    )
                else:
                    simpler_status_clause = "simpler chain member(s) failed Seed 2"
                if cur != seed1_winner:
                    verdict = VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE
                    demoted_to_simpler = True
                    reason = (
                        f"{seed1_winner} failed Seed 2; {cur} passed Seed 1 & Seed 2 Section 4.3 gates "
                        f"while {simpler_status_clause}."
                    )
                else:
                    verdict = VERDICT_PROMOTE_TO_PHASE3
                    reason = (
                        f"{cur} passed Seed 1 & Seed 2 Section 4.3 gates while "
                        f"{simpler_status_clause}."
                    )
                break

            prev_arm = promotion_chain[prev_idx]
            s2_prev_res, _ = _get_s2(prev_arm)
            inc_s2 = _check_mechanism_increment(
                s2_cur_res,
                s2_prev_res,
                blocking_endpoints=blocking_endpoints,
                n_boot=n_boot,
                seed=PHASE2_BOOTSTRAP_SEED + 700 + hop_idx,
            )
            hop_idx += 1
            seed2_increment_checks[f"{cur}__vs__{prev_arm}"] = inc_s2
            if inc_s2["passed"]:
                selected_arm = cur
                if cur != seed1_winner:
                    verdict = VERDICT_DEMOTE_TO_SIMPLER_AND_PROMOTE
                    demoted_to_simpler = True
                    reason = (
                        f"{seed1_winner} failed Seed 2; demoted to {cur} which passed Seed 1 & Seed 2 "
                        f"and reproduced paired LCB90 > 0 increment over {prev_arm}."
                    )
                else:
                    verdict = VERDICT_PROMOTE_TO_PHASE3
                    reason = (
                        f"{cur} passed all gates on Seed 1 & Seed 2 and reproduced "
                        f"paired LCB90 > 0 increment over {prev_arm}."
                    )
                break
            idx = prev_idx

        if selected_arm is None:
            verdict = VERDICT_STOP_FAILED
            reason = f"All Seed 1 promotion chain arms ({promotion_chain}) failed Seed 2 Section 4.3 verification."

    csi_obj = csi_spec if csi_spec is not None else TypedCSIProbeSpec()
    s1_ref_arm = selected_arm or seed1_winner
    s1_sel_res = (
        ablation_results[s1_ref_arm]
        if s1_ref_arm is not None
        else ablation_results[next(iter(ablation_results))]
    )
    s2_sel_res = (
        seed2_results.get(s1_ref_arm)
        if s1_ref_arm is not None
        else (seed2_results[next(iter(seed2_results))] if seed2_results else None)
    )

    report: dict[str, Any] = {
        "schema": "phase2_promotion_report_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "eval_split": str(eval_split),
        "report_stem": stem,
        "verdict": verdict,
        "reason": reason,
        "selected_arm": selected_arm,
        "demoted_to_simpler": bool(demoted_to_simpler),
        "external_readers_ship_with_candidate": False,
        "blocking_endpoints": list(blocking_endpoints),
        "ablation_summary": ablation_meta,
        "arm_results": {k: _compact_arm_summary_for_report(v) for k, v in ablation_results.items()},
        "seed1_increment_checks": seed1_increment_checks,
        "seed2_increment_checks": seed2_increment_checks,
        "seed1_selected_result": _strip_per_pair_records_from_summary(dict(s1_sel_res)),
        "seed2_selected_result": _strip_per_pair_records_from_summary(dict(s2_sel_res)) if s2_sel_res is not None else None,
        "csi_hook": csi_obj.to_report_dict(),
    }
    if extra_report_fields:
        for fk, fv in extra_report_fields.items():
            if fk not in report:
                report[fk] = fv

    if out_dir is not None:
        rr = Path(repo_root).resolve() if repo_root is not None else Path(__file__).resolve().parents[2]
        out_p = Path(out_dir)
        if not out_p.is_absolute():
            out_p = rr / out_p
        out_p.mkdir(parents=True, exist_ok=True)
        report["out_dir_rel"] = repo_rel_posix(out_p, rr)

        per_pair_payload: dict[str, Any] = {
            "schema": "phase2_per_pair_records_v1",
            "eval_split": str(eval_split),
            "verdict": verdict,
            "selected_arm": selected_arm,
            "seed1": s1_sel_res.get("per_pair_records", {}),
            "seed2": s2_sel_res.get("per_pair_records", {}) if s2_sel_res is not None else {},
        }
        pp_path = out_p / pp_name
        pp_bytes = _write_compact_per_pair_json(pp_path, per_pair_payload)
        if pp_bytes > MAX_PER_PAIR_JSON_BYTES:
            raise RuntimeError(f"{pp_name} exceeded {MAX_PER_PAIR_JSON_BYTES} bytes: {pp_bytes}")
        report["per_pair_records_file"] = pp_name
        report["per_pair_records_bytes"] = pp_bytes

        write_phase1_sanitized_json(out_p / json_name, report)
        (out_p / md_name).write_text(
            _sanitize_text_full(format_phase2_promotion_markdown(report)),
            encoding="utf-8",
        )

    return _sanitize_obj(report)


# ---------------------------------------------------------------------------
# 5. CLI Entrypoint (Dry-Run, CPU-Smoke, Live Evaluation)
# ---------------------------------------------------------------------------


def _safe_arm_cache_key(name: str) -> str:
    return "".join(ch if (ch.isalnum() or ch in ("_", "-", ".")) else "_" for ch in str(name))


def _write_compact_arm_cache_json(path: Path, payload: Mapping[str, Any]) -> None:
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    clean_obj = _sanitize_obj(payload)
    txt = json.dumps(clean_obj, separators=(",", ":"), allow_nan=False)
    tmp_p = p.with_name(f"{p.name}.tmp")
    tmp_p.write_text(txt, encoding="utf-8")
    tmp_p.replace(p)


def _invoke_on_arm_complete(cb: Any, info: Mapping[str, Any]) -> None:
    if not callable(cb):
        return
    takes_arg = True
    try:
        sig = inspect.signature(cb)
        params = [
            p
            for p in sig.parameters.values()
            if p.kind in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)
        ]
        has_varargs = any(p.kind == inspect.Parameter.VAR_POSITIONAL for p in sig.parameters.values())
        takes_arg = bool(has_varargs or len(params) >= 1)
    except Exception:
        takes_arg = True
    if takes_arg:
        cb(info)
    else:
        cb()


def _arm_cache_expected_meta(
    *,
    arm_key: str,
    ckpt_sha256: str,
    stage14b_sha256: str,
    eval_split: str,
    probe_fit_seed: int,
    probe_train_pairs: int,
    promo_pairs: int,
    num_stress_pages: int,
    num_weak_cases: int,
    num_c5_stress_pairs: int,
    n_boot: int,
    epochs: int,
    batch_size: int,
    lr: float,
    blocking_endpoints: Sequence[str],
    eval_ablation_controls: bool,
    eval_nuisance_lanes: bool,
    eval_dev_real_transfer: bool,
) -> dict[str, Any]:
    return {
        "schema": "phase2_arm_eval_cache_v1",
        "arm_name": str(arm_key),
        "ckpt_sha256": str(ckpt_sha256),
        "stage14b_sha256": str(stage14b_sha256),
        "eval_split": str(eval_split),
        "probe_fit_seed": int(probe_fit_seed),
        "probe_train_pairs": int(probe_train_pairs),
        "promo_pairs": int(promo_pairs),
        "num_stress_pages": int(num_stress_pages),
        "num_weak_cases": int(num_weak_cases),
        "num_c5_stress_pairs": int(num_c5_stress_pairs),
        "n_boot": int(n_boot),
        "epochs": int(epochs),
        "batch_size": int(batch_size),
        "lr": float(lr),
        "blocking_endpoints": [str(x) for x in blocking_endpoints],
        "eval_ablation_controls": bool(eval_ablation_controls),
        "eval_nuisance_lanes": bool(eval_nuisance_lanes),
        "eval_dev_real_transfer": bool(eval_dev_real_transfer),
    }


def _qr_cache_expected_meta(
    *,
    stage14b_sha256: str,
    eval_split: str,
    probe_fit_seed: int,
    probe_train_pairs: int,
    promo_pairs: int,
    n_boot: int,
    epochs: int,
    batch_size: int,
    lr: float,
) -> dict[str, Any]:
    return {
        "schema": "phase2_qr_baseline_cache_v1",
        "stage14b_sha256": str(stage14b_sha256),
        "eval_split": str(eval_split),
        "probe_fit_seed": int(probe_fit_seed),
        "probe_train_pairs": int(probe_train_pairs),
        "promo_pairs": int(promo_pairs),
        "n_boot": int(n_boot),
        "epochs": int(epochs),
        "batch_size": int(batch_size),
        "lr": float(lr),
    }


def _load_valid_qr_cache(
    arm_cache_dir: Path,
    eval_split: str,
    expected_qr_meta: Mapping[str, Any],
) -> dict[str, Any] | None:
    qr_path = arm_cache_dir / f"{eval_split}__qr_baseline_s{int(expected_qr_meta['probe_fit_seed'])}.json"
    if not qr_path.is_file():
        return None
    try:
        payload = json.loads(qr_path.read_text(encoding="utf-8"))
    except Exception:
        return None
    if not isinstance(payload, Mapping):
        return None
    if payload.get("meta") != dict(expected_qr_meta):
        return None
    qr_leg = payload.get("qr_baseline_legibility")
    return dict(qr_leg) if isinstance(qr_leg, Mapping) else None


def _save_valid_qr_cache(
    arm_cache_dir: Path,
    eval_split: str,
    expected_qr_meta: Mapping[str, Any],
    qr_leg: Mapping[str, Any],
) -> None:
    qr_path = arm_cache_dir / f"{eval_split}__qr_baseline_s{int(expected_qr_meta['probe_fit_seed'])}.json"
    _write_compact_arm_cache_json(
        qr_path,
        {
            "meta": dict(expected_qr_meta),
            "qr_baseline_legibility": dict(qr_leg),
        },
    )


def _load_valid_arm_cache(
    arm_cache_dir: Path,
    eval_split: str,
    arm_key: str,
    expected_meta: Mapping[str, Any],
    qr_leg: Mapping[str, Any] | None,
) -> dict[str, Any] | None:
    arm_path = arm_cache_dir / f"{eval_split}__arm_{_safe_arm_cache_key(arm_key)}.json"
    if not arm_path.is_file():
        return None
    try:
        payload = json.loads(arm_path.read_text(encoding="utf-8"))
    except Exception:
        return None
    if not isinstance(payload, Mapping):
        return None
    if payload.get("meta") != dict(expected_meta):
        return None
    res = payload.get("single_seed_result")
    if not isinstance(res, Mapping):
        return None
    res_out = dict(res)
    if res_out.get("qr_baseline_legibility") is None:
        if qr_leg is None:
            return None
        res_out["qr_baseline_legibility"] = copy.deepcopy(dict(qr_leg))
    return res_out


def _save_arm_cache_entry(
    arm_cache_dir: Path,
    eval_split: str,
    arm_key: str,
    expected_meta: Mapping[str, Any],
    s1_res: Mapping[str, Any],
    *,
    expected_qr_meta: Mapping[str, Any] | None = None,
    cb: Any = None,
) -> None:
    qr_leg = s1_res.get("qr_baseline_legibility")
    if isinstance(qr_leg, Mapping) and expected_qr_meta is not None:
        _save_valid_qr_cache(arm_cache_dir, eval_split, expected_qr_meta, qr_leg)
    res_compact = dict(s1_res)
    if expected_qr_meta is not None and isinstance(qr_leg, Mapping):
        res_compact.pop("qr_baseline_legibility", None)
    arm_path = arm_cache_dir / f"{eval_split}__arm_{_safe_arm_cache_key(arm_key)}.json"
    _write_compact_arm_cache_json(
        arm_path,
        {
            "meta": dict(expected_meta),
            "single_seed_result": res_compact,
        },
    )
    _invoke_on_arm_complete(
        cb,
        {
            "arm_name": str(arm_key),
            "eval_split": str(eval_split),
            "cache_path": str(arm_path),
        },
    )


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Phase 2 Promotion Evaluator & 2nd-Seed Verification Gate")
    ap.add_argument("--candidate-ckpt", type=str, default="", help="Path to Phase 2 candidate checkpoint (.pt)")
    ap.add_argument("--candidate-seed2-ckpt", type=str, default="", help="Optional 2nd-seed candidate checkpoint (.pt)")
    ap.add_argument(
        "--extra-candidate-ckpts",
        nargs="*",
        default=[],
        help="Optional extra Seed-1 checkpoints as arm_name=/path/to/ckpt.pt or /path/to/ckpt.pt",
    )
    ap.add_argument("--stage14b-ckpt", type=str, default="", help="Path to frozen Stage 14B QR baseline checkpoint (.pt)")
    ap.add_argument("--expected-stage14b-sha256", type=str, default="", help="Optional expected SHA-256 of Stage 14B checkpoint")
    ap.add_argument("--output-dir", "--out-dir", dest="output_dir", type=str, default="research/stage14_open_signal/results_phase2")
    ap.add_argument("--arm-cache-dir", type=str, default="", help="Optional directory for per-arm incremental eval cache")
    ap.add_argument("--eval-split", type=str, default="phase2_promotion", choices=list(PHASE2_EVAL_SPLITS))
    ap.add_argument("--report-stem", type=str, default="", help="Optional output report stem (without .json/.md)")
    ap.add_argument("--eval-dev-real-transfer", action="store_true", help="Evaluate non-leaking dev real-RF transfer stats")
    ap.add_argument("--public-cache-dir", type=str, default="", help="Optional cache dir for clean public real-RF assets")
    ap.add_argument("--device", type=str, default="")
    ap.add_argument("--probe-train-pairs", type=int, default=2048)
    ap.add_argument("--promo-pairs", type=int, default=512)
    ap.add_argument("--num-stress-pages", type=int, default=1000)
    ap.add_argument("--num-weak-cases", type=int, default=200)
    ap.add_argument("--num-c5-stress-pairs", type=int, default=32)
    ap.add_argument("--n-boot", type=int, default=20_000)
    ap.add_argument("--epochs", type=int, default=40)
    ap.add_argument("--batch-size", type=int, default=128)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--hidden-size", type=int, default=2560)
    ap.add_argument("--rho", type=float, default=DEFAULT_RHO)
    ap.add_argument("--d-rel", type=int, default=DEFAULT_D_REL)
    ap.add_argument("--encoder-mode", type=str, default="global_4layer", choices=("global_4layer", "local_only"))
    ap.add_argument("--orth-mode", type=str, default="joint", choices=("joint", "spectral_only"))
    ap.add_argument("--blocking-endpoints", nargs="*", default=list(DEFAULT_BLOCKING_ENDPOINTS))
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--dry-run", action="store_true", help="Print execution plan without writing output-dir")
    ap.add_argument("--cpu-smoke", action="store_true", help="Run fast end-to-end synthetic check at D=1024 on CPU")
    ap.add_argument("--resume", action="store_true", help="Resume from valid per-arm incremental cache entries")
    ap.add_argument("--no-eval-cache", action="store_true", help="Disable in-memory cross-arm eval cache (reference path)")
    ap.add_argument(
        "--skip-seed2",
        action="store_true",
        help="Run non-promotional single-seed screen only when --candidate-seed2-ckpt is omitted; never promotes to Phase 3",
    )
    return ap


def main(
    argv: Sequence[str] | None = None,
    *,
    on_arm_complete: Callable[[Mapping[str, Any]], None] | None = None,
) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    rr = Path(args.repo_root).resolve()
    out_p = Path(args.output_dir)
    if not out_p.is_absolute():
        out_p = rr / out_p

    eval_split = str(args.eval_split)
    raw_stem = str(args.report_stem).strip()
    report_stem = _validate_report_stem(raw_stem) if raw_stem else default_report_stem_for_split(eval_split)
    extra_specs = [_parse_extra_candidate_ckpt_spec(s) for s in (args.extra_candidate_ckpts or [])]

    if args.dry_run:
        plan = {
            "schema": "phase2_eval_dry_run_v1",
            "candidate_ckpt_set": bool(str(args.candidate_ckpt).strip()),
            "candidate_seed2_ckpt_set": bool(str(args.candidate_seed2_ckpt).strip()),
            "extra_candidate_ckpts_count": len(extra_specs),
            "skip_seed2": bool(args.skip_seed2),
            "resume": bool(args.resume),
            "use_eval_cache": not bool(args.no_eval_cache),
            "stage14b_ckpt_set": bool(str(args.stage14b_ckpt).strip()),
            "eval_split": eval_split,
            "report_stem": report_stem,
            "eval_dev_real_transfer": bool(args.eval_dev_real_transfer),
            "public_cache_dir_set": bool(str(args.public_cache_dir).strip()),
            "device": str(args.device).strip() or ("cuda" if torch.cuda.is_available() else "cpu"),
            "probe_train_pairs": int(args.probe_train_pairs),
            "promo_pairs": int(args.promo_pairs),
            "n_boot": int(args.n_boot),
            "epochs": int(args.epochs),
            "batch_size": int(args.batch_size),
            "lr": float(args.lr),
            "rho": float(args.rho),
            "d_rel": int(args.d_rel),
            "encoder_mode": str(args.encoder_mode),
            "orth_mode": str(args.orth_mode),
            "blocking_endpoints": list(args.blocking_endpoints),
            "phase2_splits": list(PHASE2_SPLIT_NAMESPACES.keys()),
            "external_readers_ship_with_candidate": False,
            "out_dir_rel": repo_rel_posix(out_p, rr),
        }
        print(_sanitize_text_full(json.dumps(plan, indent=2)), flush=True)
        return 0

    t_start = time.perf_counter()
    is_smoke = bool(args.cpu_smoke)
    cand1_str = str(args.candidate_ckpt).strip()
    cand2_str = str(args.candidate_seed2_ckpt).strip()
    skip_seed2 = bool(args.skip_seed2)
    resume_flag = bool(args.resume)
    use_eval_cache = not bool(args.no_eval_cache)
    arm_cb = on_arm_complete if on_arm_complete is not None else globals().get("on_arm_complete")

    if cand2_str and not cand1_str:
        raise ValueError("--candidate-seed2-ckpt requires --candidate-ckpt")
    if cand1_str and (not is_smoke) and (not cand2_str) and (not skip_seed2):
        raise ValueError(
            "--candidate-seed2-ckpt is required when --candidate-ckpt is passed in live evaluation "
            "(pass --cpu-smoke for smoke fallback or --skip-seed2 for non-promotional single-seed screening)."
        )
    if cand2_str and not Path(cand2_str).is_file():
        raise FileNotFoundError(f"Phase 2 seed-2 candidate checkpoint not found: {Path(cand2_str).name}")
    for _, ex_path in extra_specs:
        if not Path(ex_path).is_file():
            raise FileNotFoundError(f"Extra Phase 2 candidate checkpoint not found: {Path(ex_path).name}")

    hidden_size = 1024 if (is_smoke and int(args.hidden_size) == 2560 and not cand1_str) else int(args.hidden_size)
    probe_train_pairs = min(int(args.probe_train_pairs), 16) if is_smoke else int(args.probe_train_pairs)
    promo_pairs = min(int(args.promo_pairs), 16) if is_smoke else int(args.promo_pairs)
    num_stress_pages = min(int(args.num_stress_pages), 16) if is_smoke else int(args.num_stress_pages)
    num_weak_cases = min(int(args.num_weak_cases), 8) if is_smoke else int(args.num_weak_cases)
    num_c5_stress_pairs = min(int(args.num_c5_stress_pairs), 4) if is_smoke else int(args.num_c5_stress_pairs)
    n_boot = min(int(args.n_boot), 200) if is_smoke else int(args.n_boot)
    epochs = min(int(args.epochs), 2) if is_smoke else int(args.epochs)
    batch_size = min(int(args.batch_size), 32) if is_smoke else int(args.batch_size)
    device = str(args.device).strip() or ("cpu" if is_smoke else ("cuda" if torch.cuda.is_available() else "cpu"))

    raw_cache_dir = str(args.arm_cache_dir).strip()
    if raw_cache_dir:
        arm_cache_p = Path(raw_cache_dir)
        if not arm_cache_p.is_absolute():
            arm_cache_p = rr / arm_cache_p
    else:
        arm_cache_p = out_p / "_tmp_phase2_eval_cache"

    evaluated_ckpt_sha256s: dict[str, str] = {}
    s14b_str = str(args.stage14b_ckpt).strip()
    if s14b_str and Path(s14b_str).is_file():
        evaluated_ckpt_sha256s["__stage14b__"] = _sha256_file(s14b_str)

    ckpt_meta: dict[str, Any] | None = None
    if cand1_str:
        cand_fe, qr_fe, ckpt_meta = load_phase2_candidate_checkpoint(
            cand1_str,
            stage14b_ckpt=(s14b_str or None),
            expected_stage14b_sha256=(str(args.expected_stage14b_sha256).strip() or None),
            device=device,
        )
        arm_name = str(ckpt_meta.get("arm_name") or ckpt_meta.get("encoder_mode") or Path(cand1_str).stem)
        evaluated_ckpt_sha256s[arm_name] = _sha256_file(cand1_str)
    else:
        qr_fe = ReversibleIQFrontend(
            hidden_size=hidden_size,
            beta_init=0.655775,
            learn_beta=True,
            ablation_mode="full",
            seed=14001,
        ).to(device)
        qr_fe.eval()
        for p in qr_fe.parameters():
            p.requires_grad_(False)
        rel_enc = ComplexRelationalEncoder(
            d_rel=int(args.d_rel),
            encoder_mode=str(args.encoder_mode),  # type: ignore[arg-type]
            seed=24101,
        ).to(device)
        cand_fe = Phase2ProtectedRelationalFrontend(
            clone_frontend_ablation_modes(qr_fe, device=device)["full"],
            relational_encoder=rel_enc,
            rho=float(args.rho),
            d_rel=int(args.d_rel),
            orth_mode=str(args.orth_mode),  # type: ignore[arg-type]
            lane_mode="relational",
        ).to(device)
        cand_fe.eval()
        for p in cand_fe.parameters():
            p.requires_grad_(False)
        arm_name = str(args.encoder_mode)

    if cand2_str:
        evaluated_ckpt_sha256s[f"{arm_name}__seed2"] = _sha256_file(cand2_str)

    cand_enc_mode, cand_obj_mode, cand_data_regime = _infer_arm_meta_from_ckpt(
        arm_name, ckpt_meta, str(args.encoder_mode)
    )

    loaded_extra: list[tuple[str, Phase2ProtectedRelationalFrontend, ReversibleIQFrontend, dict[str, Any]]] = []
    seen_arms: set[str] = {arm_name}
    for explicit_arm, ex_path in extra_specs:
        ex_fe, ex_qr, ex_meta = load_phase2_candidate_checkpoint(
            ex_path,
            stage14b_ckpt=(s14b_str or None),
            expected_stage14b_sha256=(str(args.expected_stage14b_sha256).strip() or None),
            device=device,
        )
        ex_name = explicit_arm or str(ex_meta.get("arm_name") or Path(ex_path).stem)
        if ex_name in seen_arms:
            raise ValueError(f"Duplicate candidate arm name {ex_name!r} in --extra-candidate-ckpts")
        seen_arms.add(ex_name)
        evaluated_ckpt_sha256s[ex_name] = _sha256_file(ex_path)
        loaded_extra.append((ex_name, ex_fe, ex_qr, ex_meta))

    stage14b_sha_for_cache = evaluated_ckpt_sha256s.get("__stage14b__", "") or _module_state_sha256(qr_fe)
    qr_cache_meta_s1 = _qr_cache_expected_meta(
        stage14b_sha256=stage14b_sha_for_cache,
        eval_split=eval_split,
        probe_fit_seed=PHASE2_PROBE_FIT_SEED,
        probe_train_pairs=probe_train_pairs,
        promo_pairs=promo_pairs,
        n_boot=n_boot,
        epochs=epochs,
        batch_size=batch_size,
        lr=float(args.lr),
    )

    eval_cache = _Phase2EvalCache() if use_eval_cache else None
    shared_qr_leg: dict[str, Any] | None = (
        _load_valid_qr_cache(arm_cache_p, eval_split, qr_cache_meta_s1) if resume_flag else None
    )

    def _expected_meta_for_arm(
        this_arm: str,
        this_fe: Phase2ProtectedRelationalFrontend | ReversibleIQFrontend,
        this_qr: ReversibleIQFrontend,
        *,
        fit_seed: int,
        ckpt_sha_override: str | None = None,
    ) -> dict[str, Any]:
        c_sha = ckpt_sha_override or evaluated_ckpt_sha256s.get(this_arm) or _module_state_sha256(this_fe)
        s14_sha = evaluated_ckpt_sha256s.get("__stage14b__") or _module_state_sha256(this_qr)
        return _arm_cache_expected_meta(
            arm_key=this_arm,
            ckpt_sha256=c_sha,
            stage14b_sha256=s14_sha,
            eval_split=eval_split,
            probe_fit_seed=fit_seed,
            probe_train_pairs=probe_train_pairs,
            promo_pairs=promo_pairs,
            num_stress_pages=num_stress_pages,
            num_weak_cases=num_weak_cases,
            num_c5_stress_pairs=num_c5_stress_pairs,
            n_boot=n_boot,
            epochs=epochs,
            batch_size=batch_size,
            lr=float(args.lr),
            blocking_endpoints=args.blocking_endpoints,
            eval_ablation_controls=True,
            eval_nuisance_lanes=bool(isinstance(this_fe, Phase2ProtectedRelationalFrontend) and float(this_fe.rho) > 0.0),
            eval_dev_real_transfer=bool(args.eval_dev_real_transfer),
        )

    prim_cache_meta = _expected_meta_for_arm(arm_name, cand_fe, qr_fe, fit_seed=PHASE2_PROBE_FIT_SEED)
    s1_res_cached = (
        _load_valid_arm_cache(arm_cache_p, eval_split, arm_name, prim_cache_meta, shared_qr_leg)
        if resume_flag
        else None
    )
    extra_cache_metas: dict[str, dict[str, Any]] = {}
    extra_cached_results: dict[str, dict[str, Any] | None] = {}
    for ex_name, ex_fe, ex_qr, _ex_meta in loaded_extra:
        em = _expected_meta_for_arm(ex_name, ex_fe, ex_qr, fit_seed=PHASE2_PROBE_FIT_SEED)
        extra_cache_metas[ex_name] = em
        extra_cached_results[ex_name] = (
            _load_valid_arm_cache(arm_cache_p, eval_split, ex_name, em, shared_qr_leg)
            if resume_flag
            else None
        )

    need_any_s1_eval = (s1_res_cached is None) or any(v is None for v in extra_cached_results.values())

    # Build shared endpoint suites once when evaluating multiple candidates on the same (train_split, eval_split)
    shared_suites_cache: dict[tuple[str, str], Phase1EndpointSuite] | None = None
    if loaded_extra and need_any_s1_eval:
        shared_suites_cache = {}
        fe_pow_chk = clone_phase2_ablation_modes(cand_fe, device=device)["power_only"]
        fe_meta_chk = clone_phase2_ablation_modes(cand_fe, device=device)["meta_only"]
        for sp_name, npairs in (("phase2_probe_train", probe_train_pairs), (eval_split, promo_pairs)):
            for ep in PHASE1_ENDPOINTS:
                shared_suites_cache[(sp_name, ep)] = generate_phase2_endpoint_suite(
                    ep,
                    split=sp_name,
                    num_pairs=npairs,
                    fe_power_check=fe_pow_chk if ep == "continuous_c5_phase" else None,
                    fe_meta_check=fe_meta_chk if ep == "onset_and_offset" else None,
                )

    if s1_res_cached is not None:
        s1_res = s1_res_cached
    else:
        s1_res = evaluate_phase2_single_seed_promotion(
            cand_fe,
            qr_fe,
            blocking_endpoints=args.blocking_endpoints,
            train_split="phase2_probe_train",
            eval_split=eval_split,
            num_train_pairs=probe_train_pairs,
            num_promo_pairs=promo_pairs,
            num_stress_pages=num_stress_pages,
            num_weak_cases=num_weak_cases,
            num_c5_stress_pairs=num_c5_stress_pairs,
            probe_fit_seed=PHASE2_PROBE_FIT_SEED,
            epochs=epochs,
            batch_size=batch_size,
            lr=float(args.lr),
            n_boot=n_boot,
            device=device,
            suites_cache=shared_suites_cache,
            precomputed_qr_legibility=shared_qr_leg,
            eval_cache=eval_cache,
            use_eval_cache=use_eval_cache,
        )
        _save_arm_cache_entry(
            arm_cache_p,
            eval_split,
            arm_name,
            prim_cache_meta,
            s1_res,
            expected_qr_meta=qr_cache_meta_s1,
            cb=arm_cb,
        )
    if shared_qr_leg is None and isinstance(s1_res.get("qr_baseline_legibility"), Mapping):
        shared_qr_leg = dict(s1_res["qr_baseline_legibility"])

    ablation_candidates: dict[str, dict[str, Any]] = {
        arm_name: {
            "encoder_mode": cand_enc_mode,
            "objective_mode": cand_obj_mode,
            "data_regime": cand_data_regime,
            "ckpt_meta": ckpt_meta,
            "frontend_ref": cand_fe,
            "qr_ref": qr_fe,
            "single_seed_result": s1_res,
        }
    }
    for ex_name, ex_fe, ex_qr, ex_meta in loaded_extra:
        ex_enc_mode, ex_obj_mode, ex_data_regime = _infer_arm_meta_from_ckpt(
            ex_name, ex_meta, str(args.encoder_mode)
        )
        ex_s1_cached = extra_cached_results.get(ex_name)
        if ex_s1_cached is not None:
            ex_s1_res = ex_s1_cached
        else:
            can_share_qr = (
                shared_qr_leg is not None
                and (not cand1_str or ex_qr is qr_fe or bool(str(args.stage14b_ckpt).strip()))
            )
            ex_s1_res = evaluate_phase2_single_seed_promotion(
                ex_fe,
                ex_qr,
                blocking_endpoints=args.blocking_endpoints,
                train_split="phase2_probe_train",
                eval_split=eval_split,
                num_train_pairs=probe_train_pairs,
                num_promo_pairs=promo_pairs,
                num_stress_pages=num_stress_pages,
                num_weak_cases=num_weak_cases,
                num_c5_stress_pairs=num_c5_stress_pairs,
                probe_fit_seed=PHASE2_PROBE_FIT_SEED,
                epochs=epochs,
                batch_size=batch_size,
                lr=float(args.lr),
                n_boot=n_boot,
                device=device,
                suites_cache=shared_suites_cache,
                precomputed_qr_legibility=shared_qr_leg if can_share_qr else None,
                eval_cache=eval_cache,
                use_eval_cache=use_eval_cache,
            )
            _save_arm_cache_entry(
                arm_cache_p,
                eval_split,
                ex_name,
                extra_cache_metas[ex_name],
                ex_s1_res,
                expected_qr_meta=qr_cache_meta_s1 if can_share_qr else None,
                cb=arm_cb,
            )
            if shared_qr_leg is None and isinstance(ex_s1_res.get("qr_baseline_legibility"), Mapping):
                shared_qr_leg = dict(ex_s1_res["qr_baseline_legibility"])
        ablation_candidates[ex_name] = {
            "encoder_mode": ex_enc_mode,
            "objective_mode": ex_obj_mode,
            "data_regime": ex_data_regime,
            "ckpt_meta": ex_meta,
            "frontend_ref": ex_fe,
            "qr_ref": ex_qr,
            "single_seed_result": ex_s1_res,
        }

    dev_transfer_res: dict[str, Any] | None = None
    if bool(args.eval_dev_real_transfer):
        dev_transfer_res = evaluate_dev_real_rf_transfer(
            cand_fe,
            qr_fe,
            public_cache_dir=str(args.public_cache_dir).strip() or None,
            allow_remote_fetch=(not is_smoke),
            batch_size=min(16, batch_size),
        )

    if skip_seed2 and not cand2_str:
        csi_obj = TypedCSIProbeSpec()
        out_p.mkdir(parents=True, exist_ok=True)
        json_name, md_name, pp_name = _report_filenames(report_stem)

        ablation_meta: dict[str, dict[str, Any]] = {}
        ablation_results: dict[str, Mapping[str, Any]] = {}
        for a_name, a_entry in ablation_candidates.items():
            a_res = _unwrap_seed_result(a_entry)
            a_meta = _infer_arm_simplicity_meta(a_name, a_entry)
            ablation_meta[a_name] = {**a_meta, "single_seed_passed": bool(a_res.get("single_seed_passed", False))}
            ablation_results[a_name] = a_res

        _, seed1_rec_arm, _, seed1_inc_checks, _ = _compute_seed1_selection_chain(
            ablation_meta,
            ablation_results,
            blocking_endpoints=args.blocking_endpoints,
            n_boot=n_boot,
        )

        raw_report: dict[str, Any] = {
            "schema": "phase2_promotion_report_v1",
            "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
            "eval_split": eval_split,
            "report_stem": report_stem,
            "primary_arm": arm_name,
            "evaluated_ckpt_sha256s": dict(evaluated_ckpt_sha256s),
            "verdict": VERDICT_SINGLE_SEED_SCREEN_ONLY,
            "reason": "Seed-2 verification skipped via --skip-seed2; non-promotional single-seed screen only.",
            "selected_arm": None,
            "seed1_recommended_arm": seed1_rec_arm,
            "demoted_to_simpler": False,
            "seed2_skipped": True,
            "external_readers_ship_with_candidate": False,
            "blocking_endpoints": list(args.blocking_endpoints),
            "ablation_summary": ablation_meta,
            "arm_results": {k: _compact_arm_summary_for_report(v) for k, v in ablation_results.items()},
            "seed1_increment_checks": seed1_inc_checks,
            "seed2_increment_checks": {},
            "seed1_selected_result": _strip_per_pair_records_from_summary(dict(s1_res)),
            "seed2_selected_result": None,
            "csi_hook": csi_obj.to_report_dict(),
            "out_dir_rel": repo_rel_posix(out_p, rr),
        }
        if dev_transfer_res is not None:
            raw_report["dev_real_transfer"] = dev_transfer_res

        per_pair_payload: dict[str, Any] = {
            "schema": "phase2_per_pair_records_v1",
            "eval_split": eval_split,
            "verdict": VERDICT_SINGLE_SEED_SCREEN_ONLY,
            "selected_arm": None,
            "seed1": s1_res.get("per_pair_records", {}),
            "seed2": {},
        }
        pp_path = out_p / pp_name
        pp_bytes = _write_compact_per_pair_json(pp_path, per_pair_payload)
        if pp_bytes > MAX_PER_PAIR_JSON_BYTES:
            raise RuntimeError(f"{pp_name} exceeded {MAX_PER_PAIR_JSON_BYTES} bytes: {pp_bytes}")
        raw_report["per_pair_records_file"] = pp_name
        raw_report["per_pair_records_bytes"] = pp_bytes
        write_phase1_sanitized_json(out_p / json_name, raw_report)
        (out_p / md_name).write_text(
            _sanitize_text_full(format_phase2_promotion_markdown(raw_report)),
            encoding="utf-8",
        )
        final_report = _sanitize_obj(raw_report)
    else:

        def _seed2_fn(sel_arm: str, entry: Mapping[str, Any]) -> Mapping[str, Any]:
            s2_ckpt_sha_override: str | None = None
            if cand2_str:
                if sel_arm == arm_name:
                    cand2_fe, qr2_fe, _ = load_phase2_candidate_checkpoint(
                        cand2_str,
                        stage14b_ckpt=(str(args.stage14b_ckpt).strip() or None),
                        expected_stage14b_sha256=(str(args.expected_stage14b_sha256).strip() or None),
                        device=device,
                    )
                    s2_ckpt_sha_override = evaluated_ckpt_sha256s.get(f"{arm_name}__seed2")
                else:
                    sel_meta = entry.get("ckpt_meta") if isinstance(entry.get("ckpt_meta"), Mapping) else {}
                    is_zero_train_ctrl = (
                        float(sel_meta.get("rho", 1.0)) == 0.0
                        or str(sel_meta.get("lane_mode", "relational")) != "relational"
                    )
                    if is_zero_train_ctrl and isinstance(entry.get("frontend_ref"), Phase2ProtectedRelationalFrontend):
                        cand2_fe = entry["frontend_ref"]
                        qr2_fe = entry["qr_ref"]
                        s2_ckpt_sha_override = evaluated_ckpt_sha256s.get(sel_arm)
                    else:
                        return {
                            "schema": "phase2_single_seed_promotion_v1",
                            "single_seed_passed": False,
                            "seed2_evaluated": False,
                            "eval_split": eval_split,
                            "reason": f"No Seed-2 checkpoint supplied for extra arm {sel_arm!r}",
                            "endpoints": {},
                        }
            else:
                sel_meta = entry.get("ckpt_meta") if isinstance(entry.get("ckpt_meta"), Mapping) else ckpt_meta
                s2_d_rel = int(sel_meta["d_rel"]) if sel_meta is not None else int(args.d_rel)
                s2_enc_mode = str(sel_meta["encoder_mode"]) if sel_meta is not None else str(entry.get("encoder_mode", args.encoder_mode))
                s2_rho = float(sel_meta["rho"]) if sel_meta is not None else float(args.rho)
                s2_orth_mode = str(sel_meta["orth_mode"]) if sel_meta is not None else str(args.orth_mode)
                s2_c_complex = int(sel_meta.get("c_complex", DEFAULT_C_COMPLEX)) if sel_meta is not None else DEFAULT_C_COMPLEX
                s2_c_real = int(sel_meta.get("c_real", DEFAULT_C_REAL)) if sel_meta is not None else DEFAULT_C_REAL
                s2_num_heads = int(sel_meta.get("num_heads", DEFAULT_NUM_HEADS)) if sel_meta is not None else DEFAULT_NUM_HEADS
                s2_r_loc = int(sel_meta.get("r_loc", DEFAULT_R_LOC)) if sel_meta is not None else DEFAULT_R_LOC
                rel2 = ComplexRelationalEncoder(
                    d_rel=s2_d_rel,
                    c_complex=s2_c_complex,
                    c_real=s2_c_real,
                    num_heads=s2_num_heads,
                    r_loc=s2_r_loc,
                    encoder_mode=s2_enc_mode,  # type: ignore[arg-type]
                    seed=24202,
                ).to(device)
                cand2_fe = Phase2ProtectedRelationalFrontend(
                    clone_frontend_ablation_modes(qr_fe, device=device)["full"],
                    relational_encoder=rel2,
                    rho=s2_rho,
                    d_rel=s2_d_rel,
                    orth_mode=s2_orth_mode,  # type: ignore[arg-type]
                    lane_mode="relational",
                ).to(device)
                cand2_fe.eval()
                for p in cand2_fe.parameters():
                    p.requires_grad_(False)
                qr2_fe = qr_fe

            s2_arm_key = f"{sel_arm}__seed2"
            s2_cache_meta = _expected_meta_for_arm(
                s2_arm_key,
                cand2_fe,
                qr2_fe,
                fit_seed=PHASE2_PROBE_FIT_SEED_2,
                ckpt_sha_override=s2_ckpt_sha_override,
            )
            qr_cache_meta_s2 = _qr_cache_expected_meta(
                stage14b_sha256=s2_cache_meta["stage14b_sha256"],
                eval_split=eval_split,
                probe_fit_seed=PHASE2_PROBE_FIT_SEED_2,
                probe_train_pairs=probe_train_pairs,
                promo_pairs=promo_pairs,
                n_boot=n_boot,
                epochs=epochs,
                batch_size=batch_size,
                lr=float(args.lr),
            )
            if resume_flag:
                s2_qr_cached = _load_valid_qr_cache(arm_cache_p, eval_split, qr_cache_meta_s2)
                s2_cached = _load_valid_arm_cache(arm_cache_p, eval_split, s2_arm_key, s2_cache_meta, s2_qr_cached)
                if s2_cached is not None:
                    return s2_cached

            s2_res = evaluate_phase2_single_seed_promotion(
                cand2_fe,
                qr2_fe,
                blocking_endpoints=args.blocking_endpoints,
                train_split="phase2_probe_train",
                eval_split=eval_split,
                num_train_pairs=probe_train_pairs,
                num_promo_pairs=promo_pairs,
                num_stress_pages=num_stress_pages,
                num_weak_cases=num_weak_cases,
                num_c5_stress_pairs=num_c5_stress_pairs,
                probe_fit_seed=PHASE2_PROBE_FIT_SEED_2,
                epochs=epochs,
                batch_size=batch_size,
                lr=float(args.lr),
                n_boot=n_boot,
                device=device,
                suites_cache=shared_suites_cache,
                eval_cache=eval_cache,
                use_eval_cache=use_eval_cache,
            )
            _save_arm_cache_entry(
                arm_cache_p,
                eval_split,
                s2_arm_key,
                s2_cache_meta,
                s2_res,
                expected_qr_meta=qr_cache_meta_s2,
                cb=arm_cb,
            )
            return s2_res

        extra_fields: dict[str, Any] = {
            "primary_arm": arm_name,
            "evaluated_ckpt_sha256s": dict(evaluated_ckpt_sha256s),
        }
        if dev_transfer_res is not None:
            extra_fields["dev_real_transfer"] = dev_transfer_res
        final_report = select_phase2_winner_and_verify_seed2(
            ablation_candidates,
            _seed2_fn,
            blocking_endpoints=args.blocking_endpoints,
            n_boot=n_boot,
            out_dir=out_p,
            repo_root=rr,
            report_stem=report_stem,
            eval_split=eval_split,
            extra_report_fields=extra_fields,
        )
    wall_s = round(time.perf_counter() - t_start, 3)
    print(
        f"[PHASE2-EVAL] split={eval_split} stem={report_stem} verdict={final_report['verdict']} "
        f"selected_arm={final_report['selected_arm']} wall_time_s={wall_s} out_dir={final_report.get('out_dir_rel', '')}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
