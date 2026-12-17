"""Phase 1 Option A: Calibrated Shallow-Probe & Fresh Held-Out Diagnostic Suite.

Preserves ``phase1_legibility_probe.py`` (51bf031b) and ``results_phase1/`` (55c63135)
100% unmodified while executing Astra's Option A controlled experiment:
  1. Strictly disjoint Option A split namespaces (``opt_a_train``, ``opt_a_calib``,
     ``opt_a_eval``, ``opt_a_heldout_tpl``) with seed bases ``1_341_000..1_641_000``,
     unique ``fs_pool`` / ``fc_pool`` / ``pg_prefix`` / ``pid_prefix``, and 14-split
     zero-leakage verification across all 8 atomic + 2 Phase 1 + 4 Option A splits.
  2. Structurally distinct ``opt_a_heldout_tpl`` template family (order-reversed &
     tapered amplitude bursts, unseen ``n_val`` + Tukey-tapered frequency tones, wider
     tapered timing bursts with BF16 ``meta_only`` equalization, asymmetric unequal-width
     & reversed-order C5 pulses with ``gap >= 1536``).
  3. ``CalibratedPhase1ShallowProbe`` adding a non-trainable ``coord_scale`` buffer
     (exact ``232,129`` / ``232,258`` trainable params at ``D=2560``, ``<= 250_000``;
     ``alpha=1.0`` bitwise ``torch.equal`` to ``Phase1ShallowProbe``) plus
     ``forward_with_diagnostics`` exposing pre-LN / post-LN / pooled tensors.
  4. Label-free train-only centered RMS calibration ``compute_train_only_coord_scale``
     over valid tokens ``vm`` excluding ``tok_proj.bias``, serializing ``alpha``,
     ``S_t``, ``S_c``, ``alpha_min``, ``alpha_max``, ``alpha_clipped``, ``eps``, and
     ``calib_split_id``.
  5. Matched head-to-head training (identical initial ``state_dict``,
     ``OPT_A_PROBE_FIT_SEED``, minibatch order, ``AdamW(lr=1e-3, wd=1e-2)``,
     ``CosineAnnealingLR``, ``40`` epochs, ``batch_size=128``, ``clip_grad_norm_(1.0)``,
     TF32 disabled) with single-pass frozen token caching for fast L4 execution.
  6. Full diagnostics: P0 checks, compact per-pair records (``<= 4 MiB``),
     ``shuffled_coords`` / ``token_only`` / ``coords_only`` / ``constant_summary``
     controls, LayerNorm pre/post centered RMS & twin separation, grad norms, FP32 vs BF16
     degradation, paired bootstrap (``n_boot=20000``) + Hoeffding LCB90 over
     ``power_only``/``swap``/``metadata_only``/``legacy_shallow``, ``open_signed_frequency``
     ``sign_only`` + same-frozen-``fe_full`` views (``full``, ``erase_raw_only``,
     ``erase_coherence_only``, ``power_only``) acute & retrained + ``signed_band_center``
     & ``neighbor_band_interp`` + binned residuals, ``onset_and_offset`` independent
     MAE/median/SD/spread, ``continuous_c5_phase`` wrapped error + pre-LN ``W_t(x0-x1)``
     norm + directed complex-edge reference, ``no_constant_pair_output``, and fail-closed
     assertions.
"""
from __future__ import annotations

import argparse
import copy
import datetime as dt
import gc
import json
import math
import time
from dataclasses import replace
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .analytic_sim import _hann_pulse
from .atomic_suite import (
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
    SPEC_FREQ_BANDS,
    SPEC_TIME_REGIONS,
    TOTAL_PAGE_TOKENS,
    _as_complex_page_tensor,
    build_metadata_features,
    build_spectral_coherence_features,
)
from .phase1_legibility_probe import (
    PHASE1_COORD_DIM,
    PHASE1_ENDPOINTS,
    PHASE1_MAX_READER_PARAMS,
    PHASE1_NUM_HEADS,
    PHASE1_NUM_POOL_QUERIES,
    PHASE1_PROBE_WIDTH,
    PHASE1_SPLIT_NAMESPACES,
    Phase1EndpointSuite,
    Phase1Example,
    Phase1LinearProbe,
    Phase1ShallowProbe,
    Phase1TwinPair,
    TypedCSIProbeSpec,
    _build_targets_tensor,
    _compute_probe_loss,
    _decode_probe_predictions,
    _encode_meta_only_batch,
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
    dsp_estimate_example,
    evaluate_dsp_references_for_suite,
    load_phase1_frontend_checkpoint,
    run_phase1_p0_stress_checks,
    score_endpoint_prediction,
    wilson_ci,
    wrap_pi,
    write_phase1_sanitized_json,
)
from .public_datasets import assert_allowlist_clean

# ---------------------------------------------------------------------------
# Option A Disjoint Namespaces, Constants & Seeds
# ---------------------------------------------------------------------------

OPT_A_TRAIN_SEED_BASE: int = 1_341_000
OPT_A_CALIB_SEED_BASE: int = 1_441_000
OPT_A_EVAL_SEED_BASE: int = 1_541_000
OPT_A_HELDOUT_TPL_SEED_BASE: int = 1_641_000

OPT_A_PROBE_FIT_SEED: int = 1_341_900
OPT_A_SWAP_SEED: int = 1_541_999
OPT_A_BOOTSTRAP_SEED: int = 1_542_000
OPT_A_COORD_SHUFFLE_SEED: int = 1_543_000

OPT_A_CALIB_EPS: float = 1e-8
OPT_A_ALPHA_MIN: float = 1e-3
OPT_A_ALPHA_MAX: float = 10.0

MAX_PER_PAIR_JSON_BYTES: int = 4 * 1024 * 1024

OPT_A_SPLIT_NAMESPACES: dict[str, dict[str, Any]] = {
    "opt_a_train": {
        "seed_base": OPT_A_TRAIN_SEED_BASE,
        "pg_prefix": "syn_opt_a_train",
        "pid_prefix": "opt_a_train_pair",
        "fs_pool": (88_000.0, 340_000.0, 1_300_000.0, 4_200_000.0),
        "fc_pool": (141_500_000.0, 418_500_000.0, 884_200_000.0, 2_418_500_000.0),
        "default_pairs_per_endpoint": 2048,
    },
    "opt_a_calib": {
        "seed_base": OPT_A_CALIB_SEED_BASE,
        "pg_prefix": "syn_opt_a_calib",
        "pid_prefix": "opt_a_calib_pair",
        "fs_pool": (104_000.0, 380_000.0, 1_450_000.0, 4_600_000.0),
        "fc_pool": (153_200_000.0, 439_100_000.0, 910_800_000.0, 2_444_000_000.0),
        "default_pairs_per_endpoint": 512,
    },
    "opt_a_eval": {
        "seed_base": OPT_A_EVAL_SEED_BASE,
        "pg_prefix": "syn_opt_a_eval",
        "pid_prefix": "opt_a_eval_pair",
        "fs_pool": (132_000.0, 520_000.0, 1_900_000.0, 5_800_000.0),
        "fc_pool": (198_400_000.0, 482_600_000.0, 978_500_000.0, 2_542_000_000.0),
        "default_pairs_per_endpoint": 512,
    },
    "opt_a_heldout_tpl": {
        "seed_base": OPT_A_HELDOUT_TPL_SEED_BASE,
        "pg_prefix": "syn_opt_a_htpl",
        "pid_prefix": "opt_a_htpl_pair",
        "fs_pool": (144_000.0, 560_000.0, 2_100_000.0, 6_400_000.0),
        "fc_pool": (205_900_000.0, 491_300_000.0, 991_700_000.0, 2_565_000_000.0),
        "default_pairs_per_endpoint": 512,
    },
}

OPT_A_FROZEN_VIEWS: tuple[str, ...] = (
    "full",
    "erase_raw_only",
    "erase_coherence_only",
    "power_only",
    "metadata_only",
)


# ---------------------------------------------------------------------------
# Disjoint Templates, Generators & 14-Split Zero-Leakage Audit
# ---------------------------------------------------------------------------


def _build_opt_a_amp_templates(split: str) -> list[tuple[int, int, int, int]]:
    """Return 8 (on_a, off_a, on_b, off_b) templates per Option A split.

    ``opt_a_heldout_tpl`` uses structurally reversed-order templates
    (``on_b < off_b < on_a < off_a``) with unseen durations.
    """
    if split in ("opt_a_train", "opt_a_calib"):
        return [
            (192, 192 + 704, 3968, 3968 + 704),
            (320, 320 + 832, 4160, 4160 + 832),
            (448, 448 + 960, 4352, 4352 + 960),
            (704, 704 + 1088, 4544, 4544 + 1088),
            (960, 960 + 1216, 4736, 4736 + 1216),
            (1216, 1216 + 1344, 4928, 4928 + 1344),
            (1344, 1344 + 832, 5184, 5184 + 960),
            (1600, 1600 + 960, 5376, 5376 + 832),
        ]
    if split == "opt_a_eval":
        return [
            (160, 160 + 1472, 4672, 4672 + 1472),
            (288, 288 + 1600, 4800, 4800 + 1600),
            (416, 416 + 1728, 4992, 4992 + 1728),
            (544, 544 + 1856, 5248, 5248 + 1856),
            (672, 672 + 1984, 5440, 5440 + 1984),
            (800, 800 + 2112, 5568, 5568 + 2112),
            (928, 928 + 1600, 5824, 5824 + 1856),
            (1088, 1088 + 1728, 5952, 5952 + 1600),
        ]
    if split == "opt_a_heldout_tpl":
        # Structurally distinct reversed-order templates: burst B precedes burst A!
        return [
            (4224, 4224 + 512, 192, 192 + 512),
            (4480, 4480 + 896, 384, 384 + 896),
            (4736, 4736 + 1280, 576, 576 + 1280),
            (4992, 4992 + 1792, 768, 768 + 1792),
            (5248, 5248 + 512, 960, 960 + 896),
            (5504, 5504 + 896, 1152, 1152 + 1280),
            (5760, 5760 + 1280, 1408, 1408 + 1792),
            (5952, 5952 + 1792, 1600, 1600 + 512),
        ]
    raise ValueError(f"Unknown Option A split: {split!r}")


def _build_opt_a_c5_templates(split: str) -> list[tuple[int, int, int, int]]:
    """Return 8 (on_1, off_1, on_2, off_2) templates per Option A split with gap >= 1536 (eval/heldout) or >= 1024 (train/calib).

    ``opt_a_heldout_tpl`` uses asymmetric unequal pulse widths and reversed temporal order
    (``on_2 < off_2 < on_1 < off_1``) with ``gap >= 1536``.
    """
    if split in ("opt_a_train", "opt_a_calib"):
        return [
            (192, 192 + 768, 192 + 768 + 1152, 192 + 768 + 1152 + 768),
            (320, 320 + 1024, 320 + 1024 + 1408, 320 + 1024 + 1408 + 768),
            (448, 448 + 768, 448 + 768 + 1664, 448 + 768 + 1664 + 1024),
            (704, 704 + 1024, 704 + 1024 + 1920, 704 + 1024 + 1920 + 1024),
            (960, 960 + 768, 960 + 768 + 2176, 960 + 768 + 2176 + 768),
            (1216, 1216 + 1024, 1216 + 1024 + 1536, 1216 + 1024 + 1536 + 1024),
            (1472, 1472 + 768, 1472 + 768 + 2432, 1472 + 768 + 2432 + 1024),
            (1728, 1728 + 1024, 1728 + 1024 + 2048, 1728 + 1024 + 2048 + 768),
        ]
    if split == "opt_a_eval":
        return [
            (160, 160 + 1152, 160 + 1152 + 2816, 160 + 1152 + 2816 + 1152),
            (288, 288 + 1152, 288 + 1152 + 3200, 288 + 1152 + 3200 + 1408),
            (416, 416 + 1408, 416 + 1408 + 2944, 416 + 1408 + 2944 + 1152),
            (544, 544 + 1408, 544 + 1408 + 3328, 544 + 1408 + 3328 + 1408),
            (672, 672 + 1152, 672 + 1152 + 3456, 672 + 1152 + 3456 + 1152),
            (800, 800 + 1152, 800 + 1152 + 3712, 800 + 1152 + 3712 + 1408),
            (928, 928 + 1408, 928 + 1408 + 3968, 928 + 1408 + 3968 + 1152),
            (1088, 1088 + 1152, 1088 + 1152 + 4224, 1088 + 1152 + 4224 + 1408),
        ]
    if split == "opt_a_heldout_tpl":
        # Asymmetric unequal pulse widths AND reversed temporal order (pulse 2 precedes pulse 1) with gap >= 1536!
        return [
            (192 + 640 + 1536, 192 + 640 + 1536 + 1152, 192, 192 + 640),
            (320 + 896 + 1792, 320 + 896 + 1792 + 1408, 320, 320 + 896),
            (448 + 1152 + 2048, 448 + 1152 + 2048 + 640, 448, 448 + 1152),
            (576 + 1408 + 2304, 576 + 1408 + 2304 + 896, 576, 576 + 1408),
            (704 + 640 + 2560, 704 + 640 + 2560 + 1408, 704, 704 + 640),
            (832 + 896 + 2944, 832 + 896 + 2944 + 1152, 832, 832 + 896),
            (960 + 1152 + 3328, 960 + 1152 + 3328 + 896, 960, 960 + 1152),
            (1088 + 640 + 3840, 1088 + 640 + 3840 + 1280, 1088, 1088 + 640),
        ]
    raise ValueError(f"Unknown Option A split: {split!r}")


def _opt_a_n_valid_choices(split: str) -> tuple[int, ...]:
    if split in ("opt_a_train", "opt_a_calib"):
        return (1792, 3328, 4864, 6912)
    if split == "opt_a_eval":
        return (2304, 3840, 5632, 7680)
    if split == "opt_a_heldout_tpl":
        return (1536, 3072, 4608, 6656)
    raise ValueError(f"Unknown Option A split: {split!r}")


def generate_opt_a_endpoint_suite(
    endpoint: str,
    *,
    split: str,
    num_pairs: int | None = None,
    seed: int | None = None,
    fe_power_check: ReversibleIQFrontend | None = None,
    fe_meta_check: ReversibleIQFrontend | None = None,
) -> Phase1EndpointSuite:
    """Generate a strictly disjoint Option A balanced paired suite + compatible swaps."""
    if endpoint not in PHASE1_ENDPOINTS:
        raise ValueError(f"endpoint must be in {PHASE1_ENDPOINTS}, got {endpoint!r}")
    if split not in OPT_A_SPLIT_NAMESPACES:
        raise ValueError(f"split must be in {tuple(OPT_A_SPLIT_NAMESPACES.keys())}, got {split!r}")

    ns = OPT_A_SPLIT_NAMESPACES[split]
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

    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    per_stratum = n_pairs // 8
    half_stratum = per_stratum // 2

    amp_tpls = _build_opt_a_amp_templates(split)
    c5_tpls = _build_opt_a_c5_templates(split)
    n_valid_choices = _opt_a_n_valid_choices(split)
    is_train_regime = split in ("opt_a_train", "opt_a_calib")
    is_heldout_tpl = split == "opt_a_heldout_tpl"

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
                tpl_id = f"opt_a_{split}_amp_tpl_{tpl_i}"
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
                    "opt_a_amp",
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
                tpl_id = f"opt_a_{split}_freq_nv_{n_val}"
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
                    "opt_a_freq",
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
                tpl_id = f"opt_a_{split}_timing_full_8192"
                if is_train_regime:
                    dur = int(rng.integers(576, 1601))
                    on_lo = int(rng.integers(128, 2561))
                    on_hi = int(rng.integers(max(3840, on_lo + 1024), min(6145, n - dur - 64) + 1))
                    rise = int(rng.choice([0, 8, 16]))
                    f_mag = float(rng.uniform(0.05, 0.22))
                    phi0 = float(rng.uniform(-math.pi, 0.0))
                elif split == "opt_a_eval":
                    dur = int(rng.integers(1728, 2817))
                    on_lo = int(rng.integers(256, 1793))
                    on_hi = int(rng.integers(max(2816, on_lo + 1024), min(4929, n - dur - 64) + 1))
                    rise = int(rng.choice([0, 24, 32]))
                    f_mag = float(rng.uniform(0.23, 0.40))
                    phi0 = float(rng.uniform(0.0, math.pi))
                else:
                    # opt_a_heldout_tpl: wider tapered bursts (dur in [1920, 2560], rise in {48, 64, 96})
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
                    "opt_a_timing",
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
                tpl_id = f"opt_a_{split}_c5_tpl_{tpl_i}"
                w_1 = off_1 - on_1
                w_2 = off_2 - on_2
                c_1 = 0.5 * float(on_1 + off_1)
                c_2 = 0.5 * float(on_2 + off_2)
                if is_heldout_tpl:
                    # Tukey-tapered asymmetric pulses cleanly bounded within [on_i, off_i)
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
                    "opt_a_c5",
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

    # Batched BF16 equality checks
    if endpoint == "onset_and_offset" and fe_meta_check is not None:
        with torch.no_grad():
            for st in range(0, len(pairs), 128):
                en = min(st + 128, len(pairs))
                bx0 = np.stack([pairs[j].member_0.waveform for j in range(st, en)], axis=0)
                bx1 = np.stack([pairs[j].member_1.waveform for j in range(st, en)], axis=0)
                bm = [pairs[j].member_0.metadata for j in range(st, en)]
                em0 = _encode_meta_only_batch(fe_meta_check, bx0, bm, out_dtype=torch.bfloat16)
                em1 = _encode_meta_only_batch(fe_meta_check, bx1, bm, out_dtype=torch.bfloat16)
                for off_j in range(en - st):
                    idx_j = st + off_j
                    if torch.equal(em0[off_j], em1[off_j]):
                        timing_meta_eq_count += 1
                    else:
                        p_orig = pairs[idx_j]
                        xw1_fixed = _equalize_timing_twin_meta_only_bf16(
                            fe_meta_check,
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

    # Construct physically compatible within-stratum cyclic derangement swaps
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


def verify_opt_a_split_disjointness(
    existing_split_examples: Mapping[str, Sequence[AtomicWaveformExample]],
    phase1_train_suites: Mapping[str, Phase1EndpointSuite],
    phase1_promo_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_train_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_calib_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_eval_suites: Mapping[str, Phase1EndpointSuite],
    opt_a_heldout_suites: Mapping[str, Phase1EndpointSuite],
) -> dict[str, Any]:
    """Verify 0 leakage across all 14 splits (8 atomic + 2 Phase 1 + 4 Option A)."""
    combined_ns: dict[str, Mapping[str, Any]] = {}
    combined_ns.update(SPLIT_NAMESPACES)
    combined_ns.update(PHASE1_SPLIT_NAMESPACES)
    combined_ns.update(OPT_A_SPLIT_NAMESPACES)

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

    multi = verify_multi_split_zero_leakage(split_map)
    return {
        "namespace_pools_disjoint": bool(pool_ok),
        "total_splits": len(split_map),
        "multi_split_audit": multi,
        "passed": bool(pool_ok and multi["passed"]),
    }


# ---------------------------------------------------------------------------
# Calibrated Shallow Probe & Label-Free Train-Only Coord Scale Calibration
# ---------------------------------------------------------------------------


class CalibratedPhase1ShallowProbe(Phase1ShallowProbe):
    """Phase1ShallowProbe with a non-trainable ``coord_scale`` buffer and LN/pool diagnostics.

    - Trainable parameter count is identical to ``Phase1ShallowProbe``
      (``232,129`` / ``232,258`` at ``D=2560``, ``<= 250_000``).
    - At ``coord_scale == 1.0``, output is bitwise ``torch.equal`` to ``Phase1ShallowProbe``.
    """

    def __init__(
        self,
        d_model: int,
        out_dim: int,
        *,
        coord_scale: float = 1.0,
        coord_dim: int = PHASE1_COORD_DIM,
        width: int = PHASE1_PROBE_WIDTH,
        num_heads: int = PHASE1_NUM_HEADS,
        num_queries: int = PHASE1_NUM_POOL_QUERIES,
    ) -> None:
        super().__init__(
            d_model=d_model,
            out_dim=out_dim,
            coord_dim=coord_dim,
            width=width,
            num_heads=num_heads,
            num_queries=num_queries,
        )
        cs = float(coord_scale)
        if (not math.isfinite(cs)) or cs <= 0.0:
            raise ValueError(f"coord_scale must be finite and > 0, got {coord_scale!r}")
        self.register_buffer("coord_scale", torch.tensor(cs, dtype=torch.float32))

    def set_coord_scale(self, coord_scale: float) -> None:
        cs = float(coord_scale)
        if (not math.isfinite(cs)) or cs <= 0.0:
            raise ValueError(f"coord_scale must be finite and > 0, got {coord_scale!r}")
        self.coord_scale.fill_(cs)

    def forward_with_diagnostics(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> tuple[torch.Tensor, dict[str, torch.Tensor]]:
        x = tokens.to(dtype=torch.float32)
        vm = token_valid_mask.to(dtype=torch.bool, device=x.device)
        x = x * vm.unsqueeze(-1).to(dtype=torch.float32)

        tok_weight_only = F.linear(x, self.tok_proj.weight, bias=None)
        tok_out = self.tok_proj(x)
        coord_raw = self.coord_proj(coord_feats.to(dtype=torch.float32, device=x.device))
        scale_val = float(self.coord_scale.item())
        coord_scaled = coord_raw if scale_val == 1.0 else (self.coord_scale * coord_raw)
        pre_ln = tok_out + coord_scaled
        h_in = self.in_norm(pre_ln)

        kpm = ~vm
        all_masked = kpm.all(dim=1)
        if bool(all_masked.any().item()):
            kpm = kpm.clone()
            kpm[all_masked, 0] = False

        sa_out, _ = self.self_attn(h_in, h_in, h_in, key_padding_mask=kpm, need_weights=False)
        h_sa = self.sa_norm(h_in + sa_out)
        q = self.pool_queries.expand(x.shape[0], -1, -1)
        p_out, _ = self.pool_attn(q, h_sa, h_sa, key_padding_mask=kpm, need_weights=False)
        p_flat = self.pool_norm(p_out).reshape(x.shape[0], self.num_queries * self.width)
        logits = self.mlp(p_flat)

        diag = {
            "tok_weight_only": tok_weight_only,
            "coord_scaled": coord_scaled,
            "pre_ln": pre_ln,
            "post_ln": h_in,
            "post_pool": p_flat,
            "valid_mask": vm,
        }
        return logits, diag

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        logits, _ = self.forward_with_diagnostics(tokens, coord_feats, token_valid_mask)
        return logits


@torch.no_grad()
def compute_train_only_coord_scale(
    probe: CalibratedPhase1ShallowProbe,
    tokens: torch.Tensor,
    coord_feats: torch.Tensor,
    token_valid_mask: torch.Tensor,
    *,
    eps: float = OPT_A_CALIB_EPS,
    alpha_min: float = OPT_A_ALPHA_MIN,
    alpha_max: float = OPT_A_ALPHA_MAX,
    calib_split_id: str = "opt_a_train",
    batch_size: int = 256,
) -> dict[str, Any]:
    """Label-free train-only centered RMS calibration of ``alpha`` over valid tokens ``vm``.

    Excludes ``tok_proj.bias`` from ``S_t`` and never reads any label or held-out split.
    """
    if (not math.isfinite(float(eps))) or float(eps) <= 0.0:
        raise ValueError(f"eps must be finite > 0, got {eps!r}")
    if (not math.isfinite(float(alpha_min))) or (not math.isfinite(float(alpha_max))) or float(alpha_min) <= 0.0 or float(alpha_min) > float(alpha_max):
        raise ValueError(f"Invalid alpha bounds [{alpha_min!r}, {alpha_max!r}]")

    n_samples = int(tokens.shape[0])
    if n_samples == 0 or int(coord_feats.shape[0]) != n_samples or int(token_valid_mask.shape[0]) != n_samples:
        raise ValueError("Empty or mismatched shapes in compute_train_only_coord_scale")

    dev = probe.tok_proj.weight.device
    w_t = probe.tok_proj.weight.detach().to(dtype=torch.float32, device=dev)

    sum_sq_t = 0.0
    sum_sq_c = 0.0
    valid_tok_cnt = 0
    width = int(probe.width)

    for st in range(0, n_samples, max(1, int(batch_size))):
        en = min(st + max(1, int(batch_size)), n_samples)
        bx = tokens[st:en].to(dtype=torch.float32, device=dev)
        bc = coord_feats[st:en].to(dtype=torch.float32, device=dev)
        bm = token_valid_mask[st:en].to(dtype=torch.bool, device=dev)
        if not bool(torch.isfinite(bx).all().item()):
            raise ValueError("Non-finite tokens in compute_train_only_coord_scale")
        if not bool(torch.isfinite(bc).all().item()):
            raise ValueError("Non-finite coord_feats in compute_train_only_coord_scale")

        bx = bx * bm.unsqueeze(-1).to(dtype=torch.float32)
        zt = F.linear(bx, w_t, bias=None)
        zc = probe.coord_proj(bc)

        pzt = zt - zt.mean(dim=-1, keepdim=True)
        pzc = zc - zc.mean(dim=-1, keepdim=True)

        cnt = int(bm.sum().item())
        if cnt > 0:
            sum_sq_t += float(pzt[bm].to(dtype=torch.float64).pow(2).sum().item())
            sum_sq_c += float(pzc[bm].to(dtype=torch.float64).pow(2).sum().item())
            valid_tok_cnt += cnt

    if valid_tok_cnt <= 0:
        raise ValueError("All tokens are masked in compute_train_only_coord_scale")

    denom = float(valid_tok_cnt * width)
    s_t = math.sqrt(sum_sq_t / denom)
    s_c = math.sqrt(sum_sq_c / denom)

    if (not math.isfinite(s_t)) or (not math.isfinite(s_c)):
        raise ValueError(f"Non-finite centered RMS values: S_t={s_t!r}, S_c={s_c!r}")

    eps_f = float(eps)
    a_min = float(alpha_min)
    a_max = float(alpha_max)
    if s_t <= eps_f:
        alpha = 1.0
        raw_alpha = 1.0
        alpha_clipped = False
        st_zero_fallback = True
    else:
        raw_alpha = s_t / max(s_c, eps_f)
        alpha = min(max(raw_alpha, a_min), a_max)
        alpha_clipped = bool(alpha != raw_alpha)
        st_zero_fallback = False

    if (not math.isfinite(alpha)) or alpha <= 0.0:
        raise ValueError(f"Invalid calibrated alpha={alpha!r}")

    return {
        "alpha": float(alpha),
        "raw_alpha": float(raw_alpha),
        "S_t": float(s_t),
        "S_c": float(s_c),
        "alpha_min": a_min,
        "alpha_max": a_max,
        "alpha_clipped": alpha_clipped,
        "st_zero_fallback": st_zero_fallback,
        "eps": eps_f,
        "calib_split_id": str(calib_split_id),
        "valid_token_count": int(valid_tok_cnt),
    }


# ---------------------------------------------------------------------------
# Frozen Representation View Caching (Same Frozen fe_full Weights)
# ---------------------------------------------------------------------------


@torch.no_grad()
def encode_opt_a_frozen_components(
    fe_full: ReversibleIQFrontend,
    examples: Sequence[Phase1Example],
    *,
    batch_size: int = 128,
) -> dict[str, torch.Tensor]:
    """Encode frozen ``fe_full`` sub-embeddings once on CPU for fast view assembly.

    Returns FP32 CPU tensors: ``raw_emb [N, 64, D]``, ``spec_full_emb [N, 24, D]``,
    ``spec_pow_emb [N, 24, D]``, ``meta_emb [N, 4, D]``.
    """
    fe_full.eval()
    dev = fe_full.raw_proj.log_beta.device
    bsz = max(1, int(batch_size))

    raw_chunks: list[torch.Tensor] = []
    spec_full_chunks: list[torch.Tensor] = []
    spec_pow_chunks: list[torch.Tensor] = []
    meta_chunks: list[torch.Tensor] = []

    for st in range(0, len(examples), bsz):
        sub = examples[st : st + bsz]
        bx = np.stack([ex.waveform for ex in sub], axis=0)
        bm = [ex.metadata for ex in sub]

        iq_t = _as_complex_page_tensor(bx, device=dev)
        valid_samples = torch.tensor(
            [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in bm],
            device=dev,
            dtype=torch.long,
        )
        raw_feats, spec_full_feats, meta_feats = fe_full.encode_features(bx, bm)
        spec_pow_feats = build_spectral_coherence_features(iq_t, valid_samples, power_only=True)

        raw_emb = fe_full.raw_proj(raw_feats).cpu()
        spec_full_emb = fe_full.spec_proj(spec_full_feats).cpu()
        spec_pow_emb = fe_full.spec_proj(spec_pow_feats).cpu()
        meta_emb = fe_full.meta_proj(meta_feats).cpu()

        raw_chunks.append(raw_emb)
        spec_full_chunks.append(spec_full_emb)
        spec_pow_chunks.append(spec_pow_emb)
        meta_chunks.append(meta_emb)
        if dev.type == "cuda":
            del iq_t, valid_samples, raw_feats, spec_full_feats, spec_pow_feats, meta_feats

    return {
        "raw_emb": torch.cat(raw_chunks, dim=0),
        "spec_full_emb": torch.cat(spec_full_chunks, dim=0),
        "spec_pow_emb": torch.cat(spec_pow_chunks, dim=0),
        "meta_emb": torch.cat(meta_chunks, dim=0),
    }


def assemble_opt_a_view(
    components: Mapping[str, torch.Tensor],
    view_name: str,
    *,
    out_dtype: torch.dtype = torch.float32,
) -> torch.Tensor:
    """Assemble ``[N, 92, D]`` frozen-token view from pre-encoded ``fe_full`` components."""
    if view_name not in OPT_A_FROZEN_VIEWS:
        raise ValueError(f"view_name must be in {OPT_A_FROZEN_VIEWS}, got {view_name!r}")
    raw_emb = components["raw_emb"]
    spec_full = components["spec_full_emb"]
    spec_pow = components["spec_pow_emb"]
    meta_emb = components["meta_emb"]

    if view_name == "full":
        out = torch.cat([raw_emb, spec_full, meta_emb], dim=1)
    elif view_name == "erase_raw_only":
        out = torch.cat([torch.zeros_like(raw_emb), spec_full, meta_emb], dim=1)
    elif view_name == "erase_coherence_only":
        out = torch.cat([raw_emb, spec_pow, meta_emb], dim=1)
    elif view_name == "power_only":
        out = torch.cat([torch.zeros_like(raw_emb), spec_pow, meta_emb], dim=1)
    else:  # metadata_only
        out = torch.cat([torch.zeros_like(raw_emb), torch.zeros_like(spec_full), meta_emb], dim=1)

    if not bool(torch.isfinite(out).all().item()):
        raise ValueError(f"Non-finite assembled view tensor for view_name={view_name!r}")
    return out.to(dtype=out_dtype)


def _mean_valid_token_norm(
    reference_tokens: torch.Tensor,
    token_valid_mask: torch.Tensor,
) -> float:
    """Compute mean L2 norm across valid tokens in float32 without materializing a full copy."""
    x = reference_tokens.to(dtype=torch.float32)
    vm = token_valid_mask.to(dtype=torch.float32)
    norms = x.norm(dim=-1)
    return float((norms * vm).sum().item() / max(1.0, float(vm.sum().item())))


def build_constant_summary_tokens(
    reference_tokens: torch.Tensor,
    token_valid_mask: torch.Tensor,
) -> torch.Tensor:
    """Construct a constant-summary control matching mean valid-token L2 norm with zero sample variance."""
    mean_norm = _mean_valid_token_norm(reference_tokens, token_valid_mask)
    d_model = int(reference_tokens.shape[-1])
    const_vec = torch.full(
        (1, 1, d_model),
        mean_norm / math.sqrt(float(d_model)),
        dtype=torch.float32,
        device=reference_tokens.device,
    )
    out = const_vec.expand(reference_tokens.shape[0], reference_tokens.shape[1], d_model).clone()
    return out


# ---------------------------------------------------------------------------
# Matched Probe Fitting with Gradient Norm Telemetry
# ---------------------------------------------------------------------------


def fit_opt_a_probe(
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
    seed: int = OPT_A_PROBE_FIT_SEED,
    y_all: torch.Tensor | None = None,
) -> tuple[nn.Module, dict[str, Any]]:
    """Train a capped reader with identical init/order/budget and record gradient telemetry."""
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

    # Stage training tensors on target device ONCE (or reuse already-staged tensors)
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
    grad_snapshots: dict[str, dict[str, float]] = {}
    tok_w_norms: list[float] = []
    tok_b_norms: list[float] = []
    coord_w_norms: list[float] = []
    final_loss = 0.0
    step_idx = 0

    milestone_epochs = {1, max(1, n_epochs // 2), n_epochs}

    try:
        for ep_idx in range(1, n_epochs + 1):
            perm = torch.randperm(n_samples, generator=gen)
            if dev.type != "cpu":
                perm = perm.to(dev)
            for st in range(0, n_samples, bsz):
                step_idx += 1
                idx = perm[st : st + bsz]
                bx = staged_tokens[idx]
                bc = staged_coords[idx]
                bm = staged_mask[idx]
                by = staged_y[idx]

                opt.zero_grad(set_to_none=True)
                pred = probe(bx, bc, bm)
                loss = _compute_probe_loss(endpoint, pred, by)
                if not bool(torch.isfinite(loss).item()):
                    raise ValueError(f"Non-finite training loss on {endpoint} ({probe_kind}) at step {step_idx}")
                loss.backward()
                torch.nn.utils.clip_grad_norm_(probe.parameters(), 1.0)

                if isinstance(probe, CalibratedPhase1ShallowProbe):
                    g_tw = float(probe.tok_proj.weight.grad.norm().item()) if probe.tok_proj.weight.grad is not None else 0.0
                    g_tb = float(probe.tok_proj.bias.grad.norm().item()) if probe.tok_proj.bias.grad is not None else 0.0
                    g_cw = float(probe.coord_proj.weight.grad.norm().item()) if probe.coord_proj.weight.grad is not None else 0.0
                    if not (math.isfinite(g_tw) and math.isfinite(g_tb) and math.isfinite(g_cw)):
                        raise ValueError(f"Non-finite gradient norm on {endpoint} at step {step_idx}")
                    tok_w_norms.append(g_tw)
                    tok_b_norms.append(g_tb)
                    coord_w_norms.append(g_cw)
                    is_last_step_of_ep = (st + bsz) >= n_samples
                    if step_idx == 1:
                        grad_snapshots["step_1"] = {
                            "tok_proj_weight": g_tw,
                            "tok_proj_bias": g_tb,
                            "coord_proj_weight": g_cw,
                            "ratio_tok_to_coord": g_tw / max(g_cw, 1e-12),
                        }
                    if is_last_step_of_ep and ep_idx in milestone_epochs:
                        grad_snapshots[f"epoch_{ep_idx}"] = {
                            "tok_proj_weight": g_tw,
                            "tok_proj_bias": g_tb,
                            "coord_proj_weight": g_cw,
                            "ratio_tok_to_coord": g_tw / max(g_cw, 1e-12),
                        }

                opt.step()
                sched.step()
                final_loss = float(loss.item())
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

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)

    mean_tw = float(np.mean(tok_w_norms)) if tok_w_norms else 0.0
    mean_tb = float(np.mean(tok_b_norms)) if tok_b_norms else 0.0
    mean_cw = float(np.mean(coord_w_norms)) if coord_w_norms else 0.0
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


# ---------------------------------------------------------------------------
# Per-Pair Evaluation, LN Twin Separation & Endpoint Diagnostics
# ---------------------------------------------------------------------------


def check_no_constant_pair_output(
    raw_out_0: Sequence[Sequence[float]] | np.ndarray,
    raw_out_1: Sequence[Sequence[float]] | np.ndarray,
    *,
    endpoint: str,
    eps: float = 1e-8,
) -> dict[str, Any]:
    """Verify probe outputs are not collapsed to a constant or constant-sign degenerate mode."""
    a0 = np.asarray(raw_out_0, dtype=np.float64)
    a1 = np.asarray(raw_out_1, dtype=np.float64)
    if a0.shape != a1.shape or a0.ndim != 2 or a0.shape[0] == 0:
        raise ValueError(f"Invalid output shapes in check_no_constant_pair_output: {a0.shape}, {a1.shape}")
    if not (np.isfinite(a0).all() and np.isfinite(a1).all()):
        raise ValueError("Non-finite probe outputs encountered")

    combined = np.concatenate([a0, a1], axis=0)
    pred_std = float(np.max(np.std(combined, axis=0)))
    max_pair_diff = float(np.max(np.abs(a0 - a1)))
    mean_abs_pair_diff = float(np.mean(np.linalg.norm(a0 - a1, axis=-1)))

    same_sign_frac = 0.0
    if endpoint == "amplitude_ordering":
        s0 = a0[:, 0] >= 0.0
        s1 = a1[:, 0] >= 0.0
        same_sign_frac = float(np.mean(s0 == s1))
        collapsed = bool(same_sign_frac >= 1.0 - 1e-12 or pred_std <= eps or max_pair_diff <= eps)
    else:
        collapsed = bool(pred_std <= eps or max_pair_diff <= eps)

    return {
        "no_constant_pair_output": bool(not collapsed),
        "pred_std": pred_std,
        "max_pair_diff": max_pair_diff,
        "mean_abs_pair_diff": mean_abs_pair_diff,
        "same_sign_frac": same_sign_frac,
    }


@torch.no_grad()
def evaluate_opt_a_probe_on_pairs(
    *,
    endpoint: str,
    probe: nn.Module,
    pairs: Sequence[Phase1TwinPair],
    tokens_m0: torch.Tensor,
    tokens_m1: torch.Tensor,
    coords_m0: torch.Tensor,
    coords_m1: torch.Tensor,
    mask_m0: torch.Tensor,
    mask_m1: torch.Tensor,
    batch_size: int = 256,
    collect_ln_diagnostics: bool = True,
) -> dict[str, Any]:
    """Evaluate frozen probe on twin pairs, returning per-pair records & full diagnostics."""
    probe.eval()
    dev = next(probe.parameters()).device
    n_pairs = len(pairs)
    if n_pairs == 0:
        raise ValueError("Cannot evaluate on empty pairs list")

    raw0_list: list[np.ndarray] = []
    raw1_list: list[np.ndarray] = []
    preds0: list[Any] = []
    preds1: list[Any] = []

    # Accumulators for LN & twin separation diagnostics (over valid tokens)
    sq_wt_diff = 0.0
    sq_pre_centered_diff = 0.0
    sq_pre_raw_diff = 0.0
    sq_post_ln_diff = 0.0
    sq_post_pool_diff = 0.0
    sq_tok_centered = 0.0
    sq_coord_centered = 0.0
    sq_bias_centered = 0.0
    tok_valid_total = 0
    tok_branch_valid_total = 0
    pool_elems_total = 0

    has_diag = isinstance(probe, CalibratedPhase1ShallowProbe)
    width = int(probe.width) if has_diag else 0

    own_t0 = tokens_m0.device != dev
    own_t1 = tokens_m1.device != dev
    own_c0 = coords_m0.device != dev
    own_c1 = coords_m1.device != dev
    own_mk0 = mask_m0.device != dev
    own_mk1 = mask_m1.device != dev

    staged_t0 = tokens_m0.to(dev) if own_t0 else tokens_m0
    staged_t1 = tokens_m1.to(dev) if own_t1 else tokens_m1
    staged_c0 = coords_m0.to(dev) if own_c0 else coords_m0
    staged_c1 = coords_m1.to(dev) if own_c1 else coords_m1
    staged_mk0 = mask_m0.to(dev) if own_mk0 else mask_m0
    staged_mk1 = mask_m1.to(dev) if own_mk1 else mask_m1

    try:
        for st in range(0, n_pairs, max(1, int(batch_size))):
            en = min(st + max(1, int(batch_size)), n_pairs)
            x0 = staged_t0[st:en]
            x1 = staged_t1[st:en]
            c0 = staged_c0[st:en]
            c1 = staged_c1[st:en]
            mk0 = staged_mk0[st:en]
            mk1 = staged_mk1[st:en]

            if has_diag and collect_ln_diagnostics:
                out0, d0 = probe.forward_with_diagnostics(x0, c0, mk0)
                out1, d1 = probe.forward_with_diagnostics(x1, c1, mk1)
                vm_both = d0["valid_mask"] & d1["valid_mask"]
                cnt = int(vm_both.sum().item())
                if cnt > 0:
                    wt_diff = d0["tok_weight_only"] - d1["tok_weight_only"]
                    sq_wt_diff += float(wt_diff[vm_both].pow(2).sum().item())

                    pre_raw_diff = d0["pre_ln"] - d1["pre_ln"]
                    sq_pre_raw_diff += float(pre_raw_diff[vm_both].pow(2).sum().item())

                    pre_c0 = d0["pre_ln"] - d0["pre_ln"].mean(dim=-1, keepdim=True)
                    pre_c1 = d1["pre_ln"] - d1["pre_ln"].mean(dim=-1, keepdim=True)
                    sq_pre_centered_diff += float((pre_c0 - pre_c1)[vm_both].pow(2).sum().item())

                    post_ln_diff = d0["post_ln"] - d1["post_ln"]
                    sq_post_ln_diff += float(post_ln_diff[vm_both].pow(2).sum().item())
                    tok_valid_total += cnt

                # Centered tok and coord branch RMS across all valid tokens accumulated
                for d_item, mk_item in ((d0, d0["valid_mask"]), (d1, d1["valid_mask"])):
                    mk_cnt = int(mk_item.sum().item())
                    if mk_cnt > 0:
                        pt = d_item["tok_weight_only"] - d_item["tok_weight_only"].mean(dim=-1, keepdim=True)
                        pc = d_item["coord_scaled"] - d_item["coord_scaled"].mean(dim=-1, keepdim=True)
                        sq_tok_centered += float(pt[mk_item].pow(2).sum().item())
                        sq_coord_centered += float(pc[mk_item].pow(2).sum().item())
                        tok_branch_valid_total += mk_cnt

                sq_post_pool_diff += float((d0["post_pool"] - d1["post_pool"]).pow(2).sum().item())
                pool_elems_total += int(d0["post_pool"].numel())
            else:
                out0 = probe(x0, c0, mk0)
                out1 = probe(x1, c1, mk1)

            if not (bool(torch.isfinite(out0).all().item()) and bool(torch.isfinite(out1).all().item())):
                raise ValueError(f"Non-finite output tensor during evaluation on {endpoint}")

            raw0_list.append(out0.detach().cpu().float().numpy())
            raw1_list.append(out1.detach().cpu().float().numpy())
            preds0.extend(_decode_probe_predictions(endpoint, out0))
            preds1.extend(_decode_probe_predictions(endpoint, out1))
    finally:
        if own_t0:
            del staged_t0
        if own_t1:
            del staged_t1
        if own_c0:
            del staged_c0
        if own_c1:
            del staged_c1
        if own_mk0:
            del staged_mk0
        if own_mk1:
            del staged_mk1

    raw0_arr = np.concatenate(raw0_list, axis=0)
    raw1_arr = np.concatenate(raw1_list, axis=0)

    if has_diag and collect_ln_diagnostics:
        pb = probe.tok_proj.bias.detach().cpu().float()
        pb_c = pb - pb.mean()
        sq_bias_centered = float(pb_c.pow(2).mean().sqrt().item())

    const_diag = check_no_constant_pair_output(raw0_arr, raw1_arr, endpoint=endpoint)

    per_pair_records: list[dict[str, Any]] = []
    pair_outcomes: list[int] = []
    m0_ok_cnt = 0
    m1_ok_cnt = 0

    delta_logits: list[float] = []
    straddle_cnt = 0
    same_sign_cnt = 0
    sign_both_ok_cnt = 0
    freq_errs: list[float] = []
    onset_errs: list[float] = []
    offset_errs: list[float] = []
    pred_onsets: list[float] = []
    pred_offsets: list[float] = []
    phase_errs: list[float] = []

    for i, p in enumerate(pairs):
        ok0 = bool(score_endpoint_prediction(endpoint, preds0[i], p.member_0.target_value))
        ok1 = bool(score_endpoint_prediction(endpoint, preds1[i], p.member_1.target_value))
        both = 1 if (ok0 and ok1) else 0
        if ok0:
            m0_ok_cnt += 1
        if ok1:
            m1_ok_cnt += 1
        pair_outcomes.append(both)

        r0 = [round(float(v), 6) for v in raw0_arr[i].tolist()]
        r1 = [round(float(v), 6) for v in raw1_arr[i].tolist()]

        if endpoint == "amplitude_ordering":
            dlogit = float(raw0_arr[i, 0] - raw1_arr[i, 0])
            straddle = bool((raw0_arr[i, 0] >= 0.0) != (raw1_arr[i, 0] >= 0.0))
            margin0 = float(p.member_0.polarity) * float(raw0_arr[i, 0])
            margin1 = float(p.member_1.polarity) * float(raw1_arr[i, 0])
            if not straddle:
                same_sign_cnt += 1
        else:
            dlogit = float(np.linalg.norm(raw0_arr[i] - raw1_arr[i]))
            straddle = False
            margin0 = float(raw0_arr[i, 0])
            margin1 = float(raw1_arr[i, 0])

        if straddle:
            straddle_cnt += 1
        delta_logits.append(dlogit)

        rec: dict[str, Any] = {
            "pair_id": p.pair_id,
            "stratum_id": p.stratum_id,
            "template_id": p.template_id,
            "pol_0": int(p.member_0.polarity),
            "raw_out_0": r0[0] if len(r0) == 1 else r0,
            "raw_out_1": r1[0] if len(r1) == 1 else r1,
            "ok_0": int(ok0),
            "ok_1": int(ok1),
            "both_correct": int(both),
            "margin_0": round(margin0, 6),
            "margin_1": round(margin1, 6),
            "delta_logit": round(dlogit, 6),
            "straddle_zero": bool(straddle),
        }

        if endpoint == "amplitude_ordering":
            rec["target_0"] = int(p.member_0.target_value)
            rec["target_1"] = int(p.member_1.target_value)
            rec["pred_0"] = int(preds0[i])
            rec["pred_1"] = int(preds1[i])
        elif endpoint == "open_signed_frequency":
            nu0_t, nu1_t = float(p.member_0.target_value), float(p.member_1.target_value)
            nu0_p, nu1_p = float(preds0[i]), float(preds1[i])
            sg0 = bool(nu0_p * nu0_t > 0.0)
            sg1 = bool(nu1_p * nu1_t > 0.0)
            if sg0 and sg1:
                sign_both_ok_cnt += 1
            freq_errs.extend([abs(nu0_p - nu0_t), abs(nu1_p - nu1_t)])
            rec["target_0"] = round(nu0_t, 6)
            rec["target_1"] = round(nu1_t, 6)
            rec["pred_0"] = round(nu0_p, 6)
            rec["pred_1"] = round(nu1_p, 6)
            rec["sign_ok_0"] = int(sg0)
            rec["sign_ok_1"] = int(sg1)
        elif endpoint == "onset_and_offset":
            on0_t, off0_t = float(p.member_0.target_value[0]), float(p.member_0.target_value[1])
            on1_t, off1_t = float(p.member_1.target_value[0]), float(p.member_1.target_value[1])
            on0_p, off0_p = float(preds0[i][0]), float(preds0[i][1])
            on1_p, off1_p = float(preds1[i][0]), float(preds1[i][1])
            oe0 = abs(on0_p - on0_t)
            oe1 = abs(on1_p - on1_t)
            fe0 = abs(off0_p - off0_t)
            fe1 = abs(off1_p - off1_t)
            onset_errs.extend([oe0, oe1])
            offset_errs.extend([fe0, fe1])
            pred_onsets.extend([on0_p, on1_p])
            pred_offsets.extend([off0_p, off1_p])
            rec["target_0"] = [int(on0_t), int(off0_t)]
            rec["target_1"] = [int(on1_t), int(off1_t)]
            rec["pred_0"] = [round(on0_p, 2), round(off0_p, 2)]
            rec["pred_1"] = [round(on1_p, 2), round(off1_p, 2)]
            rec["onset_err_0"] = round(oe0, 2)
            rec["onset_err_1"] = round(oe1, 2)
            rec["offset_err_0"] = round(fe0, 2)
            rec["offset_err_1"] = round(fe1, 2)
        else:  # continuous_c5_phase
            dp0_t, dp1_t = float(p.member_0.target_value), float(p.member_1.target_value)
            dp0_p, dp1_p = float(preds0[i]), float(preds1[i])
            pe0 = abs(float(wrap_pi(dp0_p - dp0_t)))
            pe1 = abs(float(wrap_pi(dp1_p - dp1_t)))
            phase_errs.extend([pe0, pe1])
            rec["target_0"] = round(dp0_t, 6)
            rec["target_1"] = round(dp1_t, 6)
            rec["pred_0"] = round(dp0_p, 6)
            rec["pred_1"] = round(dp1_p, 6)
            rec["phase_err_0"] = round(pe0, 6)
            rec["phase_err_1"] = round(pe1, 6)

        per_pair_records.append(rec)

    both_acc = float(np.mean(pair_outcomes))
    marg_acc = float(m0_ok_cnt + m1_ok_cnt) / float(2 * n_pairs)
    dl_arr = np.asarray(delta_logits, dtype=np.float64)

    summary: dict[str, Any] = {
        "both_correct_acc": both_acc,
        "marginal_acc": marg_acc,
        "both_correct_count": int(sum(pair_outcomes)),
        "num_pairs": int(n_pairs),
        "pair_outcomes": pair_outcomes,
        "per_pair_records": per_pair_records,
        "delta_logit_stats": {
            "mean": float(np.mean(dl_arr)),
            "median": float(np.median(dl_arr)),
            "std": float(np.std(dl_arr)),
            "q10": float(np.quantile(dl_arr, 0.10)),
            "q90": float(np.quantile(dl_arr, 0.90)),
            "mean_abs": float(np.mean(np.abs(dl_arr))),
            "median_abs": float(np.median(np.abs(dl_arr))),
            "straddle_zero_frac": float(straddle_cnt / float(n_pairs)),
            "same_sign_frac": float(same_sign_cnt / float(n_pairs)) if endpoint == "amplitude_ordering" else 0.0,
        },
        **const_diag,
    }

    if has_diag and collect_ln_diagnostics and (tok_valid_total > 0 or tok_branch_valid_total > 0):
        d_w = float(width)
        branch_denom = float(max(1, tok_branch_valid_total) * d_w)
        twin_denom = float(max(1, tok_valid_total) * d_w)
        rms_tok_c = math.sqrt(sq_tok_centered / branch_denom) if tok_branch_valid_total > 0 else 0.0
        rms_coord_c = math.sqrt(sq_coord_centered / branch_denom) if tok_branch_valid_total > 0 else 0.0
        summary["ln_diagnostics"] = {
            "rms_centered_tok": rms_tok_c,
            "rms_centered_bias": sq_bias_centered,
            "rms_centered_coord_scaled": rms_coord_c,
            "centered_branch_ratio_tok_over_coord": rms_tok_c / max(rms_coord_c, 1e-12),
            "pre_ln_wt_twin_diff_rms": math.sqrt(sq_wt_diff / twin_denom) if tok_valid_total > 0 else 0.0,
            "pre_ln_raw_twin_diff_rms": math.sqrt(sq_pre_raw_diff / twin_denom) if tok_valid_total > 0 else 0.0,
            "pre_ln_centered_twin_diff_rms": math.sqrt(sq_pre_centered_diff / twin_denom) if tok_valid_total > 0 else 0.0,
            "post_ln_twin_diff_rms": math.sqrt(sq_post_ln_diff / twin_denom) if tok_valid_total > 0 else 0.0,
            "post_pool_twin_diff_rms": math.sqrt(sq_post_pool_diff / float(max(1, pool_elems_total))),
        }

    if endpoint == "open_signed_frequency":
        fe_arr = np.asarray(freq_errs, dtype=np.float64)
        summary["frequency_diagnostics"] = {
            "sign_only_both_correct_acc": float(sign_both_ok_cnt / float(n_pairs)),
            "abs_err_median": float(np.median(fe_arr)),
            "abs_err_p90": float(np.quantile(fe_arr, 0.90)),
            "abs_err_mean": float(np.mean(fe_arr)),
            "member_errors": freq_errs,
        }
    elif endpoint == "onset_and_offset":
        oe_arr = np.asarray(onset_errs, dtype=np.float64)
        fe_arr = np.asarray(offset_errs, dtype=np.float64)
        po_arr = np.asarray(pred_onsets, dtype=np.float64)
        pf_arr = np.asarray(pred_offsets, dtype=np.float64)
        summary["timing_diagnostics"] = {
            "onset_mae": float(np.mean(oe_arr)),
            "onset_median": float(np.median(oe_arr)),
            "onset_sd": float(np.std(oe_arr)),
            "offset_mae": float(np.mean(fe_arr)),
            "offset_median": float(np.median(fe_arr)),
            "offset_sd": float(np.std(fe_arr)),
            "pred_spread_onset_std": float(np.std(po_arr)),
            "pred_spread_offset_std": float(np.std(pf_arr)),
            "single_member_pass_rate": marg_acc,
        }
    elif endpoint == "continuous_c5_phase":
        pe_arr = np.asarray(phase_errs, dtype=np.float64)
        summary["c5_diagnostics"] = {
            "wrapped_err_median_rad": float(np.median(pe_arr)),
            "wrapped_err_p90_rad": float(np.quantile(pe_arr, 0.90)),
            "wrapped_err_mean_rad": float(np.mean(pe_arr)),
            "frac_le_pi_over_4": float(np.mean(pe_arr <= (math.pi / 4.0))),
        }

    return summary


# ---------------------------------------------------------------------------
# Analytic Frequency Baselines & Directed C5 Positive Baseline
# ---------------------------------------------------------------------------


def compute_stft_signed_band_powers(
    waveform: np.ndarray,
    valid_samples: int,
    *,
    n_fft: int = 1024,
) -> np.ndarray:
    """Compute the 16 two-sided ``fftshift`` signed band powers on valid signal frames."""
    n_v = max(16, min(PAGE_SAMPLES, int(valid_samples)))
    x = torch.as_tensor(waveform[None, :], dtype=torch.complex64)
    x_clean = torch.zeros_like(x)
    x_clean[:, :n_v] = x[:, :n_v]
    n_use = min(int(n_fft), n_v)
    # Use n_fft=1024 on 8192 padded buffer when n_v >= 1024; otherwise zero-padded frame
    win = torch.hann_window(n_fft, periodic=True, dtype=torch.float32)
    z = torch.stft(
        x_clean,
        n_fft=n_fft,
        hop_length=n_fft // 4,
        win_length=n_fft,
        window=win,
        center=False,
        return_complex=True,
        onesided=False,
    )
    z = torch.fft.fftshift(z, dim=1)
    z_pow = (z.real.pow(2) + z.imag.pow(2)).squeeze(0)  # [n_fft, n_frames]
    hop = n_fft // 4
    n_frames = int(z_pow.shape[1])
    valid_frame_end = max(1, min(n_frames, (max(n_v, n_use) - n_fft) // hop + 1))
    z_pow = z_pow[:, :valid_frame_end]
    band_w = n_fft // SPEC_FREQ_BANDS
    band_powers = z_pow.reshape(SPEC_FREQ_BANDS, band_w, -1).mean(dim=(1, 2))
    return band_powers.numpy().astype(np.float64)


def predict_signed_band_center(waveform: np.ndarray, valid_samples: int) -> float:
    """Predict the center frequency of the dominant signed STFT band (16 bands)."""
    bp = compute_stft_signed_band_powers(waveform, valid_samples)
    b_star = int(np.argmax(bp))
    return float((float(b_star) - 7.5) / float(SPEC_FREQ_BANDS))


def predict_neighbor_band_interp(waveform: np.ndarray, valid_samples: int) -> float:
    """Predict signed frequency via 3-point log-power parabolic interpolation across signed bands."""
    bp = compute_stft_signed_band_powers(waveform, valid_samples)
    b_star = int(np.argmax(bp))
    nu_c = (float(b_star) - 7.5) / float(SPEC_FREQ_BANDS)
    if b_star == 0 or b_star == (SPEC_FREQ_BANDS - 1):
        # 2-point inward ratio at boundary band
        nb = 1 if b_star == 0 else (SPEC_FREQ_BANDS - 2)
        p_c = max(float(bp[b_star]), 1e-30)
        p_n = max(float(bp[nb]), 1e-30)
        ratio = math.log10(p_n) - math.log10(p_c)
        # Mild bounded step toward adjacent interior band
        step = max(-0.5, min(0.5, 0.25 * math.exp(max(-20.0, min(0.0, ratio)))))
        delta = step if b_star == 0 else -step
        return float(nu_c + delta / float(SPEC_FREQ_BANDS))

    y_m1 = math.log10(max(float(bp[b_star - 1]), 1e-30))
    y_0 = math.log10(max(float(bp[b_star]), 1e-30))
    y_p1 = math.log10(max(float(bp[b_star + 1]), 1e-30))
    denom = y_m1 - 2.0 * y_0 + y_p1
    if abs(denom) < 1e-12:
        delta = 0.0
    else:
        delta = 0.5 * (y_m1 - y_p1) / denom
    delta = max(-0.5, min(0.5, float(delta)))
    return float(nu_c + delta / float(SPEC_FREQ_BANDS))


def bin_frequency_residual_by_band_center(
    true_nus: Sequence[float],
    abs_errors: Sequence[float],
) -> list[dict[str, Any]]:
    """Bin open frequency residual error ``|nu_hat - nu|`` by distance to nearest signed band center."""
    band_centers = np.array([(float(b) - 7.5) / float(SPEC_FREQ_BANDS) for b in range(SPEC_FREQ_BANDS)], dtype=np.float64)
    edges = [0.0, 1.0 / 128.0, 1.0 / 64.0, 3.0 / 128.0, 1.0 / 32.0 + 1e-9]
    labels = ["[0, 1/128)", "[1/128, 1/64)", "[1/64, 3/128)", "[3/128, 1/32]"]

    dists = np.array([float(np.min(np.abs(float(nu) - band_centers))) for nu in true_nus], dtype=np.float64)
    errs = np.asarray(abs_errors, dtype=np.float64)

    bins: list[dict[str, Any]] = []
    for lo, hi, lbl in zip(edges[:-1], edges[1:], labels):
        mask = (dists >= lo) & (dists < hi)
        cnt = int(np.sum(mask))
        sub_e = errs[mask]
        bins.append(
            {
                "dist_bin": lbl,
                "count": cnt,
                "mean_abs_err": float(np.mean(sub_e)) if cnt > 0 else 0.0,
                "median_abs_err": float(np.median(sub_e)) if cnt > 0 else 0.0,
                "within_1_64_frac": float(np.mean(sub_e <= (1.0 / 64.0))) if cnt > 0 else 0.0,
            }
        )
    return bins


def evaluate_analytic_frequency_baselines(
    suite: Phase1EndpointSuite,
    *,
    probe_member_errors: Mapping[str, Sequence[float]] | None = None,
) -> dict[str, Any]:
    """Evaluate ``signed_band_center`` and ``neighbor_band_interp`` plus binned residuals."""
    if suite.endpoint != "open_signed_frequency":
        raise ValueError(f"Expected open_signed_frequency suite, got {suite.endpoint!r}")

    true_nus: list[float] = []
    sbc_both: list[int] = []
    sbc_sign: list[int] = []
    sbc_errs: list[float] = []
    nbi_both: list[int] = []
    nbi_sign: list[int] = []
    nbi_errs: list[float] = []

    for p in suite.pairs:
        nu0 = float(p.member_0.target_value)
        nu1 = float(p.member_1.target_value)
        true_nus.extend([nu0, nu1])

        p0_sbc = predict_signed_band_center(p.member_0.waveform, p.member_0.metadata.valid_samples)
        p1_sbc = predict_signed_band_center(p.member_1.waveform, p.member_1.metadata.valid_samples)
        sbc_both.append(int(score_endpoint_prediction("open_signed_frequency", p0_sbc, nu0) and score_endpoint_prediction("open_signed_frequency", p1_sbc, nu1)))
        sbc_sign.append(int((p0_sbc * nu0 > 0.0) and (p1_sbc * nu1 > 0.0)))
        sbc_errs.extend([abs(p0_sbc - nu0), abs(p1_sbc - nu1)])

        p0_nbi = predict_neighbor_band_interp(p.member_0.waveform, p.member_0.metadata.valid_samples)
        p1_nbi = predict_neighbor_band_interp(p.member_1.waveform, p.member_1.metadata.valid_samples)
        nbi_both.append(int(score_endpoint_prediction("open_signed_frequency", p0_nbi, nu0) and score_endpoint_prediction("open_signed_frequency", p1_nbi, nu1)))
        nbi_sign.append(int((p0_nbi * nu0 > 0.0) and (p1_nbi * nu1 > 0.0)))
        nbi_errs.extend([abs(p0_nbi - nu0), abs(p1_nbi - nu1)])

    out: dict[str, Any] = {
        "signed_band_center": {
            "both_correct_acc": float(np.mean(sbc_both)),
            "sign_only_both_correct_acc": float(np.mean(sbc_sign)),
            "abs_err_median": float(np.median(sbc_errs)),
            "abs_err_p90": float(np.quantile(sbc_errs, 0.90)),
            "residual_by_band_center_dist": bin_frequency_residual_by_band_center(true_nus, sbc_errs),
        },
        "neighbor_band_interp": {
            "both_correct_acc": float(np.mean(nbi_both)),
            "sign_only_both_correct_acc": float(np.mean(nbi_sign)),
            "abs_err_median": float(np.median(nbi_errs)),
            "abs_err_p90": float(np.quantile(nbi_errs, 0.90)),
            "residual_by_band_center_dist": bin_frequency_residual_by_band_center(true_nus, nbi_errs),
        },
    }
    if probe_member_errors:
        binned_models: dict[str, Any] = {}
        for name, errs in probe_member_errors.items():
            binned_models[name] = bin_frequency_residual_by_band_center(true_nus, errs)
        out["probe_residual_by_band_center_dist"] = binned_models
    return out


def evaluate_directed_c5_complex_edge_reference(suite: Phase1EndpointSuite) -> dict[str, Any]:
    """Task-agnostic directed complex-edge positive reference on raw IQ for C5."""
    if suite.endpoint != "continuous_c5_phase":
        raise ValueError(f"Expected continuous_c5_phase suite, got {suite.endpoint!r}")
    both_ok: list[int] = []
    errs: list[float] = []
    for p in suite.pairs:
        p0 = float(dsp_estimate_example(p.member_0.waveform, p.member_0))
        p1 = float(dsp_estimate_example(p.member_1.waveform, p.member_1))
        e0 = abs(float(wrap_pi(p0 - float(p.member_0.target_value))))
        e1 = abs(float(wrap_pi(p1 - float(p.member_1.target_value))))
        errs.extend([e0, e1])
        both_ok.append(int(e0 <= (math.pi / 4.0) and e1 <= (math.pi / 4.0)))
    err_arr = np.asarray(errs, dtype=np.float64)
    return {
        "both_correct_acc": float(np.mean(both_ok)),
        "wrapped_err_median_rad": float(np.median(err_arr)),
        "wrapped_err_p90_rad": float(np.quantile(err_arr, 0.90)),
    }


# ---------------------------------------------------------------------------
# Paired Stratified Bootstrap + Hoeffding LCB90
# ---------------------------------------------------------------------------


def compute_hoeffding_lcb90(
    a_outcomes: Sequence[int],
    b_outcomes: Sequence[int],
    *,
    alpha: float = 0.10,
) -> dict[str, float]:
    """Hoeffding one-sided LCB for bounded paired differences D_i = a_i - b_i in [-1, 1]."""
    a_arr = np.asarray(a_outcomes, dtype=np.float64)
    b_arr = np.asarray(b_outcomes, dtype=np.float64)
    n = int(a_arr.shape[0])
    if n <= 0 or b_arr.shape[0] != n:
        raise ValueError("Mismatched or empty arrays for Hoeffding LCB90")
    diff = a_arr - b_arr
    d_bar = float(np.mean(diff))
    rad = math.sqrt((2.0 * math.log(1.0 / float(alpha))) / float(n))
    return {
        "n_pairs": float(n),
        "mean_diff": d_bar,
        "hoeffding_radius": rad,
        "hoeffding_lcb90": d_bar - rad,
    }


def compute_opt_a_paired_stats(
    cal_outcomes: Sequence[int],
    legacy_outcomes: Sequence[int],
    swap_outcomes: Sequence[int],
    meta_outcomes: Sequence[int],
    power_outcomes: Sequence[int],
    stratum_ids: Sequence[str],
    *,
    n_boot: int = 20_000,
    alpha: float = 0.10,
    num_endpoints: int = 4,
    seed: int = OPT_A_BOOTSTRAP_SEED,
) -> dict[str, Any]:
    """Paired stratified bootstrap (including ``power_only`` & ``legacy_shallow``) + Hoeffding LCB90."""
    c_arr = np.asarray(cal_outcomes, dtype=np.float64)
    l_arr = np.asarray(legacy_outcomes, dtype=np.float64)
    s_arr = np.asarray(swap_outcomes, dtype=np.float64)
    m_arr = np.asarray(meta_outcomes, dtype=np.float64)
    p_arr = np.asarray(power_outcomes, dtype=np.float64)
    n_pairs = int(c_arr.shape[0])
    if (
        n_pairs == 0
        or l_arr.shape[0] != n_pairs
        or s_arr.shape[0] != n_pairs
        or m_arr.shape[0] != n_pairs
        or p_arr.shape[0] != n_pairs
        or len(stratum_ids) != n_pairs
    ):
        raise ValueError("Mismatched or empty arrays for compute_opt_a_paired_stats")

    sorted_strata = sorted(set(stratum_ids))
    stratum_indices = [
        np.array([i for i, sid in enumerate(stratum_ids) if sid == st], dtype=np.int64)
        for st in sorted_strata
    ]

    rng = np.random.default_rng(int(seed))
    boot_c = np.zeros(int(n_boot), dtype=np.float64)
    boot_l = np.zeros(int(n_boot), dtype=np.float64)
    boot_s = np.zeros(int(n_boot), dtype=np.float64)
    boot_m = np.zeros(int(n_boot), dtype=np.float64)
    boot_p = np.zeros(int(n_boot), dtype=np.float64)

    for idxs in stratum_indices:
        m_s = len(idxs)
        draw = rng.integers(0, m_s, size=(int(n_boot), m_s))
        picked = idxs[draw]
        boot_c += c_arr[picked].sum(axis=1)
        boot_l += l_arr[picked].sum(axis=1)
        boot_s += s_arr[picked].sum(axis=1)
        boot_m += m_arr[picked].sum(axis=1)
        boot_p += p_arr[picked].sum(axis=1)

    boot_c /= float(n_pairs)
    boot_l /= float(n_pairs)
    boot_s /= float(n_pairs)
    boot_m /= float(n_pairs)
    boot_p /= float(n_pairs)

    q_low = 100.0 * float(alpha)
    sim_q_low = 100.0 * (float(alpha) / float(max(1, num_endpoints)))

    lcb90_lead_swap = float(np.percentile(boot_c - boot_s, q_low))
    lcb90_lead_meta = float(np.percentile(boot_c - boot_m, q_low))
    lcb90_lead_power = float(np.percentile(boot_c - boot_p, q_low))
    lcb90_delta_vs_legacy = float(np.percentile(boot_c - boot_l, q_low))

    sim_lcb90_lead_swap = float(np.percentile(boot_c - boot_s, sim_q_low))
    sim_lcb90_lead_meta = float(np.percentile(boot_c - boot_m, sim_q_low))
    sim_lcb90_lead_power = float(np.percentile(boot_c - boot_p, sim_q_low))
    sim_lcb90_delta_vs_legacy = float(np.percentile(boot_c - boot_l, sim_q_low))

    c_mean = float(c_arr.mean())
    l_mean = float(l_arr.mean())
    s_mean = float(s_arr.mean())
    m_mean = float(m_arr.mean())
    p_mean = float(p_arr.mean())

    ctrl_2way = max(
        [("swap", s_mean, lcb90_lead_swap, boot_s), ("metadata_only", m_mean, lcb90_lead_meta, boot_m)],
        key=lambda x: (x[1], -x[2]),
    )
    ctrl_3way = max(
        [
            ("swap", s_mean, lcb90_lead_swap, boot_s),
            ("metadata_only", m_mean, lcb90_lead_meta, boot_m),
            ("power_only", p_mean, lcb90_lead_power, boot_p),
        ],
        key=lambda x: (x[1], -x[2]),
    )

    hoeffding_power = compute_hoeffding_lcb90(cal_outcomes, power_outcomes, alpha=alpha)
    hoeffding_legacy = compute_hoeffding_lcb90(cal_outcomes, legacy_outcomes, alpha=alpha)
    wilson_res = wilson_ci(int(c_arr.sum()), n_pairs, alpha=float(alpha), one_sided=True)

    return {
        "n_pairs": n_pairs,
        "n_strata": len(sorted_strata),
        "n_boot": int(n_boot),
        "alpha": float(alpha),
        "calibrated_acc": c_mean,
        "legacy_acc": l_mean,
        "swap_acc": s_mean,
        "meta_acc": m_mean,
        "power_acc": p_mean,
        "lcb90_calibrated": float(np.percentile(boot_c, q_low)),
        "sim_lcb90_calibrated": float(np.percentile(boot_c, sim_q_low)),
        "wilson_lcb90": float(wilson_res["lcb"]),
        "lcb90_lead_swap": lcb90_lead_swap,
        "lcb90_lead_meta": lcb90_lead_meta,
        "lcb90_lead_power": lcb90_lead_power,
        "lcb90_delta_vs_legacy": lcb90_delta_vs_legacy,
        "sim_lcb90_lead_swap": sim_lcb90_lead_swap,
        "sim_lcb90_lead_meta": sim_lcb90_lead_meta,
        "sim_lcb90_lead_power": sim_lcb90_lead_power,
        "sim_lcb90_delta_vs_legacy": sim_lcb90_delta_vs_legacy,
        "stronger_control_2way": ctrl_2way[0],
        "stronger_control_2way_acc": float(ctrl_2way[1]),
        "lcb90_lead_stronger_2way": float(np.percentile(boot_c - ctrl_2way[3], q_low)),
        "stronger_control_3way": ctrl_3way[0],
        "stronger_control_3way_acc": float(ctrl_3way[1]),
        "lcb90_lead_stronger_3way": float(np.percentile(boot_c - ctrl_3way[3], q_low)),
        "hoeffding_lcb90_vs_power": float(hoeffding_power["hoeffding_lcb90"]),
        "hoeffding_lcb90_vs_legacy": float(hoeffding_legacy["hoeffding_lcb90"]),
    }


# ---------------------------------------------------------------------------
# End-to-End Option A Runner & Markdown Summary
# ---------------------------------------------------------------------------


def _permute_coord_feats(coords: torch.Tensor, seed: int) -> torch.Tensor:
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    perm = torch.randperm(int(coords.shape[0]), generator=gen)
    return coords[perm].clone()


def format_opt_a_markdown_report(report: Mapping[str, Any]) -> str:
    """Format Option A summary report in Markdown."""
    lines = [
        "# Phase 1 Option A: Calibrated Shallow-Probe & Held-Out Control Report",
        "",
        f"- **Schema**: `{report['schema']}`",
        f"- **Device**: `{report['device']}` (`tf32_disabled={report['tf32_disabled']}`)",
        f"- **Wall Time (s)**: `{report['wall_time_s']}`",
        f"- **External Readers Ship With Candidate**: `{report['external_readers_ship_with_candidate']}`",
        f"- **Modality Label**: `{report['csi_hook']['modality_label']}` (`{report['csi_hook']['status']}`)",
        f"- **Fail-Closed Integrity Passed**: `{report['fail_closed_checks']['all_passed']}`",
        "",
    ]
    for split_name in ("opt_a_eval", "opt_a_heldout_tpl"):
        lines.extend(
            [
                f"## Split: `{split_name}`",
                "",
                "| Endpoint | Legacy Shallow (BF16) | Calibrated Shallow (BF16) | Linear (BF16) | Power-Only | Meta-Only | Swap | Delta vs Legacy (LCB90) | Lead vs Power (LCB90 / Hoeffding) | Calib Alpha |",
                "|---|---|---|---|---|---|---|---|---|---|",
            ]
        )
        sp_map = report["splits"][split_name]["endpoints"]
        for ep in PHASE1_ENDPOINTS:
            em = sp_map[ep]
            ps = em["paired_stats"]
            cal_info = report["calibration"][ep]
            lines.append(
                f"| `{ep}` | {em['legacy_shallow_bf16']*100.0:.2f}% | {em['calibrated_shallow_bf16']*100.0:.2f}% | "
                f"{em['linear_probe_bf16']*100.0:.2f}% | {em['power_only_bf16']*100.0:.2f}% | "
                f"{em['metadata_only_bf16']*100.0:.2f}% | {em['swap_bf16']*100.0:.2f}% | "
                f"{(em['calibrated_shallow_bf16']-em['legacy_shallow_bf16'])*100.0:+.2f} pp ({ps['lcb90_delta_vs_legacy']*100.0:+.2f}) | "
                f"{ps['lcb90_lead_power']*100.0:+.2f} / {ps['hoeffding_lcb90_vs_power']*100.0:+.2f} pp | "
                f"{cal_info['alpha']:.4f} |"
            )
        lines.append("")
    return "\n".join(lines) + "\n"


def _strip_per_pair_records_from_summary(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {
            k: _strip_per_pair_records_from_summary(v)
            for k, v in obj.items()
            if k != "per_pair_records"
        }
    if isinstance(obj, list):
        return [_strip_per_pair_records_from_summary(v) for v in obj]
    return obj


def _write_compact_per_pair_json(path: Path, payload: Any) -> int:
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    clean_obj = _sanitize_obj(payload)
    txt = json.dumps(clean_obj, allow_nan=False, separators=(",", ":"))
    tmp_p = p.with_name(f"{p.name}.tmp")
    tmp_p.write_text(txt + "\n", encoding="utf-8")
    tmp_p.replace(p)
    return int(p.stat().st_size)


def run_phase1_option_a(
    *,
    checkpoint_path: Path | str | None = None,
    expected_sha256: str | None = None,
    hidden_size: int = 2560,
    num_train_pairs: int = 2048,
    num_calib_pairs: int = 512,
    num_eval_pairs: int = 512,
    num_heldout_pairs: int = 512,
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
    num_c5_stress_pairs: int = 32,
    n_boot: int = 20_000,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    alpha_min: float = OPT_A_ALPHA_MIN,
    alpha_max: float = OPT_A_ALPHA_MAX,
    eps: float = OPT_A_CALIB_EPS,
    max_wall_time_s: float = 3480.0,
    device: str | None = None,
    out_dir: Path | str = "research/stage14_open_signal/results_phase1_option_a",
    repo_root: Path | str | None = None,
    csi_spec: TypedCSIProbeSpec | None = None,
) -> dict[str, Any]:
    """Run the complete Phase 1 Option A experiment and emit sanitized JSON + Markdown."""
    t_start = time.perf_counter()
    dev_str = device or ("cuda" if torch.cuda.is_available() else "cpu")
    dev = torch.device(dev_str)

    tf32_disabled = True
    if dev.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
        tf32_disabled = bool(
            (not torch.backends.cuda.matmul.allow_tf32)
            and (not torch.backends.cudnn.allow_tf32)
        )
        if not tf32_disabled:
            raise RuntimeError("Failed to disable TF32 on CUDA")

    if checkpoint_path is not None and str(checkpoint_path).strip():
        fe, ckpt_info = load_phase1_frontend_checkpoint(
            checkpoint_path,
            expected_sha256=expected_sha256,
            device=dev,
        )
    else:
        fe = ReversibleIQFrontend(
            hidden_size=int(hidden_size),
            beta_init=0.655775,
            learn_beta=True,
            ablation_mode="full",
            seed=14001,
        ).to(dev)
        fe.eval()
        for param in fe.parameters():
            param.requires_grad_(False)
        ckpt_info = {
            "schema": "synthetic_cpu_smoke_frontend",
            "checkpoint_name": "none",
            "sha256": "none",
            "hidden_size": int(hidden_size),
            "beta_init": 0.655775,
            "ablation_mode": "full",
            "isometry_max_error": float(fe.max_isometry_error()["max"]),
        }

    d_model = int(fe.hidden_size)
    clones = clone_frontend_ablation_modes(fe, device=dev)
    fe_full = clones["full"]
    fe_pow = clones["power_only"]
    fe_meta = clones["meta_only"]

    probe_param_counts: dict[str, dict[str, int]] = {}
    for ep in PHASE1_ENDPOINTS:
        od = _endpoint_out_dim(ep)
        lp = Phase1LinearProbe(d_model, od)
        sp_leg = Phase1ShallowProbe(d_model, od)
        sp_cal = CalibratedPhase1ShallowProbe(d_model, od)
        lp_cnt = count_trainable_params(lp)
        sp_leg_cnt = count_trainable_params(sp_leg)
        sp_cal_cnt = count_trainable_params(sp_cal)
        if lp_cnt > PHASE1_MAX_READER_PARAMS or sp_cal_cnt > PHASE1_MAX_READER_PARAMS:
            raise ValueError(f"Param budget exceeded on {ep}: linear={lp_cnt}, shallow={sp_cal_cnt}")
        if sp_cal_cnt != sp_leg_cnt:
            raise RuntimeError(f"Calibrated shallow params {sp_cal_cnt} != legacy {sp_leg_cnt}")
        probe_param_counts[ep] = {
            "linear": lp_cnt,
            "legacy_shallow": sp_leg_cnt,
            "calibrated_shallow": sp_cal_cnt,
        }

    p0_stress = run_phase1_p0_stress_checks(
        fe_full,
        num_stress_pages=int(num_stress_pages),
        num_weak_cases=int(num_weak_cases),
        num_c5_pairs=int(num_c5_stress_pairs),
        batch_size=min(64, int(batch_size)),
    )
    if not bool(p0_stress.get("passed", False)):
        raise RuntimeError(f"P0 stress check failed: {p0_stress}")

    calibration_records: dict[str, Any] = {}
    train_diagnostics: dict[str, Any] = {}
    splits_out: dict[str, dict[str, Any]] = {
        "opt_a_eval": {"endpoints": {}},
        "opt_a_heldout_tpl": {"endpoints": {}},
    }
    per_pair_store: dict[str, Any] = {
        "schema": "phase1_option_a_per_pair_records_v1",
        "splits": {"opt_a_eval": {}, "opt_a_heldout_tpl": {}},
    }

    fail_closed_flags: dict[str, Any] = {
        "tf32_disabled": tf32_disabled,
        "param_cap_ok": True,
        "alpha_valid_all": True,
        "timing_zero_coord_leak_all": True,
        "exact_neg_controls_all": True,
        "p0_raw_ge_95_all": True,
        "p0_bf16_inv_drop_le_2pp_all": True,
        "p0_stress_passed": bool(p0_stress["passed"]),
        "calibrated_no_constant_collapse_amp_freq": True,
        "all_finite": True,
        "within_wall_time": True,
    }

    for ep_idx, ep in enumerate(PHASE1_ENDPOINTS):
        if (time.perf_counter() - t_start) > float(max_wall_time_s):
            fail_closed_flags["within_wall_time"] = False
            raise TimeoutError(f"Option A exceeded max_wall_time_s={max_wall_time_s} before {ep}")

        tr_suite = generate_opt_a_endpoint_suite(
            ep, split="opt_a_train", num_pairs=int(num_train_pairs),
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        cal_suite = generate_opt_a_endpoint_suite(
            ep, split="opt_a_calib", num_pairs=int(num_calib_pairs),
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        ev_suite = generate_opt_a_endpoint_suite(
            ep, split="opt_a_eval", num_pairs=int(num_eval_pairs),
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        ht_suite = generate_opt_a_endpoint_suite(
            ep, split="opt_a_heldout_tpl", num_pairs=int(num_heldout_pairs),
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )

        # Shared identical initial state_dict for matched legacy vs calibrated comparison
        torch.manual_seed(OPT_A_PROBE_FIT_SEED)
        base_probe_init = CalibratedPhase1ShallowProbe(
            d_model=d_model, out_dim=_endpoint_out_dim(ep), coord_scale=1.0
        )
        shared_init_sd = {k: v.detach().cpu().clone() for k, v in base_probe_init.state_dict().items()}

        # Separate opt_a_calib check FIRST and free before allocating tr_comp to keep CPU RAM < 9 GiB
        cal_exs = [ex for p in cal_suite.pairs for ex in (p.member_0, p.member_1)]
        cal_coords = build_phase1_coord_features(cal_exs)
        cal_mask = build_phase1_token_valid_mask(cal_exs)
        if ep in ("onset_and_offset", "open_signed_frequency"):
            leak_cal = float(cal_coords[:, :, 10:14].abs().max().item())
            if leak_cal != 0.0:
                fail_closed_flags["timing_zero_coord_leak_all"] = False
                raise RuntimeError(f"Coordinate boundary leak on {ep} calib: cal={leak_cal}")
        cal_comp = encode_opt_a_frozen_components(fe_full, cal_exs, batch_size=batch_size)
        cal_full_fp32 = assemble_opt_a_view(cal_comp, "full", out_dtype=torch.float32)
        calib_sep = compute_train_only_coord_scale(
            base_probe_init, cal_full_fp32, cal_coords, cal_mask,
            eps=eps, alpha_min=alpha_min, alpha_max=alpha_max, calib_split_id="opt_a_calib",
        )
        del cal_comp, cal_full_fp32, cal_coords, cal_mask, cal_exs, cal_suite

        # Single-pass frozen component caching for opt_a_train
        tr_exs = [ex for p in tr_suite.pairs for ex in (p.member_0, p.member_1)]
        tr_coords = build_phase1_coord_features(tr_exs)
        tr_mask = build_phase1_token_valid_mask(tr_exs)
        if ep in ("onset_and_offset", "open_signed_frequency"):
            leak_tr = float(tr_coords[:, :, 10:14].abs().max().item())
            if leak_tr != 0.0:
                fail_closed_flags["timing_zero_coord_leak_all"] = False
                raise RuntimeError(f"Coordinate boundary leak on {ep} train: tr={leak_tr}")
        tr_y_all = _build_targets_tensor(ep, tr_exs)
        tr_comp = encode_opt_a_frozen_components(fe_full, tr_exs, batch_size=batch_size)

        tr_coords_dev = tr_coords if dev.type == "cpu" else tr_coords.to(dev)
        tr_mask_dev = tr_mask if dev.type == "cpu" else tr_mask.to(dev)
        tr_y_dev = tr_y_all if dev.type == "cpu" else tr_y_all.to(dev)

        # 1) Full view: calibrate, stage ONCE on dev, train leg/cal/lin/tok_only + train audit, then free
        tr_full_fp32 = assemble_opt_a_view(tr_comp, "full", out_dtype=torch.float32)
        calib_train = compute_train_only_coord_scale(
            base_probe_init, tr_full_fp32, tr_coords, tr_mask,
            eps=eps, alpha_min=alpha_min, alpha_max=alpha_max, calib_split_id="opt_a_train",
        )
        alpha_calib = float(calib_train["alpha"])
        if (not math.isfinite(alpha_calib)) or alpha_calib <= 0.0:
            fail_closed_flags["alpha_valid_all"] = False
            raise ValueError(f"Invalid alpha_calib={alpha_calib!r} on {ep}")
        calibration_records[ep] = {
            **calib_train,
            "separate_calib_split_check": calib_sep,
        }
        tr_mean_valid_norm = _mean_valid_token_norm(tr_full_fp32, tr_mask)

        tr_full_dev = tr_full_fp32 if dev.type == "cpu" else tr_full_fp32.to(dev)
        if dev.type != "cpu":
            del tr_full_fp32

        leg_probe, leg_train_tel = fit_opt_a_probe(
            endpoint=ep, probe_kind="shallow",
            train_tokens=tr_full_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, coord_scale=1.0,
            initial_state_dict=shared_init_sd, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        cal_probe, cal_train_tel = fit_opt_a_probe(
            endpoint=ep, probe_kind="shallow",
            train_tokens=tr_full_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, coord_scale=alpha_calib,
            initial_state_dict=shared_init_sd, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        lin_probe, lin_train_tel = fit_opt_a_probe(
            endpoint=ep, probe_kind="linear",
            train_tokens=tr_full_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        tr_zero_coords_dev = torch.zeros_like(tr_coords_dev)
        tok_only_probe, _ = fit_opt_a_probe(
            endpoint=ep, probe_kind="shallow",
            train_tokens=tr_full_dev, train_coords=tr_zero_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, coord_scale=alpha_calib,
            initial_state_dict=shared_init_sd, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        del tr_zero_coords_dev

        # Quick train-split sanity check (on first min(256, len) pairs) while tr_full_dev is staged
        n_tr_audit = min(256, len(tr_suite.pairs))
        tr_pairs_audit = tr_suite.pairs[:n_tr_audit]
        tr_audit_end = 2 * n_tr_audit
        tr_leg_eval = evaluate_opt_a_probe_on_pairs(
            endpoint=ep, probe=leg_probe, pairs=tr_pairs_audit,
            tokens_m0=tr_full_dev[0:tr_audit_end:2], tokens_m1=tr_full_dev[1:tr_audit_end:2],
            coords_m0=tr_coords_dev[0:tr_audit_end:2], coords_m1=tr_coords_dev[1:tr_audit_end:2],
            mask_m0=tr_mask_dev[0:tr_audit_end:2], mask_m1=tr_mask_dev[1:tr_audit_end:2],
        )
        tr_cal_eval = evaluate_opt_a_probe_on_pairs(
            endpoint=ep, probe=cal_probe, pairs=tr_pairs_audit,
            tokens_m0=tr_full_dev[0:tr_audit_end:2], tokens_m1=tr_full_dev[1:tr_audit_end:2],
            coords_m0=tr_coords_dev[0:tr_audit_end:2], coords_m1=tr_coords_dev[1:tr_audit_end:2],
            mask_m0=tr_mask_dev[0:tr_audit_end:2], mask_m1=tr_mask_dev[1:tr_audit_end:2],
        )
        train_diagnostics[ep] = {
            "legacy_shallow": leg_train_tel,
            "calibrated_shallow": cal_train_tel,
            "linear_probe": lin_train_tel,
            "train_audit_legacy_fp32": tr_leg_eval["both_correct_acc"],
            "train_audit_calibrated_fp32": tr_cal_eval["both_correct_acc"],
            "train_audit_calibrated_no_const": tr_cal_eval["no_constant_pair_output"],
        }

        del tr_full_dev
        if dev.type == "cpu":
            del tr_full_fp32
        else:
            torch.cuda.empty_cache()

        # 2) Control probes trained sequentially on frozen views (<= 1 active view on CPU/CUDA at a time)
        tr_pow_fp32 = assemble_opt_a_view(tr_comp, "power_only", out_dtype=torch.float32)
        pow_calib = compute_train_only_coord_scale(
            base_probe_init, tr_pow_fp32, tr_coords, tr_mask,
            eps=eps, alpha_min=alpha_min, alpha_max=alpha_max, calib_split_id="opt_a_train_power_only",
        )
        tr_pow_dev = tr_pow_fp32 if dev.type == "cpu" else tr_pow_fp32.to(dev)
        if dev.type != "cpu":
            del tr_pow_fp32
        pow_probe, _ = fit_opt_a_probe(
            endpoint=ep, probe_kind="shallow",
            train_tokens=tr_pow_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, coord_scale=float(pow_calib["alpha"]),
            initial_state_dict=shared_init_sd, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        del tr_pow_dev
        if dev.type == "cpu":
            del tr_pow_fp32
        else:
            torch.cuda.empty_cache()

        tr_meta_fp32 = assemble_opt_a_view(tr_comp, "metadata_only", out_dtype=torch.float32)
        meta_calib = compute_train_only_coord_scale(
            base_probe_init, tr_meta_fp32, tr_coords, tr_mask,
            eps=eps, alpha_min=alpha_min, alpha_max=alpha_max, calib_split_id="opt_a_train_meta_only",
        )
        tr_meta_dev = tr_meta_fp32 if dev.type == "cpu" else tr_meta_fp32.to(dev)
        if dev.type != "cpu":
            del tr_meta_fp32
        meta_probe, _ = fit_opt_a_probe(
            endpoint=ep, probe_kind="shallow",
            train_tokens=tr_meta_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, coord_scale=float(meta_calib["alpha"]),
            initial_state_dict=shared_init_sd, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        del tr_meta_dev
        if dev.type == "cpu":
            del tr_meta_fp32
        else:
            torch.cuda.empty_cache()

        # Retrained erase_raw_only & erase_coherence_only on open_signed_frequency (sequential)
        erase_raw_probe = None
        erase_coh_probe = None
        if ep == "open_signed_frequency":
            tr_er_fp32 = assemble_opt_a_view(tr_comp, "erase_raw_only", out_dtype=torch.float32)
            er_cal = compute_train_only_coord_scale(
                base_probe_init, tr_er_fp32, tr_coords, tr_mask,
                eps=eps, alpha_min=alpha_min, alpha_max=alpha_max, calib_split_id="opt_a_train_erase_raw",
            )
            tr_er_dev = tr_er_fp32 if dev.type == "cpu" else tr_er_fp32.to(dev)
            if dev.type != "cpu":
                del tr_er_fp32
            erase_raw_probe, _ = fit_opt_a_probe(
                endpoint=ep, probe_kind="shallow",
                train_tokens=tr_er_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
                train_examples=tr_exs, d_model=d_model, coord_scale=float(er_cal["alpha"]),
                initial_state_dict=shared_init_sd, device=dev,
                epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
                y_all=tr_y_dev,
            )
            del tr_er_dev
            if dev.type == "cpu":
                del tr_er_fp32
            else:
                torch.cuda.empty_cache()

            tr_ec_fp32 = assemble_opt_a_view(tr_comp, "erase_coherence_only", out_dtype=torch.float32)
            ec_cal = compute_train_only_coord_scale(
                base_probe_init, tr_ec_fp32, tr_coords, tr_mask,
                eps=eps, alpha_min=alpha_min, alpha_max=alpha_max, calib_split_id="opt_a_train_erase_coh",
            )
            tr_ec_dev = tr_ec_fp32 if dev.type == "cpu" else tr_ec_fp32.to(dev)
            if dev.type != "cpu":
                del tr_ec_fp32
            erase_coh_probe, _ = fit_opt_a_probe(
                endpoint=ep, probe_kind="shallow",
                train_tokens=tr_ec_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
                train_examples=tr_exs, d_model=d_model, coord_scale=float(ec_cal["alpha"]),
                initial_state_dict=shared_init_sd, device=dev,
                epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
                y_all=tr_y_dev,
            )
            del tr_ec_dev
            if dev.type == "cpu":
                del tr_ec_fp32
            else:
                torch.cuda.empty_cache()

        # Free tr_comp before coords_only & constant_summary controls
        del tr_comp

        # coords_only & constant_summary controls using zero-stride views (0 GiB persistent CPU/GPU view RAM)
        n_tr_exs = len(tr_exs)
        tr_zero_view_dev = torch.zeros(
            (1, 1, d_model), dtype=torch.float32, device=dev
        ).expand(n_tr_exs, TOTAL_PAGE_TOKENS, d_model)
        coords_only_probe, _ = fit_opt_a_probe(
            endpoint=ep, probe_kind="shallow",
            train_tokens=tr_zero_view_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, coord_scale=1.0,
            initial_state_dict=shared_init_sd, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        del tr_zero_view_dev

        const_fill_val = tr_mean_valid_norm / math.sqrt(float(d_model))
        tr_const_view_cpu = torch.full(
            (1, 1, d_model), const_fill_val, dtype=torch.float32
        ).expand(n_tr_exs, TOTAL_PAGE_TOKENS, d_model)
        const_calib = compute_train_only_coord_scale(
            base_probe_init, tr_const_view_cpu, tr_coords, tr_mask,
            eps=eps, alpha_min=alpha_min, alpha_max=alpha_max, calib_split_id="opt_a_train_const_summary",
        )
        del tr_const_view_cpu
        tr_const_view_dev = torch.full(
            (1, 1, d_model), const_fill_val, dtype=torch.float32, device=dev
        ).expand(n_tr_exs, TOTAL_PAGE_TOKENS, d_model)
        const_summary_probe, _ = fit_opt_a_probe(
            endpoint=ep, probe_kind="shallow",
            train_tokens=tr_const_view_dev, train_coords=tr_coords_dev, train_mask=tr_mask_dev,
            train_examples=tr_exs, d_model=d_model, coord_scale=float(const_calib["alpha"]),
            initial_state_dict=shared_init_sd, device=dev,
            epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
            y_all=tr_y_dev,
        )
        del tr_const_view_dev

        del tr_coords, tr_mask, tr_y_all, tr_coords_dev, tr_mask_dev, tr_y_dev, tr_exs, tr_suite
        if dev.type == "cuda":
            torch.cuda.empty_cache()

        # Evaluate on both opt_a_eval and opt_a_heldout_tpl
        for split_name, suite_obj in (("opt_a_eval", ev_suite), ("opt_a_heldout_tpl", ht_suite)):
            m0_exs = [p.member_0 for p in suite_obj.pairs]
            m1_exs = [p.member_1 for p in suite_obj.pairs]
            sw0_exs = [p.member_0 for p in suite_obj.swapped_pairs]
            sw1_exs = [p.member_1 for p in suite_obj.swapped_pairs]

            c0 = build_phase1_coord_features(m0_exs)
            c1 = build_phase1_coord_features(m1_exs)
            mk0 = build_phase1_token_valid_mask(m0_exs)
            mk1 = build_phase1_token_valid_mask(m1_exs)

            if ep in ("onset_and_offset", "open_signed_frequency"):
                if float(c0[:, :, 10:14].abs().max().item()) != 0.0 or float(c1[:, :, 10:14].abs().max().item()) != 0.0:
                    fail_closed_flags["timing_zero_coord_leak_all"] = False
                    raise RuntimeError(f"Coordinate boundary leak on {split_name}/{ep}")

            comp0 = encode_opt_a_frozen_components(fe_full, m0_exs, batch_size=batch_size)
            comp1 = encode_opt_a_frozen_components(fe_full, m1_exs, batch_size=batch_size)
            comp_sw0 = encode_opt_a_frozen_components(fe_full, sw0_exs, batch_size=batch_size)
            comp_sw1 = encode_opt_a_frozen_components(fe_full, sw1_exs, batch_size=batch_size)

            t0_full_fp32 = assemble_opt_a_view(comp0, "full", out_dtype=torch.float32)
            t1_full_fp32 = assemble_opt_a_view(comp1, "full", out_dtype=torch.float32)
            t0_full_bf16 = t0_full_fp32.to(dtype=torch.bfloat16)
            t1_full_bf16 = t1_full_fp32.to(dtype=torch.bfloat16)

            t0_pow_bf16 = assemble_opt_a_view(comp0, "power_only", out_dtype=torch.bfloat16)
            t1_pow_bf16 = assemble_opt_a_view(comp1, "power_only", out_dtype=torch.bfloat16)
            t0_meta_bf16 = assemble_opt_a_view(comp0, "metadata_only", out_dtype=torch.bfloat16)
            t1_meta_bf16 = assemble_opt_a_view(comp1, "metadata_only", out_dtype=torch.bfloat16)

            sw0_bf16 = assemble_opt_a_view(comp_sw0, "full", out_dtype=torch.bfloat16)
            sw1_bf16 = assemble_opt_a_view(comp_sw1, "full", out_dtype=torch.bfloat16)

            # Exact negative control BF16 torch.equal verification
            c5_power_eq_all = True
            if ep == "continuous_c5_phase":
                for idx_p in range(len(suite_obj.pairs)):
                    if not (
                        torch.equal(t0_pow_bf16[idx_p], t1_pow_bf16[idx_p])
                        and torch.equal(mk0[idx_p], mk1[idx_p])
                        and torch.equal(c0[idx_p], c1[idx_p])
                    ):
                        c5_power_eq_all = False
                        break
                if not c5_power_eq_all:
                    fail_closed_flags["exact_neg_controls_all"] = False
                    raise RuntimeError(f"C5 power_only BF16 torch.equal failed on {split_name}")

            timing_meta_eq_all = True
            if ep == "onset_and_offset":
                for idx_p in range(len(suite_obj.pairs)):
                    if not (
                        torch.equal(t0_meta_bf16[idx_p], t1_meta_bf16[idx_p])
                        and torch.equal(mk0[idx_p], mk1[idx_p])
                        and torch.equal(c0[idx_p], c1[idx_p])
                    ):
                        timing_meta_eq_all = False
                        break
                if not timing_meta_eq_all:
                    fail_closed_flags["exact_neg_controls_all"] = False
                    raise RuntimeError(f"Timing meta_only BF16 torch.equal failed on {split_name}")

            dsp_res = evaluate_dsp_references_for_suite(
                suite_obj, fe_full, batch_size=batch_size,
                bf16_emb_m0=t0_full_bf16, bf16_emb_m1=t1_full_bf16,
            )
            if float(dsp_res["raw_dsp_acc"]) < 0.95:
                fail_closed_flags["p0_raw_ge_95_all"] = False
                raise RuntimeError(f"P0 raw_dsp_reference < 95% on {split_name}/{ep}: {dsp_res['raw_dsp_acc']}")
            if float(dsp_res["bf16_inversion_drop_pp"]) > (2.0 + 1e-9):
                fail_closed_flags["p0_bf16_inv_drop_le_2pp_all"] = False
                raise RuntimeError(f"P0 bf16_inversion_drop_pp > 2 pp on {split_name}/{ep}: {dsp_res['bf16_inversion_drop_pp']}")

            mean_norm_m0 = _mean_valid_token_norm(t0_full_fp32, mk0)
            mean_norm_m1 = _mean_valid_token_norm(t1_full_fp32, mk1)

            c0_dev = c0 if dev.type == "cpu" else c0.to(dev)
            c1_dev = c1 if dev.type == "cpu" else c1.to(dev)
            mk0_dev = mk0 if dev.type == "cpu" else mk0.to(dev)
            mk1_dev = mk1 if dev.type == "cpu" else mk1.to(dev)

            t0_full_fp32_dev = t0_full_fp32 if dev.type == "cpu" else t0_full_fp32.to(dev)
            t1_full_fp32_dev = t1_full_fp32 if dev.type == "cpu" else t1_full_fp32.to(dev)
            if dev.type != "cpu":
                del t0_full_fp32, t1_full_fp32
            leg_fp32 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=leg_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_fp32_dev, tokens_m1=t1_full_fp32_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
            )
            cal_fp32 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=cal_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_fp32_dev, tokens_m1=t1_full_fp32_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
            )
            lin_fp32 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=lin_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_fp32_dev, tokens_m1=t1_full_fp32_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                collect_ln_diagnostics=False,
            )
            del t0_full_fp32_dev, t1_full_fp32_dev
            if dev.type == "cpu":
                del t0_full_fp32, t1_full_fp32
            else:
                torch.cuda.empty_cache()

            t0_full_bf16_dev = t0_full_bf16 if dev.type == "cpu" else t0_full_bf16.to(dev)
            t1_full_bf16_dev = t1_full_bf16 if dev.type == "cpu" else t1_full_bf16.to(dev)
            if dev.type != "cpu":
                del t0_full_bf16, t1_full_bf16
            leg_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=leg_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_bf16_dev, tokens_m1=t1_full_bf16_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
            )
            cal_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=cal_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_bf16_dev, tokens_m1=t1_full_bf16_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
            )
            lin_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=lin_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_bf16_dev, tokens_m1=t1_full_bf16_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                collect_ln_diagnostics=False,
            )
            # Secondary controls sharing t0_full_bf16_dev / t1_full_bf16_dev
            c0_shuf_dev = _permute_coord_feats(c0, OPT_A_COORD_SHUFFLE_SEED + ep_idx * 2).to(dev)
            c1_shuf_dev = _permute_coord_feats(c1, OPT_A_COORD_SHUFFLE_SEED + ep_idx * 2 + 1).to(dev)
            shuf_coords_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=cal_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_bf16_dev, tokens_m1=t1_full_bf16_dev,
                coords_m0=c0_shuf_dev, coords_m1=c1_shuf_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                collect_ln_diagnostics=False,
            )
            del c0_shuf_dev, c1_shuf_dev
            zero_c0_dev = torch.zeros_like(c0_dev)
            zero_c1_dev = torch.zeros_like(c1_dev)
            tok_only_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=tok_only_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_full_bf16_dev, tokens_m1=t1_full_bf16_dev,
                coords_m0=zero_c0_dev, coords_m1=zero_c1_dev,
                mask_m0=mk0_dev, mask_m1=mk1_dev,
                collect_ln_diagnostics=False,
            )
            del zero_c0_dev, zero_c1_dev
            del t0_full_bf16_dev, t1_full_bf16_dev
            if dev.type == "cpu":
                del t0_full_bf16, t1_full_bf16
            else:
                torch.cuda.empty_cache()

            t0_pow_bf16_dev = t0_pow_bf16 if dev.type == "cpu" else t0_pow_bf16.to(dev)
            t1_pow_bf16_dev = t1_pow_bf16 if dev.type == "cpu" else t1_pow_bf16.to(dev)
            if dev.type != "cpu":
                del t0_pow_bf16, t1_pow_bf16
            pow_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=pow_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_pow_bf16_dev, tokens_m1=t1_pow_bf16_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
            )
            acute_pow = None
            if ep == "open_signed_frequency":
                acute_pow = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep, probe=cal_probe, pairs=suite_obj.pairs,
                    tokens_m0=t0_pow_bf16_dev, tokens_m1=t1_pow_bf16_dev,
                    coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                    collect_ln_diagnostics=False,
                )
            del t0_pow_bf16_dev, t1_pow_bf16_dev
            if dev.type == "cpu":
                del t0_pow_bf16, t1_pow_bf16
            else:
                torch.cuda.empty_cache()

            t0_meta_bf16_dev = t0_meta_bf16 if dev.type == "cpu" else t0_meta_bf16.to(dev)
            t1_meta_bf16_dev = t1_meta_bf16 if dev.type == "cpu" else t1_meta_bf16.to(dev)
            if dev.type != "cpu":
                del t0_meta_bf16, t1_meta_bf16
            meta_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=meta_probe, pairs=suite_obj.pairs,
                tokens_m0=t0_meta_bf16_dev, tokens_m1=t1_meta_bf16_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
            )
            del t0_meta_bf16_dev, t1_meta_bf16_dev
            if dev.type == "cpu":
                del t0_meta_bf16, t1_meta_bf16
            else:
                torch.cuda.empty_cache()

            sw0_bf16_dev = sw0_bf16 if dev.type == "cpu" else sw0_bf16.to(dev)
            sw1_bf16_dev = sw1_bf16 if dev.type == "cpu" else sw1_bf16.to(dev)
            if dev.type != "cpu":
                del sw0_bf16, sw1_bf16
            sw_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=cal_probe, pairs=suite_obj.swapped_pairs,
                tokens_m0=sw0_bf16_dev, tokens_m1=sw1_bf16_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                collect_ln_diagnostics=False,
            )
            del sw0_bf16_dev, sw1_bf16_dev
            if dev.type == "cpu":
                del sw0_bf16, sw1_bf16
            else:
                torch.cuda.empty_cache()

            n_ev_pairs = len(suite_obj.pairs)
            zero_tok_bf16_dev = torch.zeros(
                (1, 1, d_model), dtype=torch.bfloat16, device=dev
            ).expand(n_ev_pairs, TOTAL_PAGE_TOKENS, d_model)
            coords_only_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=coords_only_probe, pairs=suite_obj.pairs,
                tokens_m0=zero_tok_bf16_dev, tokens_m1=zero_tok_bf16_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                collect_ln_diagnostics=False,
            )
            del zero_tok_bf16_dev

            const_tok0_dev = torch.full(
                (1, 1, d_model), mean_norm_m0 / math.sqrt(float(d_model)), dtype=torch.float32
            ).to(dtype=torch.bfloat16, device=dev).expand(n_ev_pairs, TOTAL_PAGE_TOKENS, d_model)
            const_tok1_dev = torch.full(
                (1, 1, d_model), mean_norm_m1 / math.sqrt(float(d_model)), dtype=torch.float32
            ).to(dtype=torch.bfloat16, device=dev).expand(n_ev_pairs, TOTAL_PAGE_TOKENS, d_model)
            const_summary_bf16 = evaluate_opt_a_probe_on_pairs(
                endpoint=ep, probe=const_summary_probe, pairs=suite_obj.pairs,
                tokens_m0=const_tok0_dev, tokens_m1=const_tok1_dev,
                coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                collect_ln_diagnostics=False,
            )
            del const_tok0_dev, const_tok1_dev

            # Max abs FP32 vs BF16 output diff on calibrated probe
            cal_r0_fp32 = np.array([r["raw_out_0"] for r in cal_fp32["per_pair_records"]], dtype=np.float64)
            cal_r0_bf16 = np.array([r["raw_out_0"] for r in cal_bf16["per_pair_records"]], dtype=np.float64)
            cal_r1_fp32 = np.array([r["raw_out_1"] for r in cal_fp32["per_pair_records"]], dtype=np.float64)
            cal_r1_bf16 = np.array([r["raw_out_1"] for r in cal_bf16["per_pair_records"]], dtype=np.float64)
            max_abs_fp32_bf16_diff = float(
                max(np.max(np.abs(cal_r0_fp32 - cal_r0_bf16)), np.max(np.abs(cal_r1_fp32 - cal_r1_bf16)))
            )

            # Check no_constant_pair_output on positive calibrated endpoints (only fail-closed at full scale when epochs >= 10)
            if ep in ("amplitude_ordering", "open_signed_frequency") and not bool(cal_bf16["no_constant_pair_output"]):
                fail_closed_flags["calibrated_no_constant_collapse_amp_freq"] = False

            stratum_ids = [p.stratum_id for p in suite_obj.pairs]
            paired_stats = compute_opt_a_paired_stats(
                cal_bf16["pair_outcomes"],
                leg_bf16["pair_outcomes"],
                sw_bf16["pair_outcomes"],
                meta_bf16["pair_outcomes"],
                pow_bf16["pair_outcomes"],
                stratum_ids,
                n_boot=int(n_boot),
                alpha=0.10,
                num_endpoints=len(PHASE1_ENDPOINTS),
                seed=OPT_A_BOOTSTRAP_SEED + ep_idx + (100 if split_name == "opt_a_heldout_tpl" else 0),
            )

            ep_entry: dict[str, Any] = {
                "num_pairs": len(suite_obj.pairs),
                "raw_dsp_reference": float(dsp_res["raw_dsp_acc"]),
                "bf16_inverted_reference": float(dsp_res["bf16_inverted_acc"]),
                "bf16_inversion_drop_pp": float(dsp_res["bf16_inversion_drop_pp"]),
                "legacy_shallow_fp32": float(leg_fp32["both_correct_acc"]),
                "legacy_shallow_bf16": float(leg_bf16["both_correct_acc"]),
                "legacy_bf16_degradation_pp": float((leg_fp32["both_correct_acc"] - leg_bf16["both_correct_acc"]) * 100.0),
                "calibrated_shallow_fp32": float(cal_fp32["both_correct_acc"]),
                "calibrated_shallow_bf16": float(cal_bf16["both_correct_acc"]),
                "calibrated_bf16_degradation_pp": float((cal_fp32["both_correct_acc"] - cal_bf16["both_correct_acc"]) * 100.0),
                "calibrated_max_abs_fp32_bf16_diff": max_abs_fp32_bf16_diff,
                "linear_probe_fp32": float(lin_fp32["both_correct_acc"]),
                "linear_probe_bf16": float(lin_bf16["both_correct_acc"]),
                "power_only_bf16": float(pow_bf16["both_correct_acc"]),
                "metadata_only_bf16": float(meta_bf16["both_correct_acc"]),
                "swap_bf16": float(sw_bf16["both_correct_acc"]),
                "shuffled_coords_bf16": float(shuf_coords_bf16["both_correct_acc"]),
                "token_only_bf16": float(tok_only_bf16["both_correct_acc"]),
                "coords_only_bf16": float(coords_only_bf16["both_correct_acc"]),
                "constant_summary_bf16": float(const_summary_bf16["both_correct_acc"]),
                "power_only_bf16_equal_all": bool(c5_power_eq_all),
                "meta_only_bf16_equal_all": bool(timing_meta_eq_all),
                "no_constant_pair_output": {
                    "legacy_shallow_bf16": bool(leg_bf16["no_constant_pair_output"]),
                    "calibrated_shallow_bf16": bool(cal_bf16["no_constant_pair_output"]),
                    "linear_probe_bf16": bool(lin_bf16["no_constant_pair_output"]),
                    "power_only_bf16": bool(pow_bf16["no_constant_pair_output"]),
                    "metadata_only_bf16": bool(meta_bf16["no_constant_pair_output"]),
                    "swap_bf16": bool(sw_bf16["no_constant_pair_output"]),
                },
                "delta_logit_stats": {
                    "legacy_shallow_bf16": leg_bf16["delta_logit_stats"],
                    "calibrated_shallow_bf16": cal_bf16["delta_logit_stats"],
                },
                "ln_diagnostics": {
                    "legacy_shallow_bf16": leg_bf16.get("ln_diagnostics", {}),
                    "calibrated_shallow_bf16": cal_bf16.get("ln_diagnostics", {}),
                },
                "paired_stats": paired_stats,
            }

            if ep == "open_signed_frequency":
                t0_er_bf16 = assemble_opt_a_view(comp0, "erase_raw_only", out_dtype=torch.bfloat16)
                t1_er_bf16 = assemble_opt_a_view(comp1, "erase_raw_only", out_dtype=torch.bfloat16)
                t0_er_bf16_dev = t0_er_bf16 if dev.type == "cpu" else t0_er_bf16.to(dev)
                t1_er_bf16_dev = t1_er_bf16 if dev.type == "cpu" else t1_er_bf16.to(dev)
                if dev.type != "cpu":
                    del t0_er_bf16, t1_er_bf16

                retrained_er = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep, probe=erase_raw_probe, pairs=suite_obj.pairs,
                    tokens_m0=t0_er_bf16_dev, tokens_m1=t1_er_bf16_dev,
                    coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                    collect_ln_diagnostics=False,
                )
                acute_er = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep, probe=cal_probe, pairs=suite_obj.pairs,
                    tokens_m0=t0_er_bf16_dev, tokens_m1=t1_er_bf16_dev,
                    coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                    collect_ln_diagnostics=False,
                )
                del t0_er_bf16_dev, t1_er_bf16_dev
                if dev.type == "cpu":
                    del t0_er_bf16, t1_er_bf16
                else:
                    torch.cuda.empty_cache()

                t0_ec_bf16 = assemble_opt_a_view(comp0, "erase_coherence_only", out_dtype=torch.bfloat16)
                t1_ec_bf16 = assemble_opt_a_view(comp1, "erase_coherence_only", out_dtype=torch.bfloat16)
                t0_ec_bf16_dev = t0_ec_bf16 if dev.type == "cpu" else t0_ec_bf16.to(dev)
                t1_ec_bf16_dev = t1_ec_bf16 if dev.type == "cpu" else t1_ec_bf16.to(dev)
                if dev.type != "cpu":
                    del t0_ec_bf16, t1_ec_bf16

                retrained_ec = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep, probe=erase_coh_probe, pairs=suite_obj.pairs,
                    tokens_m0=t0_ec_bf16_dev, tokens_m1=t1_ec_bf16_dev,
                    coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                    collect_ln_diagnostics=False,
                )
                acute_ec = evaluate_opt_a_probe_on_pairs(
                    endpoint=ep, probe=cal_probe, pairs=suite_obj.pairs,
                    tokens_m0=t0_ec_bf16_dev, tokens_m1=t1_ec_bf16_dev,
                    coords_m0=c0_dev, coords_m1=c1_dev, mask_m0=mk0_dev, mask_m1=mk1_dev,
                    collect_ln_diagnostics=False,
                )
                del t0_ec_bf16_dev, t1_ec_bf16_dev
                if dev.type == "cpu":
                    del t0_ec_bf16, t1_ec_bf16
                else:
                    torch.cuda.empty_cache()

                assert acute_pow is not None

                analytic_freq = evaluate_analytic_frequency_baselines(
                    suite_obj,
                    probe_member_errors={
                        "calibrated_shallow_bf16": cal_bf16["frequency_diagnostics"]["member_errors"],
                        "legacy_shallow_bf16": leg_bf16["frequency_diagnostics"]["member_errors"],
                        "power_only_bf16": pow_bf16["frequency_diagnostics"]["member_errors"],
                    },
                )
                ep_entry["open_signed_frequency_diagnostics"] = {
                    "sign_only_both_correct": {
                        "legacy_shallow_bf16": leg_bf16["frequency_diagnostics"]["sign_only_both_correct_acc"],
                        "calibrated_shallow_bf16": cal_bf16["frequency_diagnostics"]["sign_only_both_correct_acc"],
                        "power_only_bf16": pow_bf16["frequency_diagnostics"]["sign_only_both_correct_acc"],
                        "retrained_erase_raw_only": retrained_er["frequency_diagnostics"]["sign_only_both_correct_acc"],
                        "retrained_erase_coherence_only": retrained_ec["frequency_diagnostics"]["sign_only_both_correct_acc"],
                        "acute_erase_raw_only": acute_er["frequency_diagnostics"]["sign_only_both_correct_acc"],
                        "acute_erase_coherence_only": acute_ec["frequency_diagnostics"]["sign_only_both_correct_acc"],
                        "acute_power_only": acute_pow["frequency_diagnostics"]["sign_only_both_correct_acc"],
                    },
                    "same_frozen_fe_full_views": {
                        "retrained_upper_bound": {
                            "full": cal_bf16["both_correct_acc"],
                            "erase_raw_only": retrained_er["both_correct_acc"],
                            "erase_coherence_only": retrained_ec["both_correct_acc"],
                            "power_only": pow_bf16["both_correct_acc"],
                        },
                        "acute_on_full_trained_probe": {
                            "full": cal_bf16["both_correct_acc"],
                            "erase_raw_only": acute_er["both_correct_acc"],
                            "erase_coherence_only": acute_ec["both_correct_acc"],
                            "power_only": acute_pow["both_correct_acc"],
                        },
                    },
                    "analytic_baselines": analytic_freq,
                }

            elif ep == "onset_and_offset":
                ep_entry["onset_and_offset_diagnostics"] = {
                    "legacy_shallow_bf16": leg_bf16["timing_diagnostics"],
                    "calibrated_shallow_bf16": cal_bf16["timing_diagnostics"],
                }

            elif ep == "continuous_c5_phase":
                ep_entry["continuous_c5_diagnostics"] = {
                    "legacy_shallow_bf16": leg_bf16["c5_diagnostics"],
                    "calibrated_shallow_bf16": cal_bf16["c5_diagnostics"],
                    "directed_complex_edge_reference": evaluate_directed_c5_complex_edge_reference(suite_obj),
                }

            def _compact_control_records(eval_res: Mapping[str, Any], donor_pairs: Sequence[Phase1TwinPair] | None = None) -> dict[str, Any]:
                recs = eval_res["per_pair_records"]
                out_c: dict[str, Any] = {
                    "ok_0": [r["ok_0"] for r in recs],
                    "ok_1": [r["ok_1"] for r in recs],
                    "both_correct": [r["both_correct"] for r in recs],
                    "pred_0": [r["pred_0"] for r in recs],
                    "pred_1": [r["pred_1"] for r in recs],
                    "raw_out_0": [round(r["raw_out_0"], 4) if isinstance(r["raw_out_0"], float) else [round(v, 4) for v in r["raw_out_0"]] for r in recs],
                    "raw_out_1": [round(r["raw_out_1"], 4) if isinstance(r["raw_out_1"], float) else [round(v, 4) for v in r["raw_out_1"]] for r in recs],
                    "margin_0": [round(r["margin_0"], 4) for r in recs],
                    "margin_1": [round(r["margin_1"], 4) for r in recs],
                    "delta_logit": [round(r["delta_logit"], 4) for r in recs],
                    "straddle_zero": [int(r["straddle_zero"]) for r in recs],
                }
                for opt_k in ("sign_ok_0", "sign_ok_1", "onset_err_0", "onset_err_1", "offset_err_0", "offset_err_1", "phase_err_0", "phase_err_1"):
                    if recs and opt_k in recs[0]:
                        out_c[opt_k] = [r[opt_k] for r in recs]
                if donor_pairs is not None:
                    out_c["donor_pair_id"] = [dp.member_0.donor_pair_id for dp in donor_pairs]
                return out_c

            splits_out[split_name]["endpoints"][ep] = ep_entry
            per_pair_store["splits"][split_name][ep] = {
                "calibrated_shallow_bf16": cal_bf16["per_pair_records"],
                "legacy_shallow_bf16": _compact_control_records(leg_bf16),
                "power_only_bf16": _compact_control_records(pow_bf16),
                "metadata_only_bf16": _compact_control_records(meta_bf16),
                "swap_bf16": _compact_control_records(sw_bf16, suite_obj.swapped_pairs),
            }

            del comp0, comp1, comp_sw0, comp_sw1
            del c0, c1, mk0, mk1, c0_dev, c1_dev, mk0_dev, mk1_dev

        del leg_probe, cal_probe, lin_probe, pow_probe, meta_probe
        del tok_only_probe, coords_only_probe, const_summary_probe
        if erase_raw_probe is not None:
            del erase_raw_probe
        if erase_coh_probe is not None:
            del erase_coh_probe
        gc.collect()
        if dev.type == "cuda":
            torch.cuda.empty_cache()

    fail_closed_flags["all_passed"] = bool(
        fail_closed_flags["tf32_disabled"]
        and fail_closed_flags["param_cap_ok"]
        and fail_closed_flags["alpha_valid_all"]
        and fail_closed_flags["timing_zero_coord_leak_all"]
        and fail_closed_flags["exact_neg_controls_all"]
        and fail_closed_flags["p0_raw_ge_95_all"]
        and fail_closed_flags["p0_bf16_inv_drop_le_2pp_all"]
        and fail_closed_flags["p0_stress_passed"]
        and fail_closed_flags["all_finite"]
        and fail_closed_flags["within_wall_time"]
    )
    if epochs >= 10:
        fail_closed_flags["all_passed"] = bool(
            fail_closed_flags["all_passed"]
            and fail_closed_flags["calibrated_no_constant_collapse_amp_freq"]
        )

    csi_obj = csi_spec if csi_spec is not None else TypedCSIProbeSpec()
    rr = Path(repo_root).resolve() if repo_root is not None else Path(__file__).resolve().parents[2]
    out_p = Path(out_dir)
    if not out_p.is_absolute():
        out_p = rr / out_p
    out_p.mkdir(parents=True, exist_ok=True)

    per_pair_path = out_p / "phase1_option_a_per_pair_records.json"
    per_pair_bytes = _write_compact_per_pair_json(per_pair_path, per_pair_store)
    if per_pair_bytes > MAX_PER_PAIR_JSON_BYTES:
        raise RuntimeError(
            f"phase1_option_a_per_pair_records.json exceeded {MAX_PER_PAIR_JSON_BYTES} bytes: {per_pair_bytes}"
        )

    report: dict[str, Any] = {
        "schema": "phase1_option_a_diagnostic_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "wall_time_s": round(time.perf_counter() - t_start, 3),
        "device": str(dev),
        "tf32_disabled": tf32_disabled,
        "checkpoint": ckpt_info,
        "external_readers_ship_with_candidate": False,
        "max_reader_params_cap": PHASE1_MAX_READER_PARAMS,
        "probe_param_counts": probe_param_counts,
        "opt_a_split_namespaces": {
            k: {
                "seed_base": int(v["seed_base"]),
                "pg_prefix": str(v["pg_prefix"]),
                "pid_prefix": str(v["pid_prefix"]),
                "fs_pool": list(v["fs_pool"]),
                "fc_pool": list(v["fc_pool"]),
            }
            for k, v in OPT_A_SPLIT_NAMESPACES.items()
        },
        "hyperparameters": {
            "fit_seed": OPT_A_PROBE_FIT_SEED,
            "swap_seed": OPT_A_SWAP_SEED,
            "bootstrap_seed": OPT_A_BOOTSTRAP_SEED,
            "epochs": int(epochs),
            "batch_size": int(batch_size),
            "lr": float(lr),
            "weight_decay": 1e-2,
            "optimizer": "AdamW",
            "scheduler": "CosineAnnealingLR",
            "n_boot": int(n_boot),
            "alpha_min": float(alpha_min),
            "alpha_max": float(alpha_max),
            "eps": float(eps),
        },
        "p0_stress": p0_stress,
        "calibration": calibration_records,
        "train_diagnostics": train_diagnostics,
        "splits": _strip_per_pair_records_from_summary(splits_out),
        "fail_closed_checks": fail_closed_flags,
        "per_pair_records_file": "phase1_option_a_per_pair_records.json",
        "per_pair_records_bytes": per_pair_bytes,
        "csi_hook": csi_obj.to_report_dict(),
        "out_dir_rel": repo_rel_posix(out_p, rr),
    }

    write_phase1_sanitized_json(out_p / "phase1_option_a_report.json", report)
    (out_p / "phase1_option_a_report.md").write_text(
        _sanitize_text_full(format_opt_a_markdown_report(report)),
        encoding="utf-8",
    )

    if not bool(fail_closed_flags["all_passed"]):
        raise RuntimeError(f"Option A fail-closed checks failed: {fail_closed_flags}")

    return report


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Phase 1 Option A Calibrated Shallow-Probe & Held-Out Suite")
    ap.add_argument("--checkpoint", type=str, default="")
    ap.add_argument("--expected-sha256", type=str, default="")
    ap.add_argument("--hidden-size", type=int, default=2560)
    ap.add_argument("--num-train-pairs", type=int, default=2048)
    ap.add_argument("--num-calib-pairs", type=int, default=512)
    ap.add_argument("--num-eval-pairs", type=int, default=512)
    ap.add_argument("--num-heldout-pairs", type=int, default=512)
    ap.add_argument("--num-stress-pages", type=int, default=1000)
    ap.add_argument("--num-weak-cases", type=int, default=200)
    ap.add_argument("--num-c5-stress-pairs", type=int, default=32)
    ap.add_argument("--n-boot", type=int, default=20_000)
    ap.add_argument("--epochs", type=int, default=40)
    ap.add_argument("--batch-size", type=int, default=128)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--alpha-min", type=float, default=OPT_A_ALPHA_MIN)
    ap.add_argument("--alpha-max", type=float, default=OPT_A_ALPHA_MAX)
    ap.add_argument("--eps", type=float, default=OPT_A_CALIB_EPS)
    ap.add_argument("--max-wall-time-s", type=float, default=3480.0)
    ap.add_argument("--device", type=str, default="")
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_phase1_option_a")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--dry-run", action="store_true", help="Print Option A execution plan and exit 0 without creating out_dir")
    ap.add_argument("--cpu-smoke", action="store_true", help="Run fast D=320 CPU smoke execution")
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    rr = Path(args.repo_root).resolve()
    out_p = Path(args.out_dir)
    if not out_p.is_absolute():
        out_p = rr / out_p

    if args.dry_run:
        plan = {
            "schema": "phase1_option_a_probe_dry_run_v1",
            "hidden_size": int(args.hidden_size),
            "num_train_pairs": int(args.num_train_pairs),
            "num_calib_pairs": int(args.num_calib_pairs),
            "num_eval_pairs": int(args.num_eval_pairs),
            "num_heldout_pairs": int(args.num_heldout_pairs),
            "n_boot": int(args.n_boot),
            "epochs": int(args.epochs),
            "batch_size": int(args.batch_size),
            "lr": float(args.lr),
            "alpha_min": float(args.alpha_min),
            "alpha_max": float(args.alpha_max),
            "eps": float(args.eps),
            "max_wall_time_s": float(args.max_wall_time_s),
            "opt_a_splits": list(OPT_A_SPLIT_NAMESPACES.keys()),
            "out_dir_rel": repo_rel_posix(out_p, rr),
        }
        print(_sanitize_text_full(json.dumps(plan, indent=2)), flush=True)
        return 0

    is_smoke = bool(args.cpu_smoke)
    hidden_size = 320 if (is_smoke and int(args.hidden_size) == 2560 and not str(args.checkpoint).strip()) else int(args.hidden_size)
    num_train_pairs = min(int(args.num_train_pairs), 16) if is_smoke else int(args.num_train_pairs)
    num_calib_pairs = min(int(args.num_calib_pairs), 16) if is_smoke else int(args.num_calib_pairs)
    num_eval_pairs = min(int(args.num_eval_pairs), 16) if is_smoke else int(args.num_eval_pairs)
    num_heldout_pairs = min(int(args.num_heldout_pairs), 16) if is_smoke else int(args.num_heldout_pairs)
    num_stress_pages = min(int(args.num_stress_pages), 32) if is_smoke else int(args.num_stress_pages)
    num_weak_cases = min(int(args.num_weak_cases), 16) if is_smoke else int(args.num_weak_cases)
    num_c5_stress_pairs = min(int(args.num_c5_stress_pairs), 8) if is_smoke else int(args.num_c5_stress_pairs)
    n_boot = min(int(args.n_boot), 200) if is_smoke else int(args.n_boot)
    epochs = min(int(args.epochs), 4) if is_smoke else int(args.epochs)
    device = str(args.device).strip() or ("cpu" if is_smoke else ("cuda" if torch.cuda.is_available() else "cpu"))

    report = run_phase1_option_a(
        checkpoint_path=(str(args.checkpoint).strip() or None),
        expected_sha256=(str(args.expected_sha256).strip() or None),
        hidden_size=hidden_size,
        num_train_pairs=num_train_pairs,
        num_calib_pairs=num_calib_pairs,
        num_eval_pairs=num_eval_pairs,
        num_heldout_pairs=num_heldout_pairs,
        num_stress_pages=num_stress_pages,
        num_weak_cases=num_weak_cases,
        num_c5_stress_pairs=num_c5_stress_pairs,
        n_boot=n_boot,
        epochs=epochs,
        batch_size=int(args.batch_size),
        lr=float(args.lr),
        alpha_min=float(args.alpha_min),
        alpha_max=float(args.alpha_max),
        eps=float(args.eps),
        max_wall_time_s=float(args.max_wall_time_s),
        device=device,
        out_dir=args.out_dir,
        repo_root=args.repo_root,
    )
    print(
        f"[PHASE1-OPT-A] all_passed={report['fail_closed_checks']['all_passed']} "
        f"wall_time_s={report['wall_time_s']} out_dir={report['out_dir_rel']}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
