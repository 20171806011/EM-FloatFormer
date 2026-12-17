"""Phase 2 Self-Supervised Pretraining Data, Disjoint Namespaces & Clean 80/20 Real-RF Mixer.

CPU-import-safe (zero modal / transformers / peft / fla / scripts imports).
Implements:
  1. Disjoint ``PHASE2_SSL_NAMESPACES`` (``phase2_ssl_train``, ``phase2_ssl_calib``,
     ``phase2_ssl_dev``) verified via ``verify_multi_split_zero_leakage`` against all 14
     prior splits (8 atomic + 2 Phase 1 + 4 Option A).
  2. ``generate_phase2_ssl_parent_batch`` covering 11 multi-regime pre-norm physical
     parent recordings (``L in {8192, 15360}``): tones, bursts, chirps, drift, multipath,
     mixtures, C5 coherent pulse pairs, incoherent phase resets, clipping, weak components,
     and thermal noise, with allowlisted ``AcquisitionMetadata``.
  3. ``sample_signal_independent_parent_mask`` producing contiguous/span/overlap boolean
     keep masks strictly independent of waveform values.
  4. ``sample_heisenberg_weyl_transform_tuples`` producing deterministic step-indexed
     ``(phi1, nu1, d1, phi2, nu2, d2, gain_scale, m_src, m_mid, m_out, is_coherent)``
     tuples shared identically across matched SSL arms.
  5. ``CleanRealRFTrainMixer`` building strictly train-only real RF from clean CAMRAS
     UTC clusters (``get_clean_camras_train_assets``) + train CTTC runs (excluding all 29
     confirmatory CAMRAS clusters, 15 exposed clusters, 31 conflict clusters, Madrid ADS-B,
     CSI, and unverified LoRadar), enforcing ``ModelVisibleIQPage.assert_clean()`` and
     ``verify_zero_group_overlap()``, deterministic 80/20 mixing across ``65,536``
     exposures, and a separate clean ``"dev"`` transfer batch.
"""
from __future__ import annotations

import hashlib
import math
from dataclasses import dataclass
from typing import Any, Mapping, Sequence
from pathlib import Path

import numpy as np
import torch

from .analytic_sim import _hann_pulse
from .atomic_suite import (
    AtomicSlotTarget,
    AtomicWaveformExample,
    SPLIT_NAMESPACES,
    verify_multi_split_zero_leakage,
)
from .iq_frontend import AcquisitionMetadata, PAGE_SAMPLES
from .phase1_legibility_probe import PHASE1_SPLIT_NAMESPACES
from .phase1_option_a_probe import OPT_A_SPLIT_NAMESPACES
from .public_datasets import (
    CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS,
    CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS,
    CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS,
    CAMRAS_OVERPASS_CATALOG,
    CTTC_RUN_CATALOG,
    ModelVisibleIQPage,
    PUBLIC_RF_ASSETS,
    assign_parent_group_split,
    assert_allowlist_clean,
    decode_ci16_le_pages,
    fetch_public_asset,
    get_camras_confirmatory_test_assets,
    get_camras_confirmatory_test_clusters,
    get_clean_camras_train_assets,
    load_cttc_tar_pages,
    verify_zero_group_overlap,
)

# ---------------------------------------------------------------------------
# Phase 2 Disjoint Namespaces (2_141_000 .. 2_341_000)
# ---------------------------------------------------------------------------

PHASE2_SSL_TRAIN_SEED_BASE: int = 2_541_000
PHASE2_SSL_CALIB_SEED_BASE: int = 2_641_000
PHASE2_SSL_DEV_SEED_BASE: int = 2_741_000

PHASE2_SSL_TRAIN_FS_POOL: tuple[float, ...] = (54_000.0, 215_000.0, 920_000.0, 3_350_000.0)
PHASE2_SSL_CALIB_FS_POOL: tuple[float, ...] = (58_000.0, 235_000.0, 980_000.0, 3_450_000.0)
PHASE2_SSL_DEV_FS_POOL: tuple[float, ...] = (62_000.0, 245_000.0, 1_020_000.0, 3_650_000.0)

PHASE2_SSL_TRAIN_FC_POOL: tuple[float, ...] = (
    133_400_000.0,
    404_700_000.0,
    860_400_000.0,
    2_392_000_000.0,
)
PHASE2_SSL_CALIB_FC_POOL: tuple[float, ...] = (
    135_200_000.0,
    407_300_000.0,
    863_100_000.0,
    2_395_500_000.0,
)
PHASE2_SSL_DEV_FC_POOL: tuple[float, ...] = (
    137_100_000.0,
    409_600_000.0,
    867_200_000.0,
    2_397_100_000.0,
)

PHASE2_SSL_NAMESPACES: dict[str, dict[str, Any]] = {
    "phase2_ssl_train": {
        "seed_base": PHASE2_SSL_TRAIN_SEED_BASE,
        "pg_prefix": "syn_p2_ssl_train",
        "pid_prefix": "p2_ssl_train_pair",
        "fs_pool": PHASE2_SSL_TRAIN_FS_POOL,
        "fc_pool": PHASE2_SSL_TRAIN_FC_POOL,
    },
    "phase2_ssl_calib": {
        "seed_base": PHASE2_SSL_CALIB_SEED_BASE,
        "pg_prefix": "syn_p2_ssl_calib",
        "pid_prefix": "p2_ssl_calib_pair",
        "fs_pool": PHASE2_SSL_CALIB_FS_POOL,
        "fc_pool": PHASE2_SSL_CALIB_FC_POOL,
    },
    "phase2_ssl_dev": {
        "seed_base": PHASE2_SSL_DEV_SEED_BASE,
        "pg_prefix": "syn_p2_ssl_dev",
        "pid_prefix": "p2_ssl_dev_pair",
        "fs_pool": PHASE2_SSL_DEV_FS_POOL,
        "fc_pool": PHASE2_SSL_DEV_FC_POOL,
    },
}

PHASE2_SCENE_REGIMES: tuple[str, ...] = (
    "tone",
    "burst",
    "chirp",
    "drift",
    "multipath",
    "mixture",
    "c5_coherent_pair",
    "incoherent_reset",
    "clipping",
    "weak_component",
    "thermal_noise",
)


def _mix_phase2_seed(seed_base: int, *tags: Any) -> int:
    msg = f"{int(seed_base)}::" + "::".join(str(t) for t in tags)
    h = hashlib.sha256(msg.encode("utf-8")).digest()
    return int.from_bytes(h[:8], "little") % (2**31 - 1)


def _make_raised_cosine(n_len: int, on_s: int, off_s: int, rise: int) -> np.ndarray:
    env = np.zeros(n_len, dtype=np.float64)
    if off_s <= on_s:
        return env
    env[on_s:off_s] = 1.0
    r = min(int(rise), (off_s - on_s) // 3)
    if r > 0:
        idx = np.arange(r, dtype=np.float64)
        taper = 0.5 - 0.5 * np.cos(math.pi * (idx + 0.5) / float(r))
        env[on_s : on_s + r] = taper
        env[off_s - r : off_s] = taper[::-1]
    return env


def audit_phase2_ssl_split_disjointness(
    phase2_eval_namespaces: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Verify zero overlap of PHASE2_SSL_NAMESPACES against all 18 existing splits (21 total)."""
    if phase2_eval_namespaces is None:
        from .phase2_eval import PHASE2_SPLIT_NAMESPACES
        p2_eval_ns: Mapping[str, Mapping[str, Any]] = PHASE2_SPLIT_NAMESPACES
    else:
        p2_eval_ns = phase2_eval_namespaces

    ns_groups: tuple[tuple[str, Mapping[str, Mapping[str, Any]]], ...] = (
        ("atomic", SPLIT_NAMESPACES),
        ("phase1", PHASE1_SPLIT_NAMESPACES),
        ("opt_a", OPT_A_SPLIT_NAMESPACES),
        ("phase2_eval", p2_eval_ns),
        ("phase2", PHASE2_SSL_NAMESPACES),
    )

    raw_key_owners: dict[str, list[str]] = {}
    all_namespaces: dict[str, Mapping[str, Any]] = {}
    for grp_name, ns_map in ns_groups:
        for k, v in ns_map.items():
            raw_key_owners.setdefault(str(k), []).append(grp_name)
            all_namespaces[f"{grp_name}::{k}"] = v
    dict_key_collisions = {k: v for k, v in raw_key_owners.items() if len(v) > 1}

    seed_owners: dict[int, list[str]] = {}
    pg_owners: dict[str, list[str]] = {}
    pid_owners: dict[str, list[str]] = {}
    fs_owners: dict[float, list[str]] = {}
    fc_owners: dict[float, list[str]] = {}

    split_examples: dict[str, list[AtomicWaveformExample]] = {}
    for name, ns in all_namespaces.items():
        sb = int(ns["seed_base"])
        pg = str(ns["pg_prefix"])
        pid = str(ns["pid_prefix"])
        fs_pool = tuple(float(x) for x in ns["fs_pool"])
        fc_pool = tuple(float(x) for x in ns["fc_pool"])

        seed_owners.setdefault(sb, []).append(name)
        pg_owners.setdefault(pg, []).append(name)
        pid_owners.setdefault(pid, []).append(name)
        for fs_v in fs_pool:
            fs_owners.setdefault(fs_v, []).append(name)
        for fc_v in fc_pool:
            fc_owners.setdefault(fc_v, []).append(name)

        exs: list[AtomicWaveformExample] = []
        for idx in range(len(fs_pool)):
            fs_hz = fs_pool[idx % len(fs_pool)]
            fc_hz = fc_pool[idx % len(fc_pool)]
            meta = AcquisitionMetadata(sample_rate_hz=fs_hz, center_freq_hz=fc_hz, valid_samples=PAGE_SAMPLES)
            exs.append(
                AtomicWaveformExample(
                    example_id=f"{pid}_{idx:04d}",
                    split=name,
                    family="phase2_namespace_audit",
                    subfamily=name,
                    parent_group_id=f"{pg}_{idx:04d}",
                    stratum_id=name,
                    pages=(np.zeros((PAGE_SAMPLES,), dtype=np.complex64),),
                    metadata=(meta,),
                    prompt_text="",
                    required_slots=(),
                    targets=(AtomicSlotTarget(slot="audit", kind="scalar", value=0.0),),
                    gold_evidence=(),
                    gold_json="{}",
                    window_total_samples=PAGE_SAMPLES,
                    answerable=True,
                    param_signature=(name, sb, pg, pid, fs_hz, fc_hz, idx),
                )
            )
        split_examples[name] = exs

    leak_report = verify_multi_split_zero_leakage(split_examples)
    seed_collisions = {k: v for k, v in seed_owners.items() if len(v) > 1}
    pg_collisions = {k: v for k, v in pg_owners.items() if len(v) > 1}
    pid_collisions = {k: v for k, v in pid_owners.items() if len(v) > 1}
    fs_collisions = {k: v for k, v in fs_owners.items() if len(v) > 1}
    fc_collisions = {k: v for k, v in fc_owners.items() if len(v) > 1}

    passed = bool(
        leak_report["passed"]
        and not dict_key_collisions
        and not seed_collisions
        and not pg_collisions
        and not pid_collisions
        and not fs_collisions
        and not fc_collisions
    )
    return {
        "passed": passed,
        "total_splits_audited": len(all_namespaces),
        "existing_splits_count": len(all_namespaces) - len(PHASE2_SSL_NAMESPACES),
        "phase2_splits_count": len(PHASE2_SSL_NAMESPACES),
        "multi_split_leakage_passed": bool(leak_report["passed"]),
        "failed_pairs": leak_report.get("failed_pairs", []),
        "dict_key_collisions": dict_key_collisions,
        "seed_collisions": seed_collisions,
        "pg_collisions": pg_collisions,
        "pid_collisions": pid_collisions,
        "fs_collisions": fs_collisions,
        "fc_collisions": fc_collisions,
    }


# ---------------------------------------------------------------------------
# Multi-Regime Synthetic Parent Batch Generator
# ---------------------------------------------------------------------------


def generate_phase2_ssl_parent_batch(
    step_idx: int,
    batch_size: int,
    seed: int,
    *,
    split: str = "phase2_ssl_train",
    lengths: Sequence[int] = (8192, 15360),
    parent_len_override: int | None = None,
) -> dict[str, Any]:
    """Generate deterministic pre-norm parent recordings covering 11 physical regimes."""
    if split not in PHASE2_SSL_NAMESPACES:
        raise ValueError(f"split must be in {tuple(PHASE2_SSL_NAMESPACES.keys())}, got {split!r}")
    ns = PHASE2_SSL_NAMESPACES[split]
    fs_pool = tuple(float(x) for x in ns["fs_pool"])
    fc_pool = tuple(float(x) for x in ns["fc_pool"])
    ns_seed_base = int(ns["seed_base"])

    bsz = int(batch_size)
    if bsz <= 0:
        raise ValueError(f"batch_size must be positive, got {batch_size}")
    if parent_len_override is not None:
        parent_len = int(parent_len_override)
    else:
        parent_len = int(lengths[int(step_idx) % len(lengths)])
    if parent_len < PAGE_SAMPLES:
        raise ValueError(f"parent_len must be >= PAGE_SAMPLES={PAGE_SAMPLES}, got {parent_len}")

    t = np.arange(parent_len, dtype=np.float64)
    x_parent_np = np.zeros((bsz, parent_len), dtype=np.complex64)
    valid_samples_np = np.full((bsz,), parent_len, dtype=np.int64)
    metadata_list: list[AcquisitionMetadata] = []
    regimes: list[str] = []
    is_noise_only = np.zeros((bsz,), dtype=bool)
    noise_sigma_np = np.zeros((bsz,), dtype=np.float32)

    for b in range(bsz):
        item_seed = _mix_phase2_seed(int(seed) ^ ns_seed_base, split, int(step_idx), b)
        rng = np.random.default_rng(item_seed)
        regime = PHASE2_SCENE_REGIMES[(int(step_idx) * bsz + b) % len(PHASE2_SCENE_REGIMES)]
        regimes.append(regime)

        fs_hz = float(fs_pool[(b + int(step_idx)) % len(fs_pool)])
        fc_hz = float(fc_pool[(b + 2 * int(step_idx)) % len(fc_pool)])
        amp = float(10.0 ** rng.uniform(-3.0, 2.0))

        # Allow occasional partial valid tail on multi-page or single-page records
        if (b + int(step_idx)) % 7 == 5:
            min_v = PAGE_SAMPLES if parent_len > PAGE_SAMPLES else 3072
            n_val = int(rng.integers(min_v, parent_len + 1))
        else:
            n_val = parent_len
        valid_samples_np[b] = n_val

        snr_db = float(rng.uniform(8.0, 32.0))
        noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

        adc_fullscale: float | None = None
        is_cal = bool(rng.random() < 0.35)
        cal_offset = float(rng.uniform(-30.0, 10.0)) if is_cal else None

        sig = np.zeros((parent_len,), dtype=np.complex128)
        if regime == "tone":
            f0 = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.015, 0.42))
            phi0 = float(rng.uniform(-math.pi, math.pi))
            sig = amp * np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
        elif regime == "burst":
            dur = int(rng.integers(512, max(1024, n_val // 2)))
            on_s = int(rng.integers(64, max(128, n_val - dur - 64)))
            rise = int(rng.choice([0, 16, 48, 96]))
            env = _make_raised_cosine(parent_len, on_s, on_s + dur, rise)
            f0 = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.02, 0.40))
            phi0 = float(rng.uniform(-math.pi, math.pi))
            sig = amp * env * np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
        elif regime == "chirp":
            f0 = float(rng.uniform(-0.28, 0.28))
            bw = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.03, 0.14))
            phi0 = float(rng.uniform(-math.pi, math.pi))
            on_s = int(rng.integers(0, max(64, n_val // 6)))
            off_s = int(rng.integers(max(on_s + 1024, n_val // 2), n_val + 1))
            env = _make_raised_cosine(parent_len, on_s, off_s, 64)
            phase = 2.0 * math.pi * (f0 * t + 0.5 * bw * (t * t) / float(parent_len)) + phi0
            sig = amp * env * np.exp(1j * phase)
        elif regime == "drift":
            f0 = float(rng.uniform(-0.30, 0.30))
            phi0 = float(rng.uniform(-math.pi, math.pi))
            drift_freq = float(rng.uniform(0.5, 3.0))
            drift_dev = float(rng.uniform(0.4, 2.2))
            phase_mod = drift_dev * np.sin(2.0 * math.pi * drift_freq * t / float(parent_len) + float(rng.uniform(-math.pi, math.pi)))
            sig = amp * np.exp(1j * (2.0 * math.pi * f0 * t + phi0 + phase_mod))
        elif regime == "multipath":
            w_p = int(rng.choice([768, 1024, 1408]))
            c_0 = float(rng.integers(w_p // 2 + 128, max(w_p // 2 + 256, n_val // 3)))
            f0 = float(rng.uniform(-0.25, 0.25))
            phi0 = float(rng.uniform(-math.pi, math.pi))
            n_paths = int(rng.integers(2, 5))
            carr = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
            for k_p in range(n_paths):
                delay = 0 if k_p == 0 else int(rng.integers(128 * k_p, max(256 * k_p, min(n_val - w_p, 4096))))
                gain_p = 1.0 if k_p == 0 else float(rng.uniform(0.25, 0.85))
                dphi_p = 0.0 if k_p == 0 else float(rng.uniform(-math.pi, math.pi))
                env_p = _hann_pulse(parent_len, min(float(n_val - w_p // 2 - 1), c_0 + delay), w_p)
                sig += amp * gain_p * np.exp(1j * dphi_p) * env_p * carr
        elif regime == "mixture":
            n_comp = int(rng.integers(2, 4))
            for _ in range(n_comp):
                c_amp = amp * float(rng.uniform(0.3, 1.2))
                c_f = float(rng.uniform(-0.38, 0.38))
                c_phi = float(rng.uniform(-math.pi, math.pi))
                dur = int(rng.integers(768, n_val + 1))
                on_s = int(rng.integers(0, max(1, n_val - dur + 1)))
                env = _make_raised_cosine(parent_len, on_s, on_s + dur, 32)
                sig += c_amp * env * np.exp(1j * (2.0 * math.pi * c_f * t + c_phi))
        elif regime == "c5_coherent_pair":
            w1 = int(rng.choice([768, 1024, 1152]))
            w2 = int(rng.choice([768, 1024, 1152]))
            gap = int(rng.integers(1024, max(1280, min(4608, n_val - w1 - w2 - 256))))
            on1 = int(rng.integers(128, max(256, n_val - w1 - w2 - gap - 64)))
            c1 = on1 + 0.5 * w1
            c2 = on1 + w1 + gap + 0.5 * w2
            f0 = float(rng.uniform(-0.32, 0.32))
            phi0 = float(rng.uniform(-math.pi, math.pi))
            dphi = float(rng.uniform(-math.pi, math.pi))
            carr = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
            sig = amp * (_hann_pulse(parent_len, c1, w1) + np.exp(1j * dphi) * _hann_pulse(parent_len, c2, w2)) * carr
        elif regime == "incoherent_reset":
            w1 = int(rng.choice([768, 1024]))
            gap = int(rng.integers(1024, max(1280, n_val // 3)))
            on1 = int(rng.integers(128, max(256, n_val - 2 * w1 - gap - 64)))
            c1 = on1 + 0.5 * w1
            c2 = on1 + w1 + gap + 0.5 * w1
            f1 = float(rng.uniform(-0.32, 0.32))
            f2 = float(rng.uniform(-0.32, 0.32))
            phi1 = float(rng.uniform(-math.pi, math.pi))
            phi2 = float(rng.uniform(-math.pi, math.pi))
            sig = (
                amp * _hann_pulse(parent_len, c1, w1) * np.exp(1j * (2.0 * math.pi * f1 * t + phi1))
                + amp * _hann_pulse(parent_len, c2, w1) * np.exp(1j * (2.0 * math.pi * f2 * t + phi2))
            )
        elif regime == "clipping":
            adc_fullscale = amp
            drive = amp * float(rng.uniform(1.8, 3.8))
            f1 = float(rng.uniform(-0.32, 0.32))
            f2 = float(rng.uniform(-0.32, 0.32))
            raw = drive * (0.7 * np.exp(1j * 2.0 * math.pi * f1 * t) + 0.5 * np.exp(1j * (2.0 * math.pi * f2 * t + 0.7)))
            sig = np.clip(raw.real, -adc_fullscale, adc_fullscale) + 1j * np.clip(raw.imag, -adc_fullscale, adc_fullscale)
            noise_std = adc_fullscale * (10.0 ** (-25.0 / 20.0)) / math.sqrt(2.0)
        elif regime == "weak_component":
            f_strong = float(rng.uniform(-0.36, 0.36))
            f_weak = float(rng.uniform(-0.36, 0.36))
            while abs(f_weak - f_strong) < 0.08:
                f_weak = float(rng.uniform(-0.36, 0.36))
            dbc = float(rng.uniform(-34.0, -20.0))
            w_amp = amp * (10.0 ** (dbc / 20.0))
            sig = (
                amp * np.exp(1j * (2.0 * math.pi * f_strong * t + float(rng.uniform(-math.pi, math.pi))))
                + w_amp * np.exp(1j * (2.0 * math.pi * f_weak * t + float(rng.uniform(-math.pi, math.pi))))
            )
        else:  # thermal_noise
            is_noise_only[b] = True
            noise_std = amp / math.sqrt(2.0)
            sig = np.zeros((parent_len,), dtype=np.complex128)

        noise = noise_std * (rng.standard_normal(parent_len) + 1j * rng.standard_normal(parent_len))
        x_b = sig + noise
        if adc_fullscale is not None:
            x_b = np.clip(x_b.real, -adc_fullscale, adc_fullscale) + 1j * np.clip(x_b.imag, -adc_fullscale, adc_fullscale)
        if n_val < parent_len:
            x_b[n_val:] = 0.0

        x32 = x_b.astype(np.complex64)
        x_parent_np[b] = x32
        noise_sigma_np[b] = float(noise_std * math.sqrt(2.0))

        clip_frac: float | None = None
        if adc_fullscale is not None and adc_fullscale > 0.0 and n_val > 0:
            seg = x32[:n_val]
            clip_frac = float(
                np.mean((np.abs(seg.real) >= 0.999 * adc_fullscale) | (np.abs(seg.imag) >= 0.999 * adc_fullscale))
            )

        meta = AcquisitionMetadata(
            sample_rate_hz=fs_hz,
            center_freq_hz=fc_hz,
            valid_samples=int(n_val),
            page_index=0,
            total_pages=1 if parent_len <= PAGE_SAMPLES else 2,
            start_sample_offset=0,
            overlap_samples=0,
            is_calibrated=is_cal,
            cal_scale_dbm_offset=cal_offset,
            adc_fullscale=adc_fullscale,
            iq_convention="complex64",
            has_gap=False,
            is_last_page=(parent_len <= PAGE_SAMPLES),
            clip_fraction=clip_frac,
        )
        assert_allowlist_clean(meta.to_allowlist_dict())
        metadata_list.append(meta)

    return {
        "x_parent": torch.from_numpy(x_parent_np),
        "valid_samples": torch.from_numpy(valid_samples_np),
        "metadata": metadata_list,
        "regimes": regimes,
        "is_noise_only": torch.from_numpy(is_noise_only),
        "noise_sigma": torch.from_numpy(noise_sigma_np),
        "parent_len": parent_len,
        "split": split,
        "step_idx": int(step_idx),
    }


# ---------------------------------------------------------------------------
# Signal-Independent Parent Mask & Heisenberg-Weyl Transform Generators
# ---------------------------------------------------------------------------


def sample_signal_independent_parent_mask(
    batch_size: int,
    parent_len: int,
    rng: np.random.Generator | torch.Generator | int,
    *,
    mask_ratio_range: tuple[float, float] = (0.25, 0.55),
    min_keep_samples: int = 512,
) -> torch.Tensor:
    """Sample contiguous/span/overlap boolean keep mask strictly independent of signal values."""
    bsz = int(batch_size)
    plen = int(parent_len)
    if bsz <= 0 or plen < min_keep_samples:
        raise ValueError(f"Invalid batch_size={bsz} or parent_len={plen} < min_keep_samples={min_keep_samples}")

    if isinstance(rng, np.random.Generator):
        np_rng = rng
    elif isinstance(rng, torch.Generator):
        seed_val = int(torch.randint(0, 2**31 - 1, (1,), generator=rng).item())
        np_rng = np.random.default_rng(seed_val)
    else:
        np_rng = np.random.default_rng(int(rng))

    lo_r, hi_r = float(mask_ratio_range[0]), float(mask_ratio_range[1])
    if not (0.0 < lo_r <= hi_r < 1.0):
        raise ValueError(f"mask_ratio_range must satisfy 0 < lo <= hi < 1, got {mask_ratio_range}")

    keep = np.ones((bsz, plen), dtype=bool)
    for b in range(bsz):
        target_mask_ratio = float(np_rng.uniform(lo_r, hi_r))
        target_masked = max(64, min(plen - int(min_keep_samples), int(round(target_mask_ratio * plen))))
        n_spans = int(np_rng.integers(1, 4))
        remaining = target_masked
        for sp_i in range(n_spans):
            if remaining <= 0:
                break
            span_len = remaining if sp_i == n_spans - 1 else max(64, int(remaining // (n_spans - sp_i)))
            span_len = min(span_len, plen - 64)
            # Bias occasional spans across the multi-page overlap boundary [7168, 8192) when plen > 8192
            if plen > PAGE_SAMPLES and sp_i == 0 and np_rng.random() < 0.45:
                st = int(np_rng.integers(max(0, 7168 - span_len // 2), min(plen - span_len, 8192)))
            else:
                st = int(np_rng.integers(0, max(1, plen - span_len + 1)))
            keep[b, st : st + span_len] = False
            remaining = target_masked - int((~keep[b]).sum())

        # Guarantee at least min_keep_samples visible AND at least 1 masked sample
        vis_cnt = int(keep[b].sum())
        if vis_cnt < int(min_keep_samples):
            need = int(min_keep_samples) - vis_cnt
            hidden_idx = np.flatnonzero(~keep[b])
            keep[b, hidden_idx[:need]] = True
        if int((~keep[b]).sum()) == 0:
            keep[b, plen // 2 : plen // 2 + 128] = False

    return torch.from_numpy(keep)


@dataclass(frozen=True)
class HeisenbergWeylTransformTuple:
    """Deterministic Heisenberg-Weyl two-step composition & mask tuple."""

    phi1: float
    nu1: float
    d1: int
    phi2: float
    nu2: float
    d2: int
    gain_scale: float
    m_src: torch.Tensor
    m_mid: torch.Tensor
    m_out: torch.Tensor
    is_coherent: bool


def sample_heisenberg_weyl_transform_tuples(
    step_idx: int,
    batch_size: int,
    seed: int,
    *,
    parent_len: int = PAGE_SAMPLES,
    incoherent_frac: float = 0.25,
    max_shift: int = 512,
) -> list[HeisenbergWeylTransformTuple]:
    """Generate identical deterministic HW transform tuples across matched SSL arms."""
    bsz = int(batch_size)
    plen = int(parent_len)
    tuples: list[HeisenbergWeylTransformTuple] = []

    for b in range(bsz):
        t_seed = _mix_phase2_seed(int(seed), "hw_tuple", int(step_idx), b, plen)
        rng = np.random.default_rng(t_seed)

        phi1 = float(rng.uniform(-math.pi, math.pi))
        phi2 = float(rng.uniform(-math.pi, math.pi))
        nu1 = float(rng.uniform(-0.15, 0.15))
        nu2 = float(rng.uniform(-0.15, 0.15))

        if b % 5 == 0:
            # Explicit mid-clipping case d1 = -d2 != 0
            d1 = int(rng.choice([-1, 1]) * rng.integers(64, max(65, min(max_shift, plen // 8))))
            d2 = -d1
        else:
            d1 = int(rng.integers(-max_shift, max_shift + 1))
            d2 = int(rng.integers(-max_shift, max_shift + 1))

        gain_scale = float(10.0 ** rng.uniform(-0.6, 0.6))

        def _rand_support_mask() -> torch.Tensor:
            m = np.zeros((plen,), dtype=bool)
            # Contiguous active window + occasional interior cutout
            pad_l = int(rng.integers(0, max(1, plen // 16)))
            pad_r = int(rng.integers(0, max(1, plen // 16)))
            m[pad_l : plen - pad_r] = True
            if rng.random() < 0.35:
                hole_w = int(rng.integers(32, max(64, plen // 32)))
                hole_s = int(rng.integers(pad_l + 64, max(pad_l + 65, plen - pad_r - hole_w - 64)))
                m[hole_s : hole_s + hole_w] = False
            return torch.from_numpy(m)

        m_src = _rand_support_mask()
        m_mid = _rand_support_mask()
        m_out = _rand_support_mask()
        is_coherent = bool(rng.random() >= float(incoherent_frac))

        tuples.append(
            HeisenbergWeylTransformTuple(
                phi1=phi1,
                nu1=nu1,
                d1=d1,
                phi2=phi2,
                nu2=nu2,
                d2=d2,
                gain_scale=gain_scale,
                m_src=m_src,
                m_mid=m_mid,
                m_out=m_out,
                is_coherent=is_coherent,
            )
        )
    return tuples


# ---------------------------------------------------------------------------
# Clean Train-Only Real-RF Pool & 80/20 Equal-Exposure Mixer
# ---------------------------------------------------------------------------


def get_clean_phase2_train_real_rf_asset_ids() -> tuple[str, ...]:
    """Return sorted clean train-only CAMRAS + CTTC asset IDs (zero test/exposed/conflict/Madrid/CSI/LoRadar)."""
    camras_clean = list(
        get_clean_camras_train_assets(
            exclude_historical_exposed=True,
            require_raw_utc_hash_train=True,
            one_per_utc_cluster=True,
        )
    )
    cttc_train = [
        aid
        for aid, *_ in CTTC_RUN_CATALOG
        if assign_parent_group_split(
            PUBLIC_RF_ASSETS[aid].source_family,
            PUBLIC_RF_ASSETS[aid].parent_group_id,
        )
        == "train"
    ]
    return tuple(sorted(camras_clean + cttc_train))


def get_clean_phase2_dev_real_rf_asset_ids() -> tuple[str, ...]:
    """Return sorted clean dev-only CAMRAS + CTTC asset IDs for held-out real-RF transfer eval."""
    dev_ids: list[str] = []
    seen_camras_utc: set[str] = set()
    for obs_id, utc_str in CAMRAS_OVERPASS_CATALOG:
        aid = f"camras_satnogs_{obs_id}"
        asset = PUBLIC_RF_ASSETS[aid]
        if utc_str in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS:
            continue
        if utc_str in CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS:
            continue
        sp = assign_parent_group_split(asset.source_family, asset.parent_group_id)
        if sp == "dev" and utc_str not in seen_camras_utc:
            seen_camras_utc.add(utc_str)
            dev_ids.append(aid)

    for aid, *_ in CTTC_RUN_CATALOG:
        asset = PUBLIC_RF_ASSETS[aid]
        if assign_parent_group_split(asset.source_family, asset.parent_group_id) == "dev":
            dev_ids.append(aid)
    return tuple(sorted(dev_ids))


def validate_clean_phase2_real_rf_asset_ids(
    asset_ids: Sequence[str],
    *,
    expected_split: str = "train",
) -> dict[str, Any]:
    """Fail-closed validation rejecting confirmatory, exposed, conflict, Madrid, CSI, or unverified LoRadar assets."""
    if not asset_ids:
        raise ValueError("asset_ids must be non-empty")

    conf_test_assets = set(get_camras_confirmatory_test_assets())
    conf_test_utcs = set(get_camras_confirmatory_test_clusters())
    clean_train_camras = set(
        get_clean_camras_train_assets(
            exclude_historical_exposed=True,
            require_raw_utc_hash_train=True,
            one_per_utc_cluster=True,
        )
    )
    obs_to_utc = dict(CAMRAS_OVERPASS_CATALOG)

    used_records: list[dict[str, str]] = []
    for raw_aid in asset_ids:
        aid = str(raw_aid)
        low = aid.lower()
        if "madrid_adsb" in low:
            raise ValueError(f"Forbidden Madrid ADS-B asset in Phase 2 SSL pool: {aid!r}")
        if "loradar" in low:
            raise ValueError(f"Forbidden unverified LoRadar asset in Phase 2 SSL pool: {aid!r}")
        if aid not in PUBLIC_RF_ASSETS:
            raise KeyError(f"Unknown public asset_id={aid!r}")
        asset = PUBLIC_RF_ASSETS[aid]
        if asset.modality != "iq":
            raise ValueError(f"Forbidden non-I/Q modality {asset.modality!r} for asset {aid!r}")
        if "loradar" in asset.source_family.lower():
            raise ValueError(f"Forbidden unverified LoRadar source family for {aid!r}")

        sp = assign_parent_group_split(asset.source_family, asset.parent_group_id)
        if sp != expected_split:
            raise ValueError(
                f"Asset {aid!r} ({asset.source_family}::{asset.parent_group_id}) split={sp!r} != {expected_split!r}"
            )

        if asset.source_family == "CAMRAS_SatNOGS_Archive":
            obs_id = aid[len("camras_satnogs_") :] if aid.startswith("camras_satnogs_") else ""
            utc_str = obs_to_utc.get(obs_id, "")
            if aid in conf_test_assets or utc_str in conf_test_utcs:
                raise ValueError(f"Confirmatory CAMRAS test cluster asset rejected: {aid!r}")
            if obs_id in CAMRAS_HISTORICALLY_EXPOSED_OBS_IDS or utc_str in CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS:
                raise ValueError(f"Historically exposed CAMRAS cluster asset rejected: {aid!r}")
            if utc_str in CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS:
                raise ValueError(f"Cross-split conflict CAMRAS cluster asset rejected: {aid!r}")
            if expected_split == "train" and aid not in clean_train_camras:
                raise ValueError(
                    f"CAMRAS asset {aid!r} is not in get_clean_camras_train_assets("
                    "exclude_historical_exposed=True, require_raw_utc_hash_train=True, one_per_utc_cluster=True)"
                )

        used_records.append(
            {
                "source_family": asset.source_family,
                "parent_group_id": asset.parent_group_id,
                "split": expected_split,
            }
        )

    audit_rows = list(used_records)
    other_splits = {"dev", "test"} if expected_split == "train" else {"train", "test"}
    for asset in PUBLIC_RF_ASSETS.values():
        sp_all = assign_parent_group_split(asset.source_family, asset.parent_group_id)
        if sp_all in other_splits:
            audit_rows.append(
                {
                    "source_family": asset.source_family,
                    "parent_group_id": asset.parent_group_id,
                    "split": sp_all,
                }
            )
    overlap_audit = verify_zero_group_overlap(audit_rows)
    if not overlap_audit["zero_overlap_passed"]:
        raise RuntimeError(f"Phase 2 real-RF pool failed verify_zero_group_overlap: {overlap_audit}")

    return {
        "passed": True,
        "expected_split": expected_split,
        "num_assets_validated": len(asset_ids),
        "overlap_audit": overlap_audit,
    }


def _find_local_asset_file(local_dir: Path | None, asset_id: str) -> Path | None:
    if local_dir is None or not local_dir.is_dir():
        return None
    asset = PUBLIC_RF_ASSETS[asset_id]
    candidates = [local_dir / asset.filename]
    if asset_id.startswith("camras_satnogs_"):
        obs_id = asset_id[len("camras_satnogs_") :]
        candidates.append(local_dir / f"camras_iq_{obs_id}.raw.part_4194304")
    if asset_id == "cttc_indoor_rf_433_snr0_gaussian":
        candidates.append(local_dir / "cttc_f433_snr0_gaussian.tar.gz")
    if asset_id == "cttc_indoor_rf_433_snr10_qpsk":
        candidates.append(local_dir / "cttc_f433_snr10_qpsk.tar.gz")
    for cand in candidates:
        if cand.is_file() and cand.stat().st_size > 0:
            return cand
    return None


def load_clean_real_rf_pages(
    asset_ids: Sequence[str],
    *,
    expected_split: str = "train",
    local_real_dir: Path | str | None = None,
    cache_dir: Path | str | None = None,
    max_pages_per_asset: int = 128,
    min_pages: int = 1,
    allow_remote_fetch: bool = False,
) -> tuple[list[ModelVisibleIQPage], dict[str, Any]]:
    """Load strictly clean real-RF ModelVisibleIQPage list for ``expected_split`` ('train' or 'dev')."""
    val_audit = validate_clean_phase2_real_rf_asset_ids(asset_ids, expected_split=expected_split)
    local_dir = Path(local_real_dir).resolve() if local_real_dir is not None else None
    cdir = Path(cache_dir).resolve() if cache_dir is not None else None

    pages_pool: list[ModelVisibleIQPage] = []
    page_parent_group_ids: list[str] = []
    asset_summaries: list[dict[str, Any]] = []
    warnings: list[str] = []

    for aid in asset_ids:
        asset = PUBLIC_RF_ASSETS[aid]
        asset_path = _find_local_asset_file(local_dir, aid)
        if asset_path is None and cdir is not None:
            asset_path = _find_local_asset_file(cdir, aid)
        if asset_path is None and allow_remote_fetch:
            try:
                max_b = 4_194_304 if asset.binary_format == "ci16_le" else None
                asset_path, _ = fetch_public_asset(aid, cache_dir=cdir, max_bytes=max_b, timeout_s=45)
            except Exception as exc:
                warnings.append(f"{aid}:{type(exc).__name__}")
                continue
        if asset_path is None or not asset_path.is_file():
            continue

        try:
            if asset.binary_format == "ci16_le":
                decoded = decode_ci16_le_pages(
                    asset_path,
                    sample_rate_hz=asset.sample_rate_hz,
                    center_freq_hz=asset.center_freq_hz,
                    max_pages=int(max_pages_per_asset),
                    overlap_samples=0,
                )
            elif asset.binary_format == "tar_gz":
                decoded = load_cttc_tar_pages(
                    asset_path,
                    skip_tx_silence=True,
                    overlap_samples=0,
                    max_pages=int(max_pages_per_asset),
                )
            else:
                continue
        except Exception as exc:
            warnings.append(f"{aid}:decode:{type(exc).__name__}")
            continue

        for pg in decoded:
            pg.assert_clean()
        if decoded:
            pages_pool.extend(decoded)
            page_parent_group_ids.extend([asset.parent_group_id] * len(decoded))
            asset_summaries.append(
                {
                    "asset_id": aid,
                    "source_family": asset.source_family,
                    "parent_group_id": asset.parent_group_id,
                    "split": expected_split,
                    "pages_loaded": len(decoded),
                }
            )

    if len(pages_pool) < int(min_pages):
        raise RuntimeError(
            f"Clean {expected_split!r} real-RF pool loaded {len(pages_pool)} pages (< min_pages={min_pages}); "
            f"warnings={warnings}"
        )

    return pages_pool, {
        "expected_split": expected_split,
        "zero_overlap_passed": val_audit["overlap_audit"]["zero_overlap_passed"],
        "total_real_pages": len(pages_pool),
        "num_assets_loaded": len(asset_summaries),
        "assets": asset_summaries,
        "page_parent_group_ids": page_parent_group_ids,
        "warnings": warnings,
    }


def build_mock_real_rf_archive_dir(
    dest_dir: Path | str,
    *,
    train_camras_ids: Sequence[str] | None = None,
    train_cttc_ids: Sequence[str] | None = None,
    dev_camras_ids: Sequence[str] | None = None,
    seed: int = 214999,
    pages_per_asset: int = 4,
) -> dict[str, Any]:
    """Create a synthetic local mock archive directory matching real CAMRAS/CTTC file formats for CPU tests."""
    import io
    import tarfile

    root = Path(dest_dir)
    root.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(int(seed))

    t_camras = list(train_camras_ids) if train_camras_ids is not None else list(get_clean_phase2_train_real_rf_asset_ids()[:2])
    # Separate CAMRAS vs CTTC if default combined list was sliced
    if train_camras_ids is None:
        all_clean = get_clean_phase2_train_real_rf_asset_ids()
        t_camras = [a for a in all_clean if a.startswith("camras_satnogs_")][:2]
    if train_cttc_ids is None:
        all_clean = get_clean_phase2_train_real_rf_asset_ids()
        t_cttc = [a for a in all_clean if a.startswith("cttc_")][:1]
    else:
        t_cttc = list(train_cttc_ids)
    d_camras = list(dev_camras_ids) if dev_camras_ids is not None else [
        a for a in get_clean_phase2_dev_real_rf_asset_ids() if a.startswith("camras_satnogs_")
    ][:1]

    n_samples = int(pages_per_asset) * PAGE_SAMPLES
    t = np.arange(n_samples, dtype=np.float64)
    created: list[str] = []

    for aid in t_camras + d_camras:
        asset = PUBLIC_RF_ASSETS[aid]
        f0 = float(rng.uniform(-0.25, 0.25))
        sig = 0.4 * np.exp(1j * 2.0 * math.pi * f0 * t) + 0.05 * (
            rng.standard_normal(n_samples) + 1j * rng.standard_normal(n_samples)
        )
        i16_re = np.clip(np.round(sig.real * 32767.0), -32768, 32767).astype("<i2")
        i16_im = np.clip(np.round(sig.imag * 32767.0), -32768, 32767).astype("<i2")
        interleaved = np.empty((n_samples, 2), dtype="<i2")
        interleaved[:, 0] = i16_re
        interleaved[:, 1] = i16_im
        (root / asset.filename).write_bytes(interleaved.tobytes())
        created.append(aid)

    for aid in t_cttc:
        asset = PUBLIC_RF_ASSETS[aid]
        cfg_txt = f"frx,{float(asset.center_freq_hz or 433_000_000.0)}\nrx_samp_rate,2000000\nrx_decim,1\nsilence_per,0.0\n"
        sig = (0.3 * np.exp(1j * 2.0 * math.pi * 0.11 * t) + 0.03 * (rng.standard_normal(n_samples) + 1j * rng.standard_normal(n_samples))).astype(
            np.complex64
        )
        tar_p = root / asset.filename
        with tarfile.open(tar_p, "w:gz") as tf:
            cfg_b = cfg_txt.encode("utf-8")
            ti = tarfile.TarInfo(name="config.txt")
            ti.size = len(cfg_b)
            tf.addfile(ti, io.BytesIO(cfg_b))

            dat_b = sig.astype("<c8").tobytes()
            di = tarfile.TarInfo(name="file_1.dat")
            di.size = len(dat_b)
            tf.addfile(di, io.BytesIO(dat_b))
        created.append(aid)

    return {
        "mock_dir": str(root),
        "train_assets": t_camras + t_cttc,
        "dev_assets": d_camras,
        "created_assets": created,
    }


class CleanRealRFTrainMixer:
    """Deterministic 80/20 synthetic + clean train-only real-RF mixer with zero sealed test leakage."""

    def __init__(
        self,
        *,
        train_asset_ids: Sequence[str] | None = None,
        dev_asset_ids: Sequence[str] | None = None,
        local_real_dir: Path | str | None = None,
        cache_dir: Path | str | None = None,
        max_pages_per_asset: int = 128,
        allow_remote_fetch: bool = False,
        total_steps: int = 2048,
        tiles_per_step: int = 32,
        real_rf_mix_ratio: float = 0.20,
        seed: int = PHASE2_SSL_TRAIN_SEED_BASE,
    ) -> None:
        self.train_asset_ids = (
            tuple(train_asset_ids) if train_asset_ids is not None else get_clean_phase2_train_real_rf_asset_ids()
        )
        self.dev_asset_ids = (
            tuple(dev_asset_ids) if dev_asset_ids is not None else get_clean_phase2_dev_real_rf_asset_ids()
        )
        self.total_steps = int(total_steps)
        self.tiles_per_step = int(tiles_per_step)
        self.total_exposures = self.total_steps * self.tiles_per_step
        self.real_rf_mix_ratio = float(real_rf_mix_ratio)
        self.seed = int(seed)
        if not (0.0 <= self.real_rf_mix_ratio <= 1.0):
            raise ValueError(f"real_rf_mix_ratio must be in [0, 1], got {real_rf_mix_ratio}")

        self.train_pages, self.train_audit = load_clean_real_rf_pages(
            self.train_asset_ids,
            expected_split="train",
            local_real_dir=local_real_dir,
            cache_dir=cache_dir,
            max_pages_per_asset=int(max_pages_per_asset),
            min_pages=1,
            allow_remote_fetch=allow_remote_fetch,
        )
        self.train_page_parent_groups: tuple[str, ...] = tuple(
            self.train_audit.get("page_parent_group_ids", ())
        )
        if len(self.train_page_parent_groups) != len(self.train_pages):
            raise RuntimeError(
                f"page_parent_group_ids length {len(self.train_page_parent_groups)} != "
                f"train_pages length {len(self.train_pages)}"
            )
        self._multipage_pair_indices: tuple[int, ...] = tuple(
            i for i in range(len(self.train_pages) - 1) if self._can_concat_pages(i)
        )

        self.dev_pages: list[ModelVisibleIQPage] = []
        self.dev_audit: dict[str, Any] = {"expected_split": "dev", "total_real_pages": 0}
        if self.dev_asset_ids:
            try:
                self.dev_pages, self.dev_audit = load_clean_real_rf_pages(
                    self.dev_asset_ids,
                    expected_split="dev",
                    local_real_dir=local_real_dir,
                    cache_dir=cache_dir,
                    max_pages_per_asset=int(max_pages_per_asset),
                    min_pages=1,
                    allow_remote_fetch=allow_remote_fetch,
                )
            except RuntimeError:
                self.dev_pages = []

        # Cross-verify train vs dev + test zero overlap explicitly
        check_rows: list[dict[str, str]] = []
        for aid in self.train_asset_ids:
            a = PUBLIC_RF_ASSETS[aid]
            check_rows.append({"source_family": a.source_family, "parent_group_id": a.parent_group_id, "split": "train"})
        for aid in self.dev_asset_ids:
            a = PUBLIC_RF_ASSETS[aid]
            check_rows.append({"source_family": a.source_family, "parent_group_id": a.parent_group_id, "split": "dev"})
        for aid in get_camras_confirmatory_test_assets():
            a = PUBLIC_RF_ASSETS[aid]
            check_rows.append({"source_family": a.source_family, "parent_group_id": a.parent_group_id, "split": "test"})
        ov = verify_zero_group_overlap(check_rows)
        if not ov["zero_overlap_passed"]:
            raise RuntimeError(f"CleanRealRFTrainMixer failed train/dev/test overlap audit: {ov}")
        self.cross_split_overlap_audit = ov

    def _can_concat_pages(self, idx: int) -> bool:
        if idx < 0 or (idx + 1) >= len(self.train_pages):
            return False
        if self.train_page_parent_groups[idx] != self.train_page_parent_groups[idx + 1]:
            return False
        pg1 = self.train_pages[idx]
        pg2 = self.train_pages[idx + 1]
        m1, m2 = pg1.metadata, pg2.metadata
        return bool(
            int(m1.valid_samples) == PAGE_SAMPLES
            and not bool(m1.is_last_page)
            and m1.sample_rate_hz == m2.sample_rate_hz
            and m1.center_freq_hz == m2.center_freq_hz
            and m1.iq_convention == m2.iq_convention
            and int(m2.start_sample_offset) == int(m1.start_sample_offset) + PAGE_SAMPLES
        )

    def step_real_count(self, step_idx: int, batch_size: int | None = None) -> int:
        """Exact Bresenham allocation so total real exposures == round(ratio * total_exposures)."""
        bsz = int(batch_size if batch_size is not None else self.tiles_per_step)
        s = int(step_idx)
        target_total_real = int(round(self.real_rf_mix_ratio * float(self.total_exposures)))
        if s < 0:
            raise ValueError(f"step_idx must be >= 0, got {step_idx}")
        if s >= self.total_steps:
            # Fallback deterministic count for out-of-range test calls
            return int(round(self.real_rf_mix_ratio * float(bsz)))
        prev_cum = (s * target_total_real) // self.total_steps
        next_cum = ((s + 1) * target_total_real) // self.total_steps
        return max(0, min(bsz, next_cum - prev_cum))

    def exposure_schedule_summary(self) -> dict[str, int]:
        real_tot = sum(self.step_real_count(s, self.tiles_per_step) for s in range(self.total_steps))
        synth_tot = self.total_exposures - real_tot
        return {
            "total_steps": self.total_steps,
            "tiles_per_step": self.tiles_per_step,
            "total_exposures": self.total_exposures,
            "real_exposures": real_tot,
            "synthetic_exposures": synth_tot,
        }

    def sample_mixed_parent_batch(
        self,
        step_idx: int,
        batch_size: int | None = None,
        *,
        lengths: Sequence[int] = (8192, 15360),
    ) -> dict[str, Any]:
        """Return equal-exposure 80/20 synthetic + clean train real-RF parent batch."""
        bsz = int(batch_size if batch_size is not None else self.tiles_per_step)
        synth_batch = generate_phase2_ssl_parent_batch(
            step_idx=int(step_idx),
            batch_size=bsz,
            seed=self.seed,
            split="phase2_ssl_train",
            lengths=lengths,
        )
        n_real = self.step_real_count(step_idx, batch_size=bsz)
        if n_real <= 0:
            synth_batch["is_real_rf"] = torch.zeros((bsz,), dtype=torch.bool)
            synth_batch["real_count"] = 0
            synth_batch["synth_count"] = bsz
            return synth_batch

        plen = int(synth_batch["parent_len"])
        x_parent = synth_batch["x_parent"].clone()
        valid_samples = synth_batch["valid_samples"].clone()
        metadata = list(synth_batch["metadata"])
        regimes = list(synth_batch["regimes"])
        is_noise_only = synth_batch["is_noise_only"].clone()
        noise_sigma = synth_batch["noise_sigma"].clone()
        is_real = torch.zeros((bsz,), dtype=torch.bool)

        rng = np.random.default_rng(_mix_phase2_seed(self.seed, "real_rf_mix", int(step_idx), bsz))
        n_pool = len(self.train_pages)
        real_indices = rng.choice(bsz, size=n_real, replace=False)
        for pos_idx in real_indices.tolist():
            if plen > PAGE_SAMPLES and self._multipage_pair_indices:
                pg_idx = int(self._multipage_pair_indices[int(rng.integers(0, len(self._multipage_pair_indices)))])
            else:
                pg_idx = int(rng.integers(0, n_pool))
            pg = self.train_pages[pg_idx]
            pg.assert_clean()
            # Fill parent buffer (8192, or 15360 ONLY from strictly consecutive same-parent compatible page)
            buf = np.zeros((plen,), dtype=np.complex64)
            v_len = min(PAGE_SAMPLES, int(pg.metadata.valid_samples))
            buf[:v_len] = pg.iq[:v_len]
            if plen > PAGE_SAMPLES and self._can_concat_pages(pg_idx):
                pg2 = self.train_pages[pg_idx + 1]
                pg2.assert_clean()
                rem = min(plen - PAGE_SAMPLES, int(pg2.metadata.valid_samples))
                buf[PAGE_SAMPLES : PAGE_SAMPLES + rem] = pg2.iq[:rem]
                v_tot = PAGE_SAMPLES + rem
            else:
                v_tot = v_len

            x_parent[pos_idx] = torch.from_numpy(buf)
            valid_samples[pos_idx] = v_tot
            metadata[pos_idx] = AcquisitionMetadata(
                sample_rate_hz=pg.metadata.sample_rate_hz,
                center_freq_hz=pg.metadata.center_freq_hz,
                valid_samples=int(v_tot),
                page_index=0,
                total_pages=1 if v_tot <= PAGE_SAMPLES else 2,
                start_sample_offset=0,
                overlap_samples=0,
                is_calibrated=pg.metadata.is_calibrated,
                cal_scale_dbm_offset=pg.metadata.cal_scale_dbm_offset,
                adc_fullscale=pg.metadata.adc_fullscale,
                iq_convention=pg.metadata.iq_convention,
                has_gap=False,
                is_last_page=(v_tot <= PAGE_SAMPLES),
                clip_fraction=pg.metadata.clip_fraction,
            )
            assert_allowlist_clean(metadata[pos_idx].to_allowlist_dict())
            regimes[pos_idx] = "real_rf_train"
            is_noise_only[pos_idx] = False
            noise_sigma[pos_idx] = 0.0
            is_real[pos_idx] = True

        return {
            "x_parent": x_parent,
            "valid_samples": valid_samples,
            "metadata": metadata,
            "regimes": regimes,
            "is_noise_only": is_noise_only,
            "noise_sigma": noise_sigma,
            "is_real_rf": is_real,
            "real_count": int(n_real),
            "synth_count": int(bsz - n_real),
            "parent_len": plen,
            "split": "phase2_ssl_train",
            "step_idx": int(step_idx),
        }

    def get_dev_transfer_batch(self, batch_size: int = 16, *, seed: int = PHASE2_SSL_DEV_SEED_BASE) -> dict[str, Any]:
        """Return a clean held-out 'dev' real-RF transfer eval batch (never touching 'test')."""
        if not self.dev_pages:
            raise RuntimeError("No clean 'dev' real-RF pages available in local/cache dir")
        bsz = int(batch_size)
        rng = np.random.default_rng(int(seed))
        x_np = np.zeros((bsz, PAGE_SAMPLES), dtype=np.complex64)
        metas: list[AcquisitionMetadata] = []
        valid_s = np.zeros((bsz,), dtype=np.int64)
        for b in range(bsz):
            pg = self.dev_pages[int(rng.integers(0, len(self.dev_pages)))]
            pg.assert_clean()
            x_np[b] = pg.iq
            metas.append(pg.metadata)
            valid_s[b] = int(pg.metadata.valid_samples)
        return {
            "x_parent": torch.from_numpy(x_np),
            "valid_samples": torch.from_numpy(valid_s),
            "metadata": metas,
            "regimes": ["real_rf_dev"] * bsz,
            "is_noise_only": torch.zeros((bsz,), dtype=torch.bool),
            "noise_sigma": torch.zeros((bsz,), dtype=torch.float32),
            "is_real_rf": torch.ones((bsz,), dtype=torch.bool),
            "parent_len": PAGE_SAMPLES,
            "split": "phase2_ssl_dev",
        }


__all__ = [
    "PHASE2_SSL_TRAIN_SEED_BASE",
    "PHASE2_SSL_CALIB_SEED_BASE",
    "PHASE2_SSL_DEV_SEED_BASE",
    "PHASE2_SSL_NAMESPACES",
    "PHASE2_SCENE_REGIMES",
    "HeisenbergWeylTransformTuple",
    "audit_phase2_ssl_split_disjointness",
    "generate_phase2_ssl_parent_batch",
    "sample_signal_independent_parent_mask",
    "sample_heisenberg_weyl_transform_tuples",
    "get_clean_phase2_train_real_rf_asset_ids",
    "get_clean_phase2_dev_real_rf_asset_ids",
    "validate_clean_phase2_real_rf_asset_ids",
    "load_clean_real_rf_pages",
    "build_mock_real_rf_archive_dir",
    "CleanRealRFTrainMixer",
]
