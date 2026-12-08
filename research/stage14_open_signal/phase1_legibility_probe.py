"""Phase 1 Frozen-Token P0/P1 Legibility Diagnostic Probe (LLM-Free).

Implements the Phase 1 causal bottleneck test specified in the Phase 0 -> Phase 6
experimental blueprint:
  - Strictly disjoint Phase 1 namespaces (``phase1_probe_train``, ``phase1_promotion``)
    verified against all 8 ``atomic_suite.SPLIT_NAMESPACES``.
  - Four perceptual endpoints:
      1. ``amplitude_ordering`` (disjoint bursts A/B, both-correct pair accuracy)
      2. ``open_signed_frequency`` (open continuous signed nu regression: sign match
         AND |nu_hat - nu_true| <= 1/64 cycles/sample; coordinate intervals zeroed)
      3. ``onset_and_offset`` (single energy-matched burst [on_s, off_s) in 8192 samples;
         valid_samples=8192, is_calibrated=False, adc_fullscale=None, identical
         page_rms across m0/m1, zero answer-boundary leakage in coordinate channels;
         scored on |on_hat - on_true| <= 128 AND |off_hat - off_true| <= 128)
      4. ``continuous_c5_phase`` (two Hann pulses with gap >= 1024, unseen positions,
         widths, separations, carriers, and sample rates; continuous dphi0 in [-pi, pi),
         antipodal dphi1 = wrap_pi(dphi0 + pi), 100% BF16 power_only torch.equal on
         complete final model-visible input; scored on |wrap_pi(dphi_hat - dphi_true)| <= pi/4)
  - Position-agnostic pure-DSP references (raw IQ and BF16-inverted IQ via
    ``ReversibleIQFrontend.reconstruct_raw_from_embeddings``) + P0 stress checks.
  - Capped external readers (<= 250,000 trainable parameters at D=2560 and D=320):
    ``qr_linear_probe`` and ``qr_shallow_probe``, plus matched-architecture controls
    ``power_only`` (raw [0:64] masked before probe + BF16 torch.equal on C5),
    ``metadata_only`` (tokens [0:88] masked before probe + BF16 torch.equal on
    energy-matched timing twins), and physically compatible ``swap`` derangements.
  - Stratified pair bootstrap (LCB90, alpha=0.10) + Wilson LCB90 + Bonferroni
    simultaneous LCB90 + locked 4-verdict decision gate.
  - Typed-CSI schema extensibility hook explicitly marked
    ``NOT_RUN_PENDING_MASKED_TILER_ADMISSION`` so I/Q-only passes are never labeled CSI.
"""
from __future__ import annotations

import argparse
import datetime as dt
import gc
import hashlib
import json
import math
import os
import re
import statistics
import time
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .analytic_sim import (
    _hann_pulse,
    evaluate_weak_component_recovery,
    generate_c5_phase_collision_pairs,
    generate_stress_suite_1000,
    generate_weak_component_suite,
)
from .atomic_suite import (
    AtomicSlotTarget,
    AtomicWaveformExample,
    DevBalancedPair,
    SPLIT_NAMESPACES,
    verify_multi_split_zero_leakage,
)
from .colab_utils import repo_rel_posix, sanitize_for_hygiene
from .iq_frontend import (
    AcquisitionMetadata,
    CSIMetadata,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    SAMPLES_PER_RAW_TOKEN,
    SPEC_TIME_REGIONS,
    TOTAL_PAGE_TOKENS,
    _as_complex_page_tensor,
    build_metadata_features,
    build_spectral_coherence_features,
)
from .public_datasets import ALLOWED_CSI_META_KEYS, FORBIDDEN_LEAK_KEYS, assert_allowlist_clean

# ---------------------------------------------------------------------------
# Phase 1 Disjoint Namespaces, Constants & Seeds
# ---------------------------------------------------------------------------

PHASE1_ENDPOINTS: tuple[str, ...] = (
    "amplitude_ordering",
    "open_signed_frequency",
    "onset_and_offset",
    "continuous_c5_phase",
)

PHASE1_TABLE_ROWS: tuple[str, ...] = (
    "raw_dsp_reference",
    "bf16_inverted_reference",
    "qr_linear_probe",
    "qr_shallow_probe",
    "power_only",
    "metadata_only",
    "swap",
)

PHASE1_MAX_READER_PARAMS: int = 250_000
PHASE1_COORD_DIM: int = 16
PHASE1_PROBE_WIDTH: int = 64
PHASE1_NUM_HEADS: int = 4
PHASE1_NUM_POOL_QUERIES: int = 4

PHASE1_PROBE_TRAIN_SEED_BASE: int = 1_141_000
PHASE1_PROMO_SEED_BASE: int = 1_241_000
PHASE1_PROBE_FIT_SEED: int = 1_141_900
PHASE1_SWAP_SEED: int = 1_241_999
PHASE1_BOOTSTRAP_SEED: int = 1_242_000

PHASE1_TRAIN_FS_POOL: tuple[float, ...] = (72_000.0, 275_000.0, 1_100_000.0, 3_600_000.0)
PHASE1_PROMO_FS_POOL: tuple[float, ...] = (110_000.0, 450_000.0, 1_750_000.0, 5_400_000.0)

PHASE1_TRAIN_FC_POOL: tuple[float, ...] = (
    138_250_000.0,
    410_125_000.0,
    875_900_000.0,
    2_405_500_000.0,
)
PHASE1_PROMO_FC_POOL: tuple[float, ...] = (
    191_750_000.0,
    474_800_000.0,
    965_300_000.0,
    2_528_000_000.0,
)

PHASE1_SPLIT_NAMESPACES: dict[str, dict[str, Any]] = {
    "phase1_probe_train": {
        "seed_base": PHASE1_PROBE_TRAIN_SEED_BASE,
        "pg_prefix": "syn_phase1_train",
        "pid_prefix": "p1_train_pair",
        "fs_pool": PHASE1_TRAIN_FS_POOL,
        "fc_pool": PHASE1_TRAIN_FC_POOL,
        "default_pairs_per_endpoint": 2048,
    },
    "phase1_promotion": {
        "seed_base": PHASE1_PROMO_SEED_BASE,
        "pg_prefix": "syn_phase1_promo",
        "pid_prefix": "p1_promo_pair",
        "fs_pool": PHASE1_PROMO_FS_POOL,
        "fc_pool": PHASE1_PROMO_FC_POOL,
        "default_pairs_per_endpoint": 512,
    },
}

VERDICT_FIX_OBSERVABILITY = "FIX_OBSERVABILITY_OR_REFERENCE"
VERDICT_FIX_BF16_INTERFACE = "FIX_BF16_INTERFACE"
VERDICT_SKIP_PHASE2 = "SKIP_PHASE2_GO_PHASE3_ALIGNMENT"
VERDICT_UNLOCK_PHASE2 = "UNLOCK_PHASE2_RELATIONAL_ENCODER"

_GENERIC_USERS: frozenset[str] = frozenset(
    {
        "runner",
        "root",
        "ubuntu",
        "github",
        "actions",
        "vscode",
        "codespace",
        "admin",
        "administrator",
        "user",
        "docker",
        "circleci",
        "jenkins",
        "build",
        "ci",
    }
)
_EMAIL_RE = re.compile(r"[\w.%+-]+@[\w.-]+\.[A-Za-z]{2,}")


# ---------------------------------------------------------------------------
# Hygiene-Safe Sanitization & Checkpoint Loading (Self-Contained)
# ---------------------------------------------------------------------------


def _sanitize_text_full(text: str, *, preserve_json_escapes: bool | None = None) -> str:
    cleaned = sanitize_for_hygiene(str(text), preserve_json_escapes=preserve_json_escapes)
    cleaned = _EMAIL_RE.sub("<EMAIL>", cleaned)
    for key in ("USERNAME", "USER"):
        u = os.environ.get(key, "").strip()
        if not u or u.lower() in _GENERIC_USERS:
            continue
        if not u.isascii():
            cleaned = cleaned.replace(u, "<LOCAL_USER>")
        elif len(u) >= 4:
            cleaned = re.sub(rf"(?i)(?<!\w){re.escape(u)}(?!\w)", "<LOCAL_USER>", cleaned)
    return cleaned


def _sanitize_obj(obj: Any) -> Any:
    if isinstance(obj, str):
        return _sanitize_text_full(obj, preserve_json_escapes=False)
    if isinstance(obj, list):
        return [_sanitize_obj(v) for v in obj]
    if isinstance(obj, tuple):
        return [_sanitize_obj(v) for v in obj]
    if isinstance(obj, Mapping):
        return {
            _sanitize_text_full(str(k), preserve_json_escapes=False): _sanitize_obj(v)
            for k, v in obj.items()
        }
    if isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float encountered during JSON serialization: {obj!r}")
    return obj


def write_phase1_sanitized_json(path: Path, payload: Any) -> None:
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    clean_obj = _sanitize_obj(payload)
    txt = json.dumps(clean_obj, indent=2, allow_nan=False)
    tmp_p = p.with_name(f"{p.name}.tmp")
    tmp_p.write_text(txt + "\n", encoding="utf-8")
    tmp_p.replace(p)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as rf:
        while True:
            chunk = rf.read(8 * 1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def load_phase1_frontend_checkpoint(
    ckpt_path: Path | str,
    *,
    expected_sha256: str | None = None,
    device: torch.device | str = "cpu",
    ablation_mode_override: str | None = None,
    seed: int = 14001,
) -> tuple[ReversibleIQFrontend, dict[str, Any]]:
    """Self-contained checkpoint loader for Stage 14B/15 ReversibleIQFrontend."""
    p = Path(ckpt_path)
    if not p.is_file():
        raise FileNotFoundError(f"Frontend checkpoint not found: {p.name}")
    act_sha = _sha256_file(p)
    if expected_sha256 and act_sha != str(expected_sha256).strip():
        raise RuntimeError(f"Checkpoint SHA-256 mismatch: {act_sha} != {expected_sha256}")

    payload = torch.load(p, map_location="cpu", weights_only=True)
    if not isinstance(payload, Mapping) or "frontend_state_dict" not in payload:
        raise RuntimeError("Checkpoint missing 'frontend_state_dict'")

    sd = payload["frontend_state_dict"]
    raw_w = sd.get("raw_proj.raw_weight")
    inferred_hidden = int(raw_w.shape[0]) if isinstance(raw_w, torch.Tensor) else int(payload.get("hidden_size", 2560))
    hidden_size = int(payload.get("hidden_size", inferred_hidden))
    beta_init = float(payload.get("beta_init", 1.0))
    ablation_mode = str(ablation_mode_override or payload.get("ablation_mode", "full"))

    fe = ReversibleIQFrontend(
        hidden_size=hidden_size,
        beta_init=beta_init,
        learn_beta=True,
        ablation_mode=ablation_mode,  # type: ignore[arg-type]
        seed=seed,
    )
    fe.load_state_dict(sd, strict=True)
    fe.to(device=device)
    fe.eval()
    for param in fe.parameters():
        param.requires_grad_(False)

    iso = fe.max_isometry_error()
    if iso["max"] >= 1e-4:
        raise RuntimeError(f"Loaded frontend failed QR isometry gate: {iso['max']}")

    meta_info = {
        "schema": str(payload.get("schema", "")),
        "checkpoint_name": p.name,
        "sha256": act_sha,
        "hidden_size": hidden_size,
        "beta_init": beta_init,
        "ablation_mode": ablation_mode,
        "isometry_max_error": float(iso["max"]),
    }
    return fe, meta_info


def clone_frontend_ablation_modes(
    base_frontend: ReversibleIQFrontend,
    *,
    device: torch.device | str | None = None,
) -> dict[str, ReversibleIQFrontend]:
    """Create frozen evaluation clones for full, power_only, and meta_only sharing weights."""
    dev = torch.device(device) if device is not None else base_frontend.raw_proj.log_beta.device
    hidden_size = int(base_frontend.hidden_size)
    sd = base_frontend.state_dict()
    out: dict[str, ReversibleIQFrontend] = {}
    for mode in ("full", "power_only", "meta_only"):
        fe_m = ReversibleIQFrontend(
            hidden_size=hidden_size,
            beta_init=1.0,
            learn_beta=True,
            ablation_mode=mode,  # type: ignore[arg-type]
            seed=14001,
        ).to(device=dev)
        fe_m.load_state_dict(sd, strict=True)
        fe_m.eval()
        for param in fe_m.parameters():
            param.requires_grad_(False)
        out[mode] = fe_m
    return out


# ---------------------------------------------------------------------------
# Typed-CSI Schema Extensibility Hook (Never Label I/Q-Only as CSI)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TypedCSIProbeSpec:
    """Extensible schema placeholder for Phase 1 Typed-CSI legibility rows."""

    status: str = "NOT_RUN_PENDING_MASKED_TILER_ADMISSION"
    modality_label: str = "IQ_ONLY"
    required_tiler_contract: str = "(B, T, A, K) masked tiling + reconstruct_csi_from_embeddings"
    csi_endpoints: tuple[str, ...] = (
        "csi_packet_vs_subcarrier_change",
        "csi_link_gain_ordering",
        "csi_coherent_vs_unreferenced_phase",
    )
    rows: tuple[dict[str, Any], ...] = ()

    def validate_csi_metadata_ready(self, meta: CSIMetadata) -> dict[str, Any]:
        """Validate allowlist cleanliness of a typed CSI metadata stub without silent striding."""
        d = meta.to_allowlist_dict()
        keys = set(d.keys())
        forbidden = keys.intersection(FORBIDDEN_LEAK_KEYS)
        if forbidden:
            raise ValueError(f"Forbidden keys in CSI metadata: {sorted(forbidden)}")
        unknown = keys - ALLOWED_CSI_META_KEYS
        if unknown:
            raise ValueError(f"Non-allowlisted keys in CSI metadata: {sorted(unknown)}")
        return {
            "status": self.status,
            "allowlist_clean": True,
            "num_antennas": int(meta.num_antennas),
            "num_subcarriers": int(meta.num_subcarriers),
            "num_packets": int(meta.num_packets),
        }

    def to_report_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "modality_label": self.modality_label,
            "required_tiler_contract": self.required_tiler_contract,
            "csi_endpoints": list(self.csi_endpoints),
            "rows": [dict(r) for r in self.rows],
        }


# ---------------------------------------------------------------------------
# Phase 1 Twin Data Structures, Disjoint Generators & Compatibility Swaps
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Phase1Example:
    """Single Phase 1 waveform example with strict isolation between truth and probe input."""

    example_id: str
    split: str
    endpoint: str
    parent_group_id: str
    stratum_id: str
    template_id: str
    waveform: np.ndarray  # complex64 [8192]
    metadata: AcquisitionMetadata
    pair_id: str
    member_index: int
    polarity: int  # +1 or -1
    query_intervals: tuple[tuple[int, int], ...]  # ONLY query intervals (empty for onset_and_offset & open_signed_frequency!)
    target_value: Any  # int (+1/-1) for amplitude, float (nu) for freq, tuple (on, off) for timing, float (rad) for C5
    param_signature: tuple[Any, ...]
    donor_pair_id: str | None = None
    donor_target_value: Any = None


@dataclass(frozen=True)
class Phase1TwinPair:
    """Balanced twin pair (m0, m1) with opposite polarity or antipodal target."""

    pair_id: str
    endpoint: str
    split: str
    stratum_id: str
    template_id: str
    member_0: Phase1Example
    member_1: Phase1Example


@dataclass(frozen=True)
class Phase1EndpointSuite:
    """Complete split suite for one Phase 1 endpoint, including matched swaps."""

    endpoint: str
    split: str
    pairs: tuple[Phase1TwinPair, ...]
    swapped_pairs: tuple[Phase1TwinPair, ...]
    stratum_counts: dict[str, int]
    c5_bf16_power_equal_count: int = 0
    timing_meta_equal_count: int = 0


def wrap_pi(angle_rad: float | np.ndarray) -> float | np.ndarray:
    """Wrap angle(s) into [-pi, pi)."""
    if isinstance(angle_rad, np.ndarray):
        return (angle_rad + math.pi) % (2.0 * math.pi) - math.pi
    return float(((float(angle_rad) + math.pi) % (2.0 * math.pi)) - math.pi)


def _to_atomic_shim(ex: Phase1Example) -> AtomicWaveformExample:
    """Convert Phase1Example to AtomicWaveformExample for cross-split leakage verification."""
    return AtomicWaveformExample(
        example_id=ex.example_id,
        split=ex.split,
        family=ex.endpoint,
        subfamily="phase1_probe",
        parent_group_id=ex.parent_group_id,
        stratum_id=ex.stratum_id,
        pages=(ex.waveform,),
        metadata=(ex.metadata,),
        prompt_text="",
        required_slots=(),
        targets=(AtomicSlotTarget(slot=ex.endpoint, kind="scalar", value=0.0),),
        gold_evidence=ex.query_intervals,
        gold_json="{}",
        window_total_samples=PAGE_SAMPLES,
        answerable=True,
        param_signature=ex.param_signature,
        pair_id=ex.pair_id,
        polarity=ex.polarity,
        member_index=ex.member_index,
    )


def _mix_phase1_seed(seed_base: int, *tags: Any) -> int:
    msg = f"{seed_base}::" + "::".join(str(t) for t in tags)
    h = hashlib.sha256(msg.encode("utf-8")).digest()
    return int.from_bytes(h[:8], "little") % (2**31 - 1)


def _build_amp_templates(split: str) -> list[tuple[int, int, int, int]]:
    """8 disjoint (on_a, off_a, on_b, off_b) interval templates per split."""
    if split == "phase1_probe_train":
        # dur in [640, 1280], on_a in [256, 1536], on_b in [3840, 5120]
        return [
            (256, 256 + 640, 3840, 3840 + 640),
            (384, 384 + 768, 4096, 4096 + 768),
            (512, 512 + 896, 4224, 4224 + 896),
            (768, 768 + 1024, 4480, 4480 + 1024),
            (1024, 1024 + 1152, 4608, 4608 + 1152),
            (1152, 1152 + 1280, 4736, 4736 + 1280),
            (1408, 1408 + 768, 4992, 4992 + 1024),
            (1536, 1536 + 1024, 5120, 5120 + 896),
        ]
    # phase1_promotion: dur in [1408, 2176], disjoint positions/durations
    return [
        (128, 128 + 1408, 4608, 4608 + 1408),
        (256, 256 + 1536, 4864, 4864 + 1536),
        (384, 384 + 1664, 5120, 5120 + 1664),
        (512, 512 + 1792, 5376, 5376 + 1792),
        (640, 640 + 1920, 5504, 5504 + 1920),
        (768, 768 + 2048, 5632, 5632 + 2048),
        (896, 896 + 2176, 5760, 5760 + 2176),
        (1024, 1024 + 1664, 5888, 5888 + 1920),
    ]


def _build_c5_templates(split: str) -> list[tuple[int, int, int, int]]:
    """8 disjoint (on_1, off_1, on_2, off_2) pulse templates with gap >= 1024."""
    if split == "phase1_probe_train":
        # w in {768, 1024}, gap in [1024, 2304], on_1 in [256, 1792]
        return [
            (256, 256 + 768, 256 + 768 + 1024, 256 + 768 + 1024 + 768),
            (384, 384 + 768, 384 + 768 + 1536, 384 + 768 + 1536 + 1024),
            (512, 512 + 1024, 512 + 1024 + 1280, 512 + 1024 + 1280 + 768),
            (768, 768 + 1024, 768 + 1024 + 1792, 768 + 1024 + 1792 + 1024),
            (1024, 1024 + 768, 1024 + 768 + 2048, 1024 + 768 + 2048 + 768),
            (1280, 1280 + 1024, 1280 + 1024 + 1408, 1280 + 1024 + 1408 + 1024),
            (1536, 1536 + 768, 1536 + 768 + 2304, 1536 + 768 + 2304 + 1024),
            (1792, 1792 + 1024, 1792 + 1024 + 1920, 1792 + 1024 + 1920 + 768),
        ]
    # phase1_promotion: w in {1152, 1408}, gap in [2688, 4352], on_1 in [128, 1280]
    return [
        (128, 128 + 1152, 128 + 1152 + 2688, 128 + 1152 + 2688 + 1152),
        (256, 256 + 1152, 256 + 1152 + 3072, 256 + 1152 + 3072 + 1408),
        (384, 384 + 1408, 384 + 1408 + 2816, 384 + 1408 + 2816 + 1152),
        (512, 512 + 1408, 512 + 1408 + 3200, 512 + 1408 + 3200 + 1408),
        (640, 640 + 1152, 640 + 1152 + 3584, 640 + 1152 + 3584 + 1152),
        (768, 768 + 1152, 768 + 1152 + 3840, 768 + 1152 + 3840 + 1408),
        (896, 896 + 1408, 896 + 1408 + 4096, 896 + 1408 + 4096 + 1152),
        (1024, 1024 + 1152, 1024 + 1152 + 4352, 1024 + 1152 + 4352 + 1408),
    ]


def _make_raised_cosine_envelope(n_len: int, on_s: int, off_s: int, rise: int) -> np.ndarray:
    env = np.zeros(n_len, dtype=np.float64)
    env[on_s:off_s] = 1.0
    if rise > 0 and (off_s - on_s) >= 2 * rise:
        r = np.arange(rise, dtype=np.float64)
        taper = 0.5 - 0.5 * np.cos(math.pi * (r + 0.5) / float(rise))
        env[on_s : on_s + rise] = taper
        env[off_s - rise : off_s] = taper[::-1]
    return env


def generate_phase1_endpoint_suite(
    endpoint: str,
    *,
    split: str,
    num_pairs: int | None = None,
    seed: int | None = None,
    fe_power_check: ReversibleIQFrontend | None = None,
    fe_meta_check: ReversibleIQFrontend | None = None,
) -> Phase1EndpointSuite:
    """Generate a strictly disjoint, balanced Phase 1 paired suite + within-stratum swaps."""
    if endpoint not in PHASE1_ENDPOINTS:
        raise ValueError(f"endpoint must be in {PHASE1_ENDPOINTS}, got {endpoint!r}")
    if split not in PHASE1_SPLIT_NAMESPACES:
        raise ValueError(f"split must be in {tuple(PHASE1_SPLIT_NAMESPACES.keys())}, got {split!r}")

    ns = PHASE1_SPLIT_NAMESPACES[split]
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

    amp_tpls = _build_amp_templates(split)
    c5_tpls = _build_c5_templates(split)
    n_valid_choices = (
        (2048, 3584, 5120, 7168)
        if split == "phase1_probe_train"
        else (2560, 4096, 6144, 8192)
    )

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
                tpl_id = f"amp_tpl_{tpl_i}"
                base_amp = float(10.0 ** rng.uniform(-3.0, 1.5))
                sep_db = float(rng.uniform(4.5, 14.0))
                amp_hi = base_amp * (10.0 ** (sep_db / 20.0))
                amp_lo = base_amp
                noise_std = base_amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

                f_lo, f_hi = (0.05, 0.22) if split == "phase1_probe_train" else (0.23, 0.40)
                fa = float(rng.choice([-1.0, 1.0]) * rng.uniform(f_lo, f_hi))
                fb = float(rng.choice([-1.0, 1.0]) * rng.uniform(f_lo, f_hi))
                if split == "phase1_probe_train":
                    pha = float(rng.uniform(-math.pi, 0.0))
                    phb = float(rng.uniform(-math.pi, 0.0))
                else:
                    pha = float(rng.uniform(0.0, math.pi))
                    phb = float(rng.uniform(0.0, math.pi))

                noise = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
                def _amp_wave(aa: float, ab: float) -> np.ndarray:
                    w = noise.copy()
                    w[on_a:off_a] += aa * np.exp(1j * (2.0 * math.pi * fa * t[on_a:off_a] + pha))
                    w[on_b:off_b] += ab * np.exp(1j * (2.0 * math.pi * fb * t[on_b:off_b] + phb))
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
                    "phase1_amp",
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
                tpl_id = f"freq_nv_{n_val}"
                amp = float(10.0 ** rng.uniform(-3.0, 1.5))
                f_mag = float(rng.uniform(0.04, 0.42))
                nu0 = float(pol0) * f_mag
                nu1 = -nu0
                phi0 = float(rng.uniform(-math.pi, 0.0) if split == "phase1_probe_train" else rng.uniform(0.0, math.pi))
                noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
                noise = noise_std * (rng.standard_normal(n_val) + 1j * rng.standard_normal(n_val))

                x0 = np.zeros(n, dtype=np.complex64)
                x1 = np.zeros(n, dtype=np.complex64)
                x0[:n_val] = (amp * np.exp(1j * (2.0 * math.pi * nu0 * t[:n_val] + phi0)) + noise).astype(np.complex64)
                x1[:n_val] = (amp * np.exp(1j * (2.0 * math.pi * nu1 * t[:n_val] + phi0)) + noise).astype(np.complex64)
                meta = AcquisitionMetadata(
                    sample_rate_hz=fs_hz,
                    center_freq_hz=fc_hz,
                    valid_samples=n_val,
                    is_calibrated=False,
                    adc_fullscale=None,
                )
                assert_allowlist_clean(meta.to_allowlist_dict())
                q_ivs = ()  # no interval leakage
                sig_base = (
                    "phase1_freq",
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
                tpl_id = "timing_full_8192"
                if split == "phase1_probe_train":
                    dur = int(rng.integers(512, 1665))
                    on_lo = int(rng.integers(128, 2561))
                    on_hi = int(rng.integers(max(3840, on_lo + 1024), min(6145, n - dur - 64) + 1))
                    rise = int(rng.choice([0, 8, 16]))
                    f_mag = float(rng.uniform(0.05, 0.22))
                    phi0 = float(rng.uniform(-math.pi, 0.0))
                else:
                    dur = int(rng.integers(1792, 2945))
                    on_lo = int(rng.integers(256, 1793))
                    on_hi = int(rng.integers(max(2816, on_lo + 1024), min(4865, n - dur - 64) + 1))
                    rise = int(rng.choice([0, 24, 32]))
                    f_mag = float(rng.uniform(0.23, 0.40))
                    phi0 = float(rng.uniform(0.0, math.pi))

                on_0, on_1 = (on_lo, on_hi) if pol0 > 0 else (on_hi, on_lo)
                off_0, off_1 = on_0 + dur, on_1 + dur

                amp = float(10.0 ** rng.uniform(-3.0, 1.5))
                f_norm = float(rng.choice([-1.0, 1.0]) * f_mag)
                noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

                # Energy-matched cyclic shift of identical samples -> identical page_rms across m0 and m1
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

                q_ivs = ()  # ZERO answer-boundary leakage
                sig_base = (
                    "phase1_timing",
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
                tpl_id = f"c5_tpl_{tpl_i}"
                w_1 = off_1 - on_1
                w_2 = off_2 - on_2
                c_1 = 0.5 * float(on_1 + off_1)
                c_2 = 0.5 * float(on_2 + off_2)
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
                if split == "phase1_probe_train":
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
                    "phase1_c5",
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

    # Batched BF16 equality admission checks (100x faster than batch=1 per pair)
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
            # Timing swaps match window length & valid_samples ONLY (NOT target timing!)
            if endpoint == "onset_and_offset":
                ckey: tuple[Any, ...] = (int(p_item.member_0.metadata.valid_samples), PAGE_SAMPLES)
            else:
                ckey = (int(p_item.member_0.metadata.valid_samples), p_item.template_id)
            buckets.setdefault(ckey, []).append(k_idx)

        pi_map: dict[int, int] = {}
        for ckey, b_indices in buckets.items():
            if len(b_indices) < 2:
                raise RuntimeError(f"Swap bucket {ckey} in {stratum_id} has < 2 items")
            order = np.array(b_indices, dtype=int)
            swap_rng.shuffle(order)
            # For timing, ensure donor burst location differs by > 256 samples if possible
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


def verify_phase1_split_disjointness(
    existing_split_examples: Mapping[str, Sequence[AtomicWaveformExample]],
    phase1_train_suites: Mapping[str, Phase1EndpointSuite],
    phase1_promo_suites: Mapping[str, Phase1EndpointSuite],
) -> dict[str, Any]:
    """Verify zero overlap across all 8 atomic splits + 2 Phase 1 splits (10 splits total)."""
    # 1. Namespace metadata pool disjointness
    combined_ns: dict[str, Mapping[str, Any]] = {}
    combined_ns.update(SPLIT_NAMESPACES)
    combined_ns.update(PHASE1_SPLIT_NAMESPACES)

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

    # 2. Example-level multi-split check across all 10 splits
    split_map: dict[str, list[AtomicWaveformExample]] = {
        k: list(v) for k, v in existing_split_examples.items()
    }
    split_map["phase1_probe_train"] = [
        _to_atomic_shim(ex)
        for su in phase1_train_suites.values()
        for p in su.pairs
        for ex in (p.member_0, p.member_1)
    ]
    split_map["phase1_promotion"] = [
        _to_atomic_shim(ex)
        for su in phase1_promo_suites.values()
        for p in su.pairs
        for ex in (p.member_0, p.member_1)
    ]
    multi = verify_multi_split_zero_leakage(split_map)
    return {
        "namespace_pools_disjoint": bool(pool_ok),
        "total_splits": len(split_map),
        "multi_split_audit": multi,
        "passed": bool(pool_ok and multi["passed"]),
    }


# ---------------------------------------------------------------------------
# Position-Agnostic Pure-DSP Physical Reference & P0 Stress Checks
# ---------------------------------------------------------------------------


def _golden_section_max_single_tone(
    seg: np.ndarray,
    t_idx: np.ndarray,
    win: np.ndarray,
    lo_nu: float,
    hi_nu: float,
    iters: int = 24,
) -> float:
    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    a, b = float(lo_nu), float(hi_nu)
    c = b - inv_phi * (b - a)
    d = a + inv_phi * (b - a)
    wx = win * seg

    def _obj(nu: float) -> float:
        val = np.sum(wx * np.exp(-1j * 2.0 * math.pi * nu * t_idx))
        return float(abs(val))

    fc, fd = _obj(c), _obj(d)
    for _ in range(iters):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - inv_phi * (b - a)
            fc = _obj(c)
        else:
            a, c, fc = c, d, fd
            d = a + inv_phi * (b - a)
            fd = _obj(d)
    return 0.5 * (a + b)


def _dsp_estimate_c5_phase(
    x: np.ndarray,
    iv1: tuple[int, int],
    iv2: tuple[int, int],
    *,
    n_fft: int = 65536,
) -> float:
    on1, off1 = int(iv1[0]), int(iv1[1])
    on2, off2 = int(iv2[0]), int(iv2[1])
    s1 = x[on1:off1].astype(np.complex128)
    s2 = x[on2:off2].astype(np.complex128)
    w1 = np.hanning(len(s1))
    w2 = np.hanning(len(s2))
    z1 = np.fft.fft(s1 * w1, n=n_fft)
    z2 = np.fft.fft(s2 * w2, n=n_fft)
    pwr = (np.abs(z1) ** 2) + (np.abs(z2) ** 2)
    k_peak = int(np.argmax(pwr))
    f0_coarse = float(k_peak / n_fft if k_peak < n_fft // 2 else (k_peak - n_fft) / n_fft)

    t1 = np.arange(on1, off1, dtype=np.float64)
    t2 = np.arange(on2, off2, dtype=np.float64)
    wx1 = w1 * s1
    wx2 = w2 * s2
    half_bw = 1.5 / float(max(64, min(len(s1), len(s2))))

    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    a, b = f0_coarse - half_bw, f0_coarse + half_bw
    c = b - inv_phi * (b - a)
    d = a + inv_phi * (b - a)

    def _obj(nu: float) -> float:
        c1 = np.sum(wx1 * np.exp(-1j * 2.0 * math.pi * nu * t1))
        c2 = np.sum(wx2 * np.exp(-1j * 2.0 * math.pi * nu * t2))
        return float(abs(c1) + abs(c2))

    fc, fd = _obj(c), _obj(d)
    for _ in range(24):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - inv_phi * (b - a)
            fc = _obj(c)
        else:
            a, c, fc = c, d, fd
            d = a + inv_phi * (b - a)
            fd = _obj(d)
    f0_hat = 0.5 * (a + b)

    c1_f = np.sum(wx1 * np.exp(-1j * 2.0 * math.pi * f0_hat * t1))
    c2_f = np.sum(wx2 * np.exp(-1j * 2.0 * math.pi * f0_hat * t2))
    return float(np.angle(c2_f * np.conj(c1_f)))


def _dsp_estimate_onset_offset(x: np.ndarray, *, sub_block: int = 32) -> tuple[int, int]:
    """Exact 2-changepoint variance-reduction MLE over sub-blocks of 32 samples."""
    xc = x.astype(np.complex128)
    m_blocks = len(xc) // sub_block
    blocks = xc[: m_blocks * sub_block].reshape(m_blocks, sub_block)
    p = np.mean(np.abs(blocks) ** 2, axis=1)
    s_pref = np.zeros(m_blocks + 1, dtype=np.float64)
    np.cumsum(p, out=s_pref[1:])
    tot = float(s_pref[m_blocks])

    # Vectorized over all 0 <= a < b <= M with b-a >= 4 and M-(b-a) >= 4
    a_idx = np.arange(m_blocks + 1)[:, None]
    b_idx = np.arange(m_blocks + 1)[None, :]
    k_in = b_idx - a_idx
    k_out = m_blocks - k_in
    valid = (k_in >= 4) & (k_out >= 4)
    k_in_safe = np.where(valid, k_in, 1)
    k_out_safe = np.where(valid, k_out, 1)

    s_in = s_pref[b_idx] - s_pref[a_idx]
    s_out = tot - s_in
    mu_in = s_in / k_in_safe
    mu_out = s_out / k_out_safe
    score = np.where(valid & (mu_in > mu_out), (k_in * k_out / float(m_blocks)) * ((mu_in - mu_out) ** 2), -1.0)
    best_flat = int(np.argmax(score))
    a_best, b_best = divmod(best_flat, m_blocks + 1)
    return int(a_best * sub_block), int(b_best * sub_block)


def score_endpoint_prediction(
    endpoint: str,
    pred: Any,
    target_value: Any,
) -> bool:
    """Apply exact locked Phase 1 endpoint tolerance rule to a single member."""
    if endpoint == "amplitude_ordering":
        return int(pred) == int(target_value)
    if endpoint == "open_signed_frequency":
        nu_hat = float(pred)
        nu_true = float(target_value)
        if nu_hat == 0.0 or nu_true == 0.0:
            return False
        same_sign = (nu_hat > 0.0 and nu_true > 0.0) or (nu_hat < 0.0 and nu_true < 0.0)
        return bool(same_sign and abs(nu_hat - nu_true) <= (1.0 / 64.0))
    if endpoint == "onset_and_offset":
        on_hat, off_hat = float(pred[0]), float(pred[1])
        on_true, off_true = float(target_value[0]), float(target_value[1])
        return bool(abs(on_hat - on_true) <= 128.0 and abs(off_hat - off_true) <= 128.0)
    if endpoint == "continuous_c5_phase":
        err = abs(float(wrap_pi(float(pred) - float(target_value))))
        return bool(err <= (math.pi / 4.0))
    raise ValueError(f"Unknown endpoint: {endpoint!r}")


def dsp_estimate_example(x: np.ndarray, ex: Phase1Example) -> Any:
    """Position-agnostic pure-DSP physical estimator on one complex64 waveform."""
    ep = ex.endpoint
    if ep == "amplitude_ordering":
        (on_a, off_a), (on_b, off_b) = ex.query_intervals
        rms_a = float(np.sqrt(np.mean(np.abs(x[on_a:off_a].astype(np.complex128)) ** 2)))
        rms_b = float(np.sqrt(np.mean(np.abs(x[on_b:off_b].astype(np.complex128)) ** 2)))
        return 1 if rms_a >= rms_b else -1
    if ep == "open_signed_frequency":
        n_v = max(16, int(ex.metadata.valid_samples))
        seg = x[:n_v].astype(np.complex128)
        win = np.hanning(n_v)
        n_fft = 65536
        z = np.fft.fft(seg * win, n=n_fft)
        k_pk = int(np.argmax(np.abs(z)))
        nu0 = float(k_pk / n_fft if k_pk < n_fft // 2 else (k_pk - n_fft) / n_fft)
        t_idx = np.arange(n_v, dtype=np.float64)
        return _golden_section_max_single_tone(seg, t_idx, win, nu0 - 1.0 / n_v, nu0 + 1.0 / n_v)
    if ep == "onset_and_offset":
        return _dsp_estimate_onset_offset(x)
    if ep == "continuous_c5_phase":
        iv1, iv2 = ex.query_intervals
        return _dsp_estimate_c5_phase(x, iv1, iv2)
    raise ValueError(f"Unknown endpoint: {ep!r}")


def evaluate_dsp_references_for_suite(
    suite: Phase1EndpointSuite,
    frontend: ReversibleIQFrontend,
    *,
    batch_size: int = 128,
    bf16_emb_m0: torch.Tensor | None = None,
    bf16_emb_m1: torch.Tensor | None = None,
) -> dict[str, Any]:
    """Evaluate raw_dsp_reference and bf16_inverted_reference on a Phase 1 suite."""
    ep = suite.endpoint
    pairs = list(suite.pairs)
    dev = frontend.raw_proj.log_beta.device

    raw_pair_ok: list[int] = []
    bf16_pair_ok: list[int] = []

    bsz = max(1, int(batch_size))
    x_hat_0_all: list[np.ndarray] = []
    x_hat_1_all: list[np.ndarray] = []
    with torch.inference_mode():
        for st in range(0, len(pairs), bsz):
            sub = pairs[st : st + bsz]
            en = st + len(sub)
            if bf16_emb_m0 is not None and bf16_emb_m1 is not None:
                emb0 = bf16_emb_m0[st:en].to(dev)
                emb1 = bf16_emb_m1[st:en].to(dev)
            else:
                bx0 = np.stack([p.member_0.waveform for p in sub], axis=0)
                bx1 = np.stack([p.member_1.waveform for p in sub], axis=0)
                bm0 = [p.member_0.metadata for p in sub]
                bm1 = [p.member_1.metadata for p in sub]
                emb0 = frontend(bx0, bm0, out_dtype=torch.bfloat16)
                emb1 = frontend(bx1, bm1, out_dtype=torch.bfloat16)
            rec0 = frontend.reconstruct_raw_from_embeddings(emb0).cpu().numpy()
            rec1 = frontend.reconstruct_raw_from_embeddings(emb1).cpu().numpy()
            x_hat_0_all.extend(rec0[i] for i in range(len(sub)))
            x_hat_1_all.extend(rec1[i] for i in range(len(sub)))
            if dev.type == "cuda":
                del emb0, emb1

    for idx, p in enumerate(pairs):
        pr0 = dsp_estimate_example(p.member_0.waveform, p.member_0)
        pr1 = dsp_estimate_example(p.member_1.waveform, p.member_1)
        ok_raw = int(
            score_endpoint_prediction(ep, pr0, p.member_0.target_value)
            and score_endpoint_prediction(ep, pr1, p.member_1.target_value)
        )
        raw_pair_ok.append(ok_raw)

        pb0 = dsp_estimate_example(x_hat_0_all[idx], p.member_0)
        pb1 = dsp_estimate_example(x_hat_1_all[idx], p.member_1)
        ok_bf16 = int(
            score_endpoint_prediction(ep, pb0, p.member_0.target_value)
            and score_endpoint_prediction(ep, pb1, p.member_1.target_value)
        )
        bf16_pair_ok.append(ok_bf16)

    raw_acc = float(np.mean(raw_pair_ok))
    bf16_acc = float(np.mean(bf16_pair_ok))
    return {
        "raw_dsp_acc": raw_acc,
        "bf16_inverted_acc": bf16_acc,
        "bf16_inversion_drop_pp": float((raw_acc - bf16_acc) * 100.0),
        "raw_pair_outcomes": raw_pair_ok,
        "bf16_pair_outcomes": bf16_pair_ok,
    }


def run_phase1_p0_stress_checks(
    frontend: ReversibleIQFrontend,
    *,
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
    num_c5_pairs: int = 32,
    batch_size: int = 64,
) -> dict[str, Any]:
    """Run P0 stress preservation audit (isometry, BF16 NRMSE, silence, -30 dBc, C5)."""
    frontend.eval()
    clones = clone_frontend_ablation_modes(frontend)
    fe_full = clones["full"]
    fe_pow = clones["power_only"]

    iso_err = float(fe_full.max_isometry_error()["max"])

    pages, metas, recs = generate_stress_suite_1000(num_pages=int(num_stress_pages), seed=14001)
    recon = np.zeros_like(pages)
    with torch.inference_mode():
        for st in range(0, len(pages), batch_size):
            en = min(st + batch_size, len(pages))
            emb = fe_full(pages[st:en], metas[st:en], out_dtype=torch.bfloat16)
            recon[st:en] = fe_full.reconstruct_raw_from_embeddings(emb).cpu().numpy()

    nz_nrmse = [
        float(
            np.linalg.norm(recon[i].astype(np.complex128) - pages[i].astype(np.complex128))
            / np.linalg.norm(pages[i].astype(np.complex128))
        )
        for i, r in enumerate(recs)
        if r.is_nonzero and r.in_operating_range
    ]
    sil_vals = [float(np.max(np.abs(recon[i]))) for i, r in enumerate(recs) if not r.is_nonzero]
    nrmse_lt_2pct_frac = float(np.mean(np.array(nz_nrmse, dtype=np.float64) < 0.02)) if nz_nrmse else 0.0
    silence_max_abs = float(max(sil_vals)) if sil_vals else 0.0

    w_pages, w_metas, w_recs = generate_weak_component_suite(num_cases=int(num_weak_cases), dbc=-30.0, seed=14099)
    w_recon = np.zeros_like(w_pages)
    with torch.inference_mode():
        for st in range(0, len(w_pages), batch_size):
            en = min(st + batch_size, len(w_pages))
            emb_w = fe_full(w_pages[st:en], w_metas[st:en], out_dtype=torch.bfloat16)
            w_recon[st:en] = fe_full.reconstruct_raw_from_embeddings(emb_w).cpu().numpy()
    weak_metrics = evaluate_weak_component_recovery(w_pages, w_recon, w_recs)
    weak_rec = float(weak_metrics["joint_sign_phase_recovery"])

    c5_dict = generate_c5_phase_collision_pairs(num_pairs=int(num_c5_pairs), seed=14555)
    sp_p, sp_m, sp_meta = c5_dict["separated_pulse_pairs"]
    with torch.inference_mode():
        ep0_f32 = fe_pow(sp_p, sp_meta)
        ep1_f32 = fe_pow(sp_m, sp_meta)
        ef0_bf16 = fe_full(sp_p, sp_meta, out_dtype=torch.bfloat16)
        ef1_bf16 = fe_full(sp_m, sp_meta, out_dtype=torch.bfloat16)
        c5_sep_power_max_diff = float((ep0_f32 - ep1_f32).abs().max().item())
        c5_sep_full_mean_l2 = float((ef0_bf16.float() - ef1_bf16.float()).flatten(1).norm(dim=-1).mean().item())
        c5_full_diff = sum(1 for i in range(len(sp_meta)) if not torch.equal(ef0_bf16[i], ef1_bf16[i]))

    # Also verify exact BF16 power_only torch.equal on antipodal C5 collision pairs
    c5_anti_suite = generate_phase1_endpoint_suite(
        "continuous_c5_phase",
        split="phase1_promotion",
        num_pairs=max(16, int(num_c5_pairs)),
        fe_power_check=fe_pow,
    )
    c5_pow_eq = int(c5_anti_suite.c5_bf16_power_equal_count)

    passed = bool(
        iso_err < 1e-4
        and nrmse_lt_2pct_frac >= 0.99
        and silence_max_abs == 0.0
        and weak_rec >= 0.95
        and c5_sep_power_max_diff < 5e-5
        and c5_sep_full_mean_l2 > 0.5
        and c5_pow_eq == len(c5_anti_suite.pairs)
        and c5_full_diff == len(sp_meta)
    )
    return {
        "passed": passed,
        "isometry_max_error": iso_err,
        "bf16_nrmse_lt_2pct_frac": nrmse_lt_2pct_frac,
        "silence_max_abs": silence_max_abs,
        "weak_30dbc_recovery": weak_rec,
        "c5_sep_power_max_diff": c5_sep_power_max_diff,
        "c5_sep_full_mean_l2": c5_sep_full_mean_l2,
        "c5_sep_power_equal_count": int(c5_pow_eq),
        "c5_sep_full_diff_count": int(c5_full_diff),
        "c5_sep_total_pairs": int(len(c5_anti_suite.pairs)),
        "num_stress_pages": int(num_stress_pages),
        "num_weak_cases": int(num_weak_cases),
    }


# ---------------------------------------------------------------------------
# Coordinate Features, Row Masking & Capped External Readers (<= 250k Params)
# ---------------------------------------------------------------------------


def build_phase1_coord_features(examples: Sequence[Phase1Example]) -> torch.Tensor:
    """Build [B, 92, 16] physical coordinate features with zero answer-boundary leakage.

    Channels:
      0..2: [is_raw, is_spec, is_meta]
      3:    pos_norm in [0, 1]
      4..6: [s64, s256, s1024] one-hot for spectral tokens
      7:    tok_valid_frac in [0, 1]
      8..9: [fs_log_norm, has_fs]
      10..13: [i1_overlap, i1_flag, i2_overlap, i2_flag] (STRICTLY 0.0 for timing & open_freq)
      14:   window_valid_frac
      15:   is_calibrated
    """
    bsz = len(examples)
    coords = torch.zeros((bsz, TOTAL_PAGE_TOKENS, PHASE1_COORD_DIM), dtype=torch.float32)

    # Static structural channels shared across batch
    coords[:, :NUM_RAW_TOKENS, 0] = 1.0
    coords[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, 1] = 1.0
    coords[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS :, 2] = 1.0

    raw_centers = (torch.arange(NUM_RAW_TOKENS, dtype=torch.float32) + 0.5) / float(NUM_RAW_TOKENS)
    coords[:, :NUM_RAW_TOKENS, 3] = raw_centers.unsqueeze(0)

    spec_pos = (torch.arange(SPEC_TIME_REGIONS, dtype=torch.float32) + 0.5) / float(SPEC_TIME_REGIONS)
    for s_idx in range(3):
        st = NUM_RAW_TOKENS + s_idx * SPEC_TIME_REGIONS
        en = st + SPEC_TIME_REGIONS
        coords[:, st:en, 3] = spec_pos.unsqueeze(0)
        coords[:, st:en, 4 + s_idx] = 1.0

    meta_pos = torch.linspace(0.0, 1.0, NUM_META_TOKENS, dtype=torch.float32)
    coords[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS :, 3] = meta_pos.unsqueeze(0)

    raw_starts = torch.arange(NUM_RAW_TOKENS, dtype=torch.float32) * float(SAMPLES_PER_RAW_TOKEN)
    raw_ends = raw_starts + float(SAMPLES_PER_RAW_TOKEN)
    spec_win_w = float(PAGE_SAMPLES) / float(SPEC_TIME_REGIONS)
    spec_starts = torch.arange(SPEC_TIME_REGIONS, dtype=torch.float32) * spec_win_w
    spec_ends = spec_starts + spec_win_w

    for b_idx, ex in enumerate(examples):
        m = ex.metadata
        n_val = max(0, min(PAGE_SAMPLES, int(m.valid_samples)))
        win_frac = float(n_val) / float(PAGE_SAMPLES)
        coords[b_idx, :NUM_RAW_TOKENS, 7] = torch.clamp((float(n_val) - raw_starts) / float(SAMPLES_PER_RAW_TOKEN), 0.0, 1.0)
        for s_idx in range(3):
            st = NUM_RAW_TOKENS + s_idx * SPEC_TIME_REGIONS
            en = st + SPEC_TIME_REGIONS
            coords[b_idx, st:en, 7] = torch.clamp((float(n_val) - spec_starts) / spec_win_w, 0.0, 1.0)
        coords[b_idx, NUM_RAW_TOKENS + NUM_SPEC_TOKENS :, 7] = 1.0 if n_val > 0 else 0.0

        has_fs = 1.0 if (m.sample_rate_hz is not None and float(m.sample_rate_hz) > 0.0) else 0.0
        fs_log = ((math.log10(float(m.sample_rate_hz)) - 3.0) / 6.0) if has_fs > 0.5 else 0.0
        coords[b_idx, :, 8] = float(fs_log)
        coords[b_idx, :, 9] = float(has_fs)
        coords[b_idx, :, 14] = float(win_frac)
        coords[b_idx, :, 15] = 1.0 if bool(m.is_calibrated) else 0.0

        # Query intervals ONLY (empty for onset_and_offset & open_signed_frequency -> strictly 0.0!)
        if ex.endpoint in ("amplitude_ordering", "continuous_c5_phase") and len(ex.query_intervals) >= 2:
            for iv_i in range(2):
                iv_on, iv_off = float(ex.query_intervals[iv_i][0]), float(ex.query_intervals[iv_i][1])
                iv_len = max(1.0, iv_off - iv_on)
                ov_raw = torch.clamp(
                    torch.minimum(raw_ends, torch.tensor(iv_off)) - torch.maximum(raw_starts, torch.tensor(iv_on)),
                    min=0.0,
                ) / float(SAMPLES_PER_RAW_TOKEN)
                ov_spec = torch.clamp(
                    torch.minimum(spec_ends, torch.tensor(iv_off)) - torch.maximum(spec_starts, torch.tensor(iv_on)),
                    min=0.0,
                ) / min(spec_win_w, iv_len)
                col_ov = 10 + 2 * iv_i
                col_fl = 11 + 2 * iv_i
                coords[b_idx, :NUM_RAW_TOKENS, col_ov] = ov_raw
                for s_idx in range(3):
                    st = NUM_RAW_TOKENS + s_idx * SPEC_TIME_REGIONS
                    en = st + SPEC_TIME_REGIONS
                    coords[b_idx, st:en, col_ov] = ov_spec
                coords[b_idx, :, col_fl] = 1.0

    return coords


def build_phase1_token_valid_mask(examples: Sequence[Phase1Example]) -> torch.Tensor:
    bsz = len(examples)
    mask = torch.ones((bsz, TOTAL_PAGE_TOKENS), dtype=torch.bool)
    for b_idx, ex in enumerate(examples):
        n_val = max(0, min(PAGE_SAMPLES, int(ex.metadata.valid_samples)))
        if n_val == 0:
            mask[b_idx, :] = False
        elif n_val < PAGE_SAMPLES:
            valid_raw = (n_val + SAMPLES_PER_RAW_TOKEN - 1) // SAMPLES_PER_RAW_TOKEN
            if valid_raw < NUM_RAW_TOKENS:
                mask[b_idx, valid_raw:NUM_RAW_TOKENS] = False
    return mask


def apply_probe_row_mask(tokens: torch.Tensor, row_mode: str) -> torch.Tensor:
    """Explicitly mask phase/raw or spectral channels BEFORE any learned probe branch."""
    if row_mode == "power_only":
        out = tokens.clone()
        out[:, :NUM_RAW_TOKENS, :] = 0.0
        return out
    if row_mode == "metadata_only":
        out = tokens.clone()
        out[:, : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :] = 0.0
        return out
    return tokens


def count_trainable_params(module: nn.Module) -> int:
    return sum(int(p.numel()) for p in module.parameters() if p.requires_grad)


class Phase1LinearProbe(nn.Module):
    """Fixed coordinate-weighted pooling into K=19 vectors + regularized linear readout."""

    NUM_POOLED_VECS: int = 19

    def __init__(self, d_model: int, out_dim: int) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.out_dim = int(out_dim)
        self.head = nn.Linear(self.NUM_POOLED_VECS * self.d_model, self.out_dim)
        n_params = count_trainable_params(self)
        if n_params > PHASE1_MAX_READER_PARAMS:
            raise ValueError(f"Phase1LinearProbe exceeded param cap {PHASE1_MAX_READER_PARAMS}: {n_params}")

    def pool_tokens(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        x = tokens.to(dtype=torch.float32)
        m = token_valid_mask.to(dtype=torch.float32, device=x.device).unsqueeze(-1)
        x = x * m
        pooled: list[torch.Tensor] = []

        # 8 raw time-octile means
        for k in range(8):
            sl = slice(k * 8, (k + 1) * 8)
            den = m[:, sl, :].sum(dim=1).clamp(min=1.0)
            pooled.append(x[:, sl, :].sum(dim=1) / den)

        # 3 spectral scale means
        for s_idx in range(3):
            sl = slice(NUM_RAW_TOKENS + s_idx * 8, NUM_RAW_TOKENS + (s_idx + 1) * 8)
            den = m[:, sl, :].sum(dim=1).clamp(min=1.0)
            pooled.append(x[:, sl, :].sum(dim=1) / den)

        # 4 metadata tokens
        for j in range(NUM_META_TOKENS):
            pooled.append(x[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS + j, :])

        # 2 interval-1 weighted means (raw, spec) and 2 interval-2 weighted means
        cf = coord_feats.to(dtype=torch.float32, device=x.device)
        for iv_i in range(2):
            ov = cf[:, :, 10 + 2 * iv_i] * m.squeeze(-1)
            fl = cf[:, 0, 11 + 2 * iv_i].unsqueeze(-1)
            ov_raw = ov[:, :NUM_RAW_TOKENS].unsqueeze(-1)
            ov_spec = ov[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS].unsqueeze(-1)
            p_raw = (x[:, :NUM_RAW_TOKENS, :] * ov_raw).sum(dim=1) / ov_raw.sum(dim=1).clamp(min=1e-6)
            p_spec = (x[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :] * ov_spec).sum(dim=1) / ov_spec.sum(
                dim=1
            ).clamp(min=1e-6)
            pooled.append(p_raw * fl)
            pooled.append(p_spec * fl)

        return torch.cat(pooled, dim=-1)

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        feats = self.pool_tokens(tokens, coord_feats, token_valid_mask)
        return self.head(feats)


class Phase1ShallowProbe(nn.Module):
    """Capped <=250k shallow reader: Linear(D, 64) + coord_proj + width-64 AttnPool + 2-layer MLP."""

    def __init__(
        self,
        d_model: int,
        out_dim: int,
        *,
        coord_dim: int = PHASE1_COORD_DIM,
        width: int = PHASE1_PROBE_WIDTH,
        num_heads: int = PHASE1_NUM_HEADS,
        num_queries: int = PHASE1_NUM_POOL_QUERIES,
    ) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.out_dim = int(out_dim)
        self.width = int(width)
        self.num_queries = int(num_queries)

        self.tok_proj = nn.Linear(self.d_model, self.width)
        self.coord_proj = nn.Linear(int(coord_dim), self.width, bias=False)
        self.in_norm = nn.LayerNorm(self.width)
        self.self_attn = nn.MultiheadAttention(self.width, int(num_heads), batch_first=True)
        self.sa_norm = nn.LayerNorm(self.width)
        self.pool_queries = nn.Parameter(torch.randn(1, self.num_queries, self.width) * 0.02)
        self.pool_attn = nn.MultiheadAttention(self.width, int(num_heads), batch_first=True)
        self.pool_norm = nn.LayerNorm(self.width)
        self.mlp = nn.Sequential(
            nn.Linear(self.num_queries * self.width, 128),
            nn.GELU(),
            nn.LayerNorm(128),
            nn.Linear(128, self.out_dim),
        )
        n_params = count_trainable_params(self)
        if n_params > PHASE1_MAX_READER_PARAMS:
            raise ValueError(f"Phase1ShallowProbe exceeded param cap {PHASE1_MAX_READER_PARAMS}: {n_params}")

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        x = tokens.to(dtype=torch.float32)
        vm = token_valid_mask.to(dtype=torch.bool, device=x.device)
        x = x * vm.unsqueeze(-1).to(dtype=torch.float32)
        h = self.in_norm(self.tok_proj(x) + self.coord_proj(coord_feats.to(dtype=torch.float32, device=x.device)))

        kpm = ~vm
        # Ensure at least 1 unmasked key if a pathological sample has all False
        all_masked = kpm.all(dim=1)
        if bool(all_masked.any().item()):
            kpm = kpm.clone()
            kpm[all_masked, 0] = False

        sa_out, _ = self.self_attn(h, h, h, key_padding_mask=kpm, need_weights=False)
        h = self.sa_norm(h + sa_out)
        q = self.pool_queries.expand(x.shape[0], -1, -1)
        p_out, _ = self.pool_attn(q, h, h, key_padding_mask=kpm, need_weights=False)
        p_flat = self.pool_norm(p_out).reshape(x.shape[0], self.num_queries * self.width)
        return self.mlp(p_flat)


def _endpoint_out_dim(endpoint: str) -> int:
    if endpoint in ("amplitude_ordering", "open_signed_frequency"):
        return 1
    return 2


def _build_targets_tensor(endpoint: str, examples: Sequence[Phase1Example]) -> torch.Tensor:
    if endpoint == "amplitude_ordering":
        vals = [1.0 if int(ex.target_value) > 0 else 0.0 for ex in examples]
        return torch.tensor(vals, dtype=torch.float32).unsqueeze(-1)
    if endpoint == "open_signed_frequency":
        vals = [float(ex.target_value) for ex in examples]
        return torch.tensor(vals, dtype=torch.float32).unsqueeze(-1)
    if endpoint == "onset_and_offset":
        vals = [[float(ex.target_value[0]) / float(PAGE_SAMPLES), float(ex.target_value[1]) / float(PAGE_SAMPLES)] for ex in examples]
        return torch.tensor(vals, dtype=torch.float32)
    if endpoint == "continuous_c5_phase":
        vals = [[math.cos(float(ex.target_value)), math.sin(float(ex.target_value))] for ex in examples]
        return torch.tensor(vals, dtype=torch.float32)
    raise ValueError(f"Unknown endpoint: {endpoint!r}")


def _compute_probe_loss(endpoint: str, pred: torch.Tensor, target: torch.Tensor) -> torch.Tensor:
    if endpoint == "amplitude_ordering":
        return F.binary_cross_entropy_with_logits(pred, target)
    if endpoint in ("open_signed_frequency", "onset_and_offset"):
        return F.smooth_l1_loss(pred, target, beta=0.01)
    if endpoint == "continuous_c5_phase":
        pred_n = F.normalize(pred, p=2, dim=-1, eps=1e-6)
        cos_sim = (pred_n * target).sum(dim=-1)
        norm_pen = ((pred.pow(2).sum(dim=-1) - 1.0) ** 2) * 0.1
        return (1.0 - cos_sim + norm_pen).mean()
    raise ValueError(f"Unknown endpoint: {endpoint!r}")


def _decode_probe_predictions(endpoint: str, pred: torch.Tensor) -> list[Any]:
    arr = pred.detach().cpu().numpy()
    if endpoint == "amplitude_ordering":
        return [1 if float(arr[i, 0]) >= 0.0 else -1 for i in range(arr.shape[0])]
    if endpoint == "open_signed_frequency":
        return [float(arr[i, 0]) for i in range(arr.shape[0])]
    if endpoint == "onset_and_offset":
        return [
            (float(arr[i, 0]) * float(PAGE_SAMPLES), float(arr[i, 1]) * float(PAGE_SAMPLES))
            for i in range(arr.shape[0])
        ]
    if endpoint == "continuous_c5_phase":
        return [float(math.atan2(float(arr[i, 1]), float(arr[i, 0]))) for i in range(arr.shape[0])]
    raise ValueError(f"Unknown endpoint: {endpoint!r}")


def _equalize_timing_twin_meta_only_bf16(
    fe_meta_check: ReversibleIQFrontend,
    xw0: np.ndarray,
    xw1: np.ndarray,
    metadata: AcquisitionMetadata,
    em0_row: torch.Tensor,
    pair_id: str,
) -> np.ndarray:
    """Deterministic two-stage BF16 meta_only equalization for shifted timing twins."""
    p0_sum = float(np.sum(np.abs(xw0.astype(np.complex128)) ** 2))
    p1_sum = float(np.sum(np.abs(xw1.astype(np.complex128)) ** 2))
    s_base = math.sqrt(p0_sum / p1_sum) if p1_sum > 0.0 else 1.0

    dev = fe_meta_check.meta_proj.log_beta.device
    t0 = _as_complex_page_tensor(xw0[None, :], device=dev)
    t1 = _as_complex_page_tensor(xw1[None, :], device=dev)
    r0 = float(torch.sqrt((t0.real.pow(2) + t0.imag.pow(2)).sum(dim=-1) / float(PAGE_SAMPLES)).item())
    r1 = float(torch.sqrt((t1.real.pow(2) + t1.imag.pow(2)).sum(dim=-1) / float(PAGE_SAMPLES)).item())
    signs = (1, -1) if r0 >= r1 else (-1, 1)

    target_row = em0_row[0] if em0_row.ndim == 3 else em0_row

    # Stage 1: batched uniform complex64-representable nudge
    offsets = [0] + [sg * k for k in range(1, 33) for sg in signs]
    cands_u = np.stack(
        [(xw1 * (s_base * (1.0 + float(k) * 6.0e-8))).astype(np.complex64) for k in offsets],
        axis=0,
    )
    em_c = _encode_meta_only_batch(
        fe_meta_check, cands_u, [metadata] * len(offsets), out_dtype=torch.bfloat16
    )
    for ci in range(len(offsets)):
        if torch.equal(target_row, em_c[ci]):
            return cands_u[ci]

    # Stage 2: batched sub-ULP fallback on top-64/256/1024 largest-magnitude samples
    base_cand = (xw1 * s_base).astype(np.complex64)
    order = np.argsort(np.abs(base_cand), kind="stable")[::-1]
    sub_offsets = [sg * k for k in range(1, 33) for sg in signs]
    for count in (64, 256, 1024):
        idx_sel = order[: min(int(count), base_cand.shape[0])]
        cands_s = np.repeat(base_cand[None, :], len(sub_offsets), axis=0)
        for ci, k in enumerate(sub_offsets):
            cands_s[ci, idx_sel] = (cands_s[ci, idx_sel] * (1.0 + float(k) * 6.0e-8)).astype(np.complex64)
        em_s = _encode_meta_only_batch(
            fe_meta_check, cands_s, [metadata] * len(sub_offsets), out_dtype=torch.bfloat16
        )
        for ci in range(len(sub_offsets)):
            if torch.equal(target_row, em_s[ci]):
                return cands_s[ci]

    raise RuntimeError(f"Timing twin failed exact BF16 meta_only equality for {pair_id}")


def _encode_meta_only_batch(
    fe_meta: ReversibleIQFrontend,
    iq: np.ndarray,
    metadata: Sequence[AcquisitionMetadata],
    *,
    out_dtype: torch.dtype,
) -> torch.Tensor:
    """Bit-identical fast path for meta_only tokens [B, 92, D] without unused STFT/raw QR."""
    if fe_meta.ablation_mode != "meta_only":
        return fe_meta(iq, metadata, out_dtype=out_dtype)
    dev = fe_meta.meta_proj.log_beta.device
    iq_t = _as_complex_page_tensor(iq, device=dev)
    bsz = iq_t.shape[0]
    valid_samples = torch.tensor(
        [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in metadata],
        device=dev,
        dtype=torch.long,
    )
    sample_idx = torch.arange(PAGE_SAMPLES, device=dev).unsqueeze(0)
    vmask = sample_idx < valid_samples.unsqueeze(1)
    x_clean = torch.where(vmask, iq_t, torch.zeros_like(iq_t))
    page_pow = (x_clean.real.pow(2) + x_clean.imag.pow(2)).sum(dim=-1) / valid_samples.float().clamp(min=1.0)
    page_rms = torch.sqrt(page_pow.clamp(min=0.0))
    meta_feats = build_metadata_features(metadata, page_rms, device=dev)
    meta_emb = fe_meta.meta_proj(meta_feats)
    out = torch.zeros((bsz, TOTAL_PAGE_TOKENS, fe_meta.hidden_size), dtype=torch.float32, device=dev)
    out[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS :, :] = meta_emb
    return out.to(dtype=out_dtype)


def _encode_power_only_batch(
    fe_pow: ReversibleIQFrontend,
    iq: np.ndarray,
    metadata: Sequence[AcquisitionMetadata],
    *,
    out_dtype: torch.dtype,
) -> torch.Tensor:
    """Bit-identical fast path for power_only tokens [B, 92, D] without unused raw QR."""
    if fe_pow.ablation_mode != "power_only":
        return fe_pow(iq, metadata, out_dtype=out_dtype)
    dev = fe_pow.spec_proj.log_beta.device
    iq_t = _as_complex_page_tensor(iq, device=dev)
    bsz = iq_t.shape[0]
    valid_samples = torch.tensor(
        [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in metadata],
        device=dev,
        dtype=torch.long,
    )
    spec_feats = build_spectral_coherence_features(iq_t, valid_samples, power_only=True)
    sample_idx = torch.arange(PAGE_SAMPLES, device=dev).unsqueeze(0)
    vmask = sample_idx < valid_samples.unsqueeze(1)
    x_clean = torch.where(vmask, iq_t, torch.zeros_like(iq_t))
    page_pow = (x_clean.real.pow(2) + x_clean.imag.pow(2)).sum(dim=-1) / valid_samples.float().clamp(min=1.0)
    page_rms = torch.sqrt(page_pow.clamp(min=0.0))
    meta_feats = build_metadata_features(metadata, page_rms, device=dev)
    spec_emb = fe_pow.spec_proj(spec_feats)
    meta_emb = fe_pow.meta_proj(meta_feats)
    out = torch.zeros((bsz, TOTAL_PAGE_TOKENS, fe_pow.hidden_size), dtype=torch.float32, device=dev)
    out[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :] = spec_emb
    out[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS :, :] = meta_emb
    return out.to(dtype=out_dtype)


def _encode_suite_examples(
    frontend: ReversibleIQFrontend,
    examples: Sequence[Phase1Example],
    *,
    out_dtype: torch.dtype,
    row_mode: str,
    batch_size: int = 128,
) -> torch.Tensor:
    dev = frontend.raw_proj.log_beta.device
    chunks: list[torch.Tensor] = []
    with torch.inference_mode():
        for st in range(0, len(examples), max(1, int(batch_size))):
            sub = examples[st : st + max(1, int(batch_size))]
            bx = np.stack([ex.waveform for ex in sub], axis=0)
            bm = [ex.metadata for ex in sub]
            if row_mode == "metadata_only" and frontend.ablation_mode == "meta_only":
                emb = _encode_meta_only_batch(frontend, bx, bm, out_dtype=out_dtype)
            elif row_mode == "power_only" and frontend.ablation_mode == "power_only":
                emb = _encode_power_only_batch(frontend, bx, bm, out_dtype=out_dtype)
            else:
                emb = frontend(bx, bm, out_dtype=out_dtype)
            emb = apply_probe_row_mask(emb, row_mode)
            chunks.append(emb.cpu())
            if dev.type == "cuda":
                del emb
    return torch.cat(chunks, dim=0)


def fit_phase1_probe(
    *,
    endpoint: str,
    probe_kind: str,
    row_mode: str,
    train_tokens: torch.Tensor,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example],
    d_model: int,
    device: torch.device | str = "cpu",
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    seed: int = PHASE1_PROBE_FIT_SEED,
) -> nn.Module:
    """Fit a capped Phase 1 external reader on probe_train and return it frozen."""
    torch.manual_seed(int(seed))
    dev = torch.device(device)
    out_dim = _endpoint_out_dim(endpoint)
    if probe_kind == "linear":
        probe: nn.Module = Phase1LinearProbe(d_model=d_model, out_dim=out_dim)
    elif probe_kind == "shallow":
        probe = Phase1ShallowProbe(d_model=d_model, out_dim=out_dim)
    else:
        raise ValueError(f"Unknown probe_kind={probe_kind!r}")

    probe.to(dev)
    probe.train()
    n_samples = train_tokens.shape[0]
    y_all = _build_targets_tensor(endpoint, train_examples)

    opt = torch.optim.AdamW(probe.parameters(), lr=float(lr), weight_decay=float(weight_decay))
    total_steps = max(1, int(epochs) * max(1, (n_samples + batch_size - 1) // batch_size))
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=total_steps, eta_min=float(lr) * 0.05)

    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    for _ep in range(max(1, int(epochs))):
        perm = torch.randperm(n_samples, generator=gen)
        for st in range(0, n_samples, batch_size):
            idx = perm[st : st + batch_size]
            bx = apply_probe_row_mask(train_tokens[idx], row_mode).to(dev, non_blocking=True)
            bc = train_coords[idx].to(dev, non_blocking=True)
            bm = train_mask[idx].to(dev, non_blocking=True)
            by = y_all[idx].to(dev, non_blocking=True)

            opt.zero_grad(set_to_none=True)
            pred = probe(bx, bc, bm)
            loss = _compute_probe_loss(endpoint, pred, by)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(probe.parameters(), 1.0)
            opt.step()
            sched.step()

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)
    return probe


@torch.no_grad()
def evaluate_probe_on_pairs(
    *,
    endpoint: str,
    probe: nn.Module,
    row_mode: str,
    pairs: Sequence[Phase1TwinPair],
    tokens_m0: torch.Tensor,
    tokens_m1: torch.Tensor,
    coords_m0: torch.Tensor,
    coords_m1: torch.Tensor,
    mask_m0: torch.Tensor,
    mask_m1: torch.Tensor,
    batch_size: int = 256,
) -> dict[str, Any]:
    """Evaluate a frozen probe on balanced twin pairs (returning per-pair binary outcomes)."""
    probe.eval()
    dev = next(probe.parameters()).device
    n_pairs = len(pairs)
    preds0: list[Any] = []
    preds1: list[Any] = []

    for st in range(0, n_pairs, batch_size):
        en = min(st + batch_size, n_pairs)
        x0 = apply_probe_row_mask(tokens_m0[st:en], row_mode).to(dev)
        x1 = apply_probe_row_mask(tokens_m1[st:en], row_mode).to(dev)
        c0 = coords_m0[st:en].to(dev)
        c1 = coords_m1[st:en].to(dev)
        mk0 = mask_m0[st:en].to(dev)
        mk1 = mask_m1[st:en].to(dev)
        preds0.extend(_decode_probe_predictions(endpoint, probe(x0, c0, mk0)))
        preds1.extend(_decode_probe_predictions(endpoint, probe(x1, c1, mk1)))

    pair_outcomes: list[int] = []
    m0_ok_cnt = 0
    m1_ok_cnt = 0
    for i, p in enumerate(pairs):
        ok0 = score_endpoint_prediction(endpoint, preds0[i], p.member_0.target_value)
        ok1 = score_endpoint_prediction(endpoint, preds1[i], p.member_1.target_value)
        if ok0:
            m0_ok_cnt += 1
        if ok1:
            m1_ok_cnt += 1
        pair_outcomes.append(1 if (ok0 and ok1) else 0)

    both_acc = float(np.mean(pair_outcomes)) if pair_outcomes else 0.0
    marg_acc = float(m0_ok_cnt + m1_ok_cnt) / float(max(1, 2 * n_pairs))
    return {
        "both_correct_acc": both_acc,
        "marginal_acc": marg_acc,
        "both_correct_count": int(sum(pair_outcomes)),
        "num_pairs": int(n_pairs),
        "pair_outcomes": pair_outcomes,
    }


# ---------------------------------------------------------------------------
# Stratified LCB90 Statistics & Locked 4-Verdict Gate
# ---------------------------------------------------------------------------


def wilson_ci(
    k: int,
    n: int,
    alpha: float = 0.05,
    one_sided: bool = True,
) -> dict[str, Any]:
    """Self-contained exact Wilson score confidence interval (one-sided or two-sided)."""
    ki = int(k)
    ni = int(n)
    af = float(alpha)
    if ni <= 0 or ki < 0 or ki > ni:
        raise ValueError(f"Invalid k={k!r}, n={n!r}")
    if not (0.0 < af < 0.5):
        raise ValueError(f"alpha must be in (0, 0.5), got {alpha!r}")
    nd = statistics.NormalDist()
    z = float(nd.inv_cdf(1.0 - af)) if one_sided else float(nd.inv_cdf(1.0 - af / 2.0))
    p = float(ki) / float(ni)
    z2 = z * z
    denom = 1.0 + z2 / float(ni)
    center = (p + z2 / (2.0 * float(ni))) / denom
    half = (z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * float(ni))) / float(ni))) / denom
    lcb = 0.0 if ki == 0 else max(0.0, center - half)
    ucb = 1.0 if ki == ni else min(1.0, center + half)
    return {
        "k": ki,
        "n": ni,
        "p": p,
        "alpha": af,
        "one_sided": bool(one_sided),
        "z": z,
        "center": center,
        "half_width": half,
        "lcb": lcb,
        "ucb": ucb,
    }


def compute_stratified_lcb90(
    acc_outcomes: Sequence[int],
    swap_outcomes: Sequence[int],
    meta_outcomes: Sequence[int],
    stratum_ids: Sequence[str],
    *,
    n_boot: int = 20_000,
    alpha: float = 0.10,
    num_endpoints: int = 4,
    seed: int = PHASE1_BOOTSTRAP_SEED,
) -> dict[str, Any]:
    """Stratified pair-bootstrap LCB90 + Wilson LCB90 + Bonferroni simultaneous sim_lcb90."""
    a_arr = np.asarray(acc_outcomes, dtype=np.float64)
    s_arr = np.asarray(swap_outcomes, dtype=np.float64)
    m_arr = np.asarray(meta_outcomes, dtype=np.float64)
    n_pairs = int(a_arr.shape[0])
    if n_pairs == 0 or s_arr.shape[0] != n_pairs or m_arr.shape[0] != n_pairs or len(stratum_ids) != n_pairs:
        raise ValueError("Mismatched or empty outcome arrays for stratified bootstrap")

    sorted_strata = sorted(set(stratum_ids))
    stratum_indices = [
        np.array([i for i, sid in enumerate(stratum_ids) if sid == st], dtype=np.int64)
        for st in sorted_strata
    ]

    rng = np.random.default_rng(int(seed))
    boot_a = np.zeros(int(n_boot), dtype=np.float64)
    boot_s = np.zeros(int(n_boot), dtype=np.float64)
    boot_m = np.zeros(int(n_boot), dtype=np.float64)

    for idxs in stratum_indices:
        m_s = len(idxs)
        draw = rng.integers(0, m_s, size=(int(n_boot), m_s))
        picked = idxs[draw]
        boot_a += a_arr[picked].sum(axis=1)
        boot_s += s_arr[picked].sum(axis=1)
        boot_m += m_arr[picked].sum(axis=1)

    boot_a /= float(n_pairs)
    boot_s /= float(n_pairs)
    boot_m /= float(n_pairs)

    q_low = 100.0 * float(alpha)
    sim_q_low = 100.0 * (float(alpha) / float(max(1, num_endpoints)))

    lcb90_lead_swap = float(np.percentile(boot_a - boot_s, q_low))
    lcb90_lead_meta = float(np.percentile(boot_a - boot_m, q_low))
    sim_lcb90_lead_swap = float(np.percentile(boot_a - boot_s, sim_q_low))
    sim_lcb90_lead_meta = float(np.percentile(boot_a - boot_m, sim_q_low))

    acc_mean = float(a_arr.mean())
    swap_mean = float(s_arr.mean())
    meta_mean = float(m_arr.mean())
    if swap_mean > meta_mean:
        stronger_ctrl = "swap"
    elif meta_mean > swap_mean:
        stronger_ctrl = "metadata_only"
    else:
        stronger_ctrl = "swap" if lcb90_lead_swap <= lcb90_lead_meta else "metadata_only"

    boot_lead_stronger = (boot_a - boot_s) if stronger_ctrl == "swap" else (boot_a - boot_m)
    lcb90_lead_stronger = float(np.percentile(boot_lead_stronger, q_low))
    sim_lcb90_lead_stronger = float(np.percentile(boot_lead_stronger, sim_q_low))
    lcb90_lead_min = min(lcb90_lead_swap, lcb90_lead_meta)
    sim_lcb90_lead_min = min(sim_lcb90_lead_swap, sim_lcb90_lead_meta)

    wilson_res = wilson_ci(int(a_arr.sum()), n_pairs, alpha=float(alpha), one_sided=True)

    return {
        "n_pairs": n_pairs,
        "n_strata": len(sorted_strata),
        "n_boot": int(n_boot),
        "alpha": float(alpha),
        "acc_mean": acc_mean,
        "swap_mean": swap_mean,
        "meta_mean": meta_mean,
        "stronger_control": stronger_ctrl,
        "stronger_control_acc": max(swap_mean, meta_mean),
        "lcb90_bf16": float(np.percentile(boot_a, q_low)),
        "lcb90_lead_swap": lcb90_lead_swap,
        "lcb90_lead_meta": lcb90_lead_meta,
        "lcb90_lead_stronger": lcb90_lead_stronger,
        "lcb90_lead_min": lcb90_lead_min,
        "sim_lcb90_bf16": float(np.percentile(boot_a, sim_q_low)),
        "sim_lcb90_lead_swap": sim_lcb90_lead_swap,
        "sim_lcb90_lead_meta": sim_lcb90_lead_meta,
        "sim_lcb90_lead_stronger": sim_lcb90_lead_stronger,
        "sim_lcb90_lead_min": sim_lcb90_lead_min,
        "wilson_lcb90": float(wilson_res["lcb"]),
    }


def evaluate_phase1_gate(
    endpoint_metrics: Mapping[str, Mapping[str, Any]],
    p0_stress: Mapping[str, Any],
) -> dict[str, Any]:
    """Evaluate locked Phase 1 branching gate across all 4 endpoints & P0 stress checks."""
    missing = [ep for ep in PHASE1_ENDPOINTS if ep not in endpoint_metrics]
    if missing:
        raise ValueError(f"Missing endpoints in endpoint_metrics: {missing}")

    raw_failed: list[str] = []
    bf16_inv_failed: list[str] = []
    for ep in PHASE1_ENDPOINTS:
        em = endpoint_metrics[ep]
        raw_val = float(em["raw_dsp_reference"])
        inv_val = float(em["bf16_inverted_reference"])
        if (not math.isfinite(raw_val)) or raw_val < 0.95:
            raw_failed.append(ep)
        if (not math.isfinite(raw_val)) or (not math.isfinite(inv_val)) or (raw_val - inv_val) > (0.02 + 1e-12):
            bf16_inv_failed.append(ep)

    stress_ok = bool(p0_stress.get("passed", False))
    c5_power_eq_ok = bool(endpoint_metrics["continuous_c5_phase"].get("power_only_bf16_equal_all", False))
    timing_meta_eq_ok = bool(endpoint_metrics["onset_and_offset"].get("meta_only_bf16_equal_all", False))

    bf16_interface_ok = (
        len(bf16_inv_failed) == 0
        and stress_ok
        and c5_power_eq_ok
        and timing_meta_eq_ok
    )

    legibility_failed: list[str] = []
    endpoint_pass_map: dict[str, bool] = {}
    for ep in PHASE1_ENDPOINTS:
        em = endpoint_metrics[ep]
        lcb_val = float(em["qr_shallow_lcb90"])
        lead_val = float(em["qr_shallow_lead_lcb90"])
        deg_val = float(em["bf16_degradation_pp"])
        lcb_ok = math.isfinite(lcb_val) and lcb_val >= 0.75
        lead_ok = math.isfinite(lead_val) and lead_val >= 0.15
        drop_ok = math.isfinite(deg_val) and deg_val <= (2.0 + 1e-9)
        acc_finite_ok = all(
            math.isfinite(float(em[k]))
            for k in ("qr_shallow_fp32", "qr_shallow_bf16", "fp32_acc", "bf16_acc")
            if k in em
        )
        ep_ok = bool(lcb_ok and lead_ok and drop_ok and acc_finite_ok)
        endpoint_pass_map[ep] = ep_ok
        if not ep_ok:
            legibility_failed.append(ep)

    if raw_failed:
        verdict = VERDICT_FIX_OBSERVABILITY
        reason = f"Raw DSP reference < 95% on {raw_failed}"
    elif not bf16_interface_ok:
        verdict = VERDICT_FIX_BF16_INTERFACE
        reason = (
            f"BF16 inversion drop > 2 pp on {bf16_inv_failed}, stress_ok={stress_ok}, "
            f"c5_power_eq_ok={c5_power_eq_ok}, timing_meta_eq_ok={timing_meta_eq_ok}"
        )
    elif not legibility_failed:
        verdict = VERDICT_SKIP_PHASE2
        reason = "All 4 primary endpoints passed P0 preservation and P1 QR shallow legibility gates"
    else:
        verdict = VERDICT_UNLOCK_PHASE2
        reason = f"P0 preservation passed; QR shallow legibility failed on {legibility_failed}"

    return {
        "verdict": verdict,
        "reason": reason,
        "raw_reference_passed": len(raw_failed) == 0,
        "raw_failed_endpoints": raw_failed,
        "bf16_interface_passed": bf16_interface_ok,
        "bf16_inv_failed_endpoints": bf16_inv_failed,
        "p0_stress_passed": stress_ok,
        "c5_power_only_equal_all": c5_power_eq_ok,
        "timing_meta_only_equal_all": timing_meta_eq_ok,
        "qr_legibility_passed": len(legibility_failed) == 0,
        "blocking_endpoints": legibility_failed,
        "endpoint_pass_map": endpoint_pass_map,
        "external_readers_ship_with_candidate": False,
    }


# ---------------------------------------------------------------------------
# Markdown Table Formatting & End-to-End Phase 1 Runner
# ---------------------------------------------------------------------------


def format_phase1_markdown_table(report: Mapping[str, Any]) -> str:
    """Format the single decisive Phase 1 diagnostic table in Markdown."""
    rows_data = report["table_rows"]
    eps = PHASE1_ENDPOINTS
    lines = [
        "# Phase 1 Frozen-Token P0/P1 Legibility Diagnostic Table",
        "",
        f"- **Verdict**: `{report['gate_verdict']['verdict']}`",
        f"- **Reason**: {report['gate_verdict']['reason']}",
        f"- **Modality Label**: `{report['csi_hook']['modality_label']}` "
        f"(Typed-CSI status: `{report['csi_hook']['status']}`)",
        f"- **External Readers Ship With Candidate**: `{report['external_readers_ship_with_candidate']}`",
        "",
        "| Row | amplitude_ordering | open_signed_frequency | onset_and_offset | continuous_c5_phase | bf16_degradation_pp (max) |",
        "|---|---|---|---|---|---|",
    ]
    for row_name in PHASE1_TABLE_ROWS:
        row_map = rows_data.get(row_name, {})
        cells = []
        for ep in eps:
            val = row_map.get(ep)
            cells.append(f"{float(val) * 100.0:.2f}%" if val is not None else "N/A")
        deg_vals = [
            float(report["endpoints"][ep]["bf16_degradation_pp"])
            for ep in eps
            if row_name == "qr_shallow_probe"
        ]
        deg_str = f"{max(deg_vals):+.2f} pp" if deg_vals else "-"
        lines.append(f"| `{row_name}` | " + " | ".join(cells) + f" | {deg_str} |")

    lines.extend(
        [
            "",
            "## Promotion LCB90 Summary (`qr_shallow_probe` BF16)",
            "",
            "| Endpoint | BF16 Acc | LCB90 (>=75%) | Stronger Ctrl | Lead LCB90 (>=15 pp) | BF16 Drop (<=2 pp) | Pass |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for ep in eps:
        em = report["endpoints"][ep]
        lines.append(
            f"| `{ep}` | {em['qr_shallow_bf16'] * 100.0:.2f}% | {em['qr_shallow_lcb90'] * 100.0:.2f}% | "
            f"`{em['stronger_control']}` ({em['stronger_control_acc'] * 100.0:.2f}%) | "
            f"{em['qr_shallow_lead_lcb90'] * 100.0:+.2f} pp | {em['bf16_degradation_pp']:+.2f} pp | "
            f"`{report['gate_verdict']['endpoint_pass_map'][ep]}` |"
        )
    return "\n".join(lines) + "\n"


def run_phase1_diagnostic(
    *,
    checkpoint_path: Path | str | None = None,
    expected_sha256: str | None = None,
    hidden_size: int = 2560,
    num_train_pairs: int = 2048,
    num_promo_pairs: int = 512,
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
    num_c5_stress_pairs: int = 32,
    n_boot: int = 20_000,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    device: str | None = None,
    out_dir: Path | str = "research/stage14_open_signal/results_phase1",
    repo_root: Path | str | None = None,
    csi_spec: TypedCSIProbeSpec | None = None,
) -> dict[str, Any]:
    """Run the complete Phase 1 P0/P1 diagnostic probe suite and emit JSON + Markdown."""
    t_start = time.perf_counter()
    dev_str = device or ("cuda" if torch.cuda.is_available() else "cpu")
    dev = torch.device(dev_str)
    if dev.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False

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

    # Verify parameter counts <= 250k for both linear and shallow probes
    probe_param_counts: dict[str, dict[str, int]] = {}
    for ep in PHASE1_ENDPOINTS:
        od = _endpoint_out_dim(ep)
        lp = Phase1LinearProbe(d_model, od)
        sp = Phase1ShallowProbe(d_model, od)
        lp_cnt = count_trainable_params(lp)
        sp_cnt = count_trainable_params(sp)
        assert lp_cnt <= PHASE1_MAX_READER_PARAMS
        assert sp_cnt <= PHASE1_MAX_READER_PARAMS
        probe_param_counts[ep] = {"linear": lp_cnt, "shallow": sp_cnt}

    # P0 stress audit
    p0_stress = run_phase1_p0_stress_checks(
        fe_full,
        num_stress_pages=int(num_stress_pages),
        num_weak_cases=int(num_weak_cases),
        num_c5_pairs=int(num_c5_stress_pairs),
        batch_size=min(64, int(batch_size)),
    )

    endpoint_results: dict[str, dict[str, Any]] = {}
    table_rows: dict[str, dict[str, float]] = {r: {} for r in PHASE1_TABLE_ROWS}

    for ep in PHASE1_ENDPOINTS:
        train_suite = generate_phase1_endpoint_suite(
            ep,
            split="phase1_probe_train",
            num_pairs=int(num_train_pairs),
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )
        promo_suite = generate_phase1_endpoint_suite(
            ep,
            split="phase1_promotion",
            num_pairs=int(num_promo_pairs),
            fe_power_check=fe_pow if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta if ep == "onset_and_offset" else None,
        )

        train_exs = [ex for p in train_suite.pairs for ex in (p.member_0, p.member_1)]
        promo_m0 = [p.member_0 for p in promo_suite.pairs]
        promo_m1 = [p.member_1 for p in promo_suite.pairs]
        swap_m0 = [p.member_0 for p in promo_suite.swapped_pairs]
        swap_m1 = [p.member_1 for p in promo_suite.swapped_pairs]

        tr_coords = build_phase1_coord_features(train_exs)
        tr_mask = build_phase1_token_valid_mask(train_exs)
        pr_c0 = build_phase1_coord_features(promo_m0)
        pr_c1 = build_phase1_coord_features(promo_m1)
        pr_mk0 = build_phase1_token_valid_mask(promo_m0)
        pr_mk1 = build_phase1_token_valid_mask(promo_m1)

        if ep == "onset_and_offset":
            assert float(tr_coords[:, :, 10:14].abs().max().item()) == 0.0
            assert float(pr_c0[:, :, 10:14].abs().max().item()) == 0.0
            assert float(pr_c1[:, :, 10:14].abs().max().item()) == 0.0

        # 1. Encode full FP32 train & FP32/BF16 promo (BF16 is exact cast of FP32 forward output) + BF16 swap
        tr_full_fp32 = _encode_suite_examples(fe_full, train_exs, out_dtype=torch.float32, row_mode="full", batch_size=batch_size)
        pr0_full_fp32 = _encode_suite_examples(fe_full, promo_m0, out_dtype=torch.float32, row_mode="full", batch_size=batch_size)
        pr1_full_fp32 = _encode_suite_examples(fe_full, promo_m1, out_dtype=torch.float32, row_mode="full", batch_size=batch_size)
        pr0_full_bf16 = pr0_full_fp32.to(dtype=torch.bfloat16)
        pr1_full_bf16 = pr1_full_fp32.to(dtype=torch.bfloat16)
        sw0_full_bf16 = _encode_suite_examples(fe_full, swap_m0, out_dtype=torch.bfloat16, row_mode="full", batch_size=batch_size)
        sw1_full_bf16 = _encode_suite_examples(fe_full, swap_m1, out_dtype=torch.bfloat16, row_mode="full", batch_size=batch_size)

        # Verify DSP reference on raw and BF16-inverted promotion suites reusing encoded BF16 tokens
        dsp_res = evaluate_dsp_references_for_suite(
            promo_suite,
            fe_full,
            batch_size=batch_size,
            bf16_emb_m0=pr0_full_bf16,
            bf16_emb_m1=pr1_full_bf16,
        )

        # Fit & eval qr_linear_probe
        lin_probe = fit_phase1_probe(
            endpoint=ep,
            probe_kind="linear",
            row_mode="full",
            train_tokens=tr_full_fp32,
            train_coords=tr_coords,
            train_mask=tr_mask,
            train_examples=train_exs,
            d_model=d_model,
            device=dev,
            epochs=epochs,
            batch_size=batch_size,
            lr=lr,
        )
        lin_fp32 = evaluate_probe_on_pairs(
            endpoint=ep,
            probe=lin_probe,
            row_mode="full",
            pairs=promo_suite.pairs,
            tokens_m0=pr0_full_fp32,
            tokens_m1=pr1_full_fp32,
            coords_m0=pr_c0,
            coords_m1=pr_c1,
            mask_m0=pr_mk0,
            mask_m1=pr_mk1,
        )
        lin_bf16 = evaluate_probe_on_pairs(
            endpoint=ep,
            probe=lin_probe,
            row_mode="full",
            pairs=promo_suite.pairs,
            tokens_m0=pr0_full_bf16,
            tokens_m1=pr1_full_bf16,
            coords_m0=pr_c0,
            coords_m1=pr_c1,
            mask_m0=pr_mk0,
            mask_m1=pr_mk1,
        )

        # Fit & eval qr_shallow_probe (intact FP32/BF16 + swap BF16)
        sh_probe = fit_phase1_probe(
            endpoint=ep,
            probe_kind="shallow",
            row_mode="full",
            train_tokens=tr_full_fp32,
            train_coords=tr_coords,
            train_mask=tr_mask,
            train_examples=train_exs,
            d_model=d_model,
            device=dev,
            epochs=epochs,
            batch_size=batch_size,
            lr=lr,
        )
        sh_fp32 = evaluate_probe_on_pairs(
            endpoint=ep,
            probe=sh_probe,
            row_mode="full",
            pairs=promo_suite.pairs,
            tokens_m0=pr0_full_fp32,
            tokens_m1=pr1_full_fp32,
            coords_m0=pr_c0,
            coords_m1=pr_c1,
            mask_m0=pr_mk0,
            mask_m1=pr_mk1,
        )
        sh_bf16 = evaluate_probe_on_pairs(
            endpoint=ep,
            probe=sh_probe,
            row_mode="full",
            pairs=promo_suite.pairs,
            tokens_m0=pr0_full_bf16,
            tokens_m1=pr1_full_bf16,
            coords_m0=pr_c0,
            coords_m1=pr_c1,
            mask_m0=pr_mk0,
            mask_m1=pr_mk1,
        )
        sh_swap = evaluate_probe_on_pairs(
            endpoint=ep,
            probe=sh_probe,
            row_mode="full",
            pairs=promo_suite.swapped_pairs,
            tokens_m0=sw0_full_bf16,
            tokens_m1=sw1_full_bf16,
            coords_m0=pr_c0,
            coords_m1=pr_c1,
            mask_m0=pr_mk0,
            mask_m1=pr_mk1,
        )

        del tr_full_fp32, pr0_full_fp32, pr1_full_fp32, pr0_full_bf16, pr1_full_bf16, sw0_full_bf16, sw1_full_bf16
        del lin_probe, sh_probe

        # 2. Fit & eval power_only (ablation_mode="power_only" + [0:64] masked + C5 BF16 torch.equal check)
        tr_pow_fp32 = _encode_suite_examples(fe_pow, train_exs, out_dtype=torch.float32, row_mode="power_only", batch_size=batch_size)
        pr0_pow_bf16 = _encode_suite_examples(fe_pow, promo_m0, out_dtype=torch.bfloat16, row_mode="power_only", batch_size=batch_size)
        pr1_pow_bf16 = _encode_suite_examples(fe_pow, promo_m1, out_dtype=torch.bfloat16, row_mode="power_only", batch_size=batch_size)

        c5_power_eq_all = True
        if ep == "continuous_c5_phase":
            for idx_p in range(len(promo_suite.pairs)):
                same_tok = torch.equal(pr0_pow_bf16[idx_p], pr1_pow_bf16[idx_p])
                same_mask = torch.equal(pr_mk0[idx_p], pr_mk1[idx_p])
                same_coord = torch.equal(pr_c0[idx_p], pr_c1[idx_p])
                if not (same_tok and same_mask and same_coord):
                    c5_power_eq_all = False
                    break

        pow_probe = fit_phase1_probe(
            endpoint=ep,
            probe_kind="shallow",
            row_mode="power_only",
            train_tokens=tr_pow_fp32,
            train_coords=tr_coords,
            train_mask=tr_mask,
            train_examples=train_exs,
            d_model=d_model,
            device=dev,
            epochs=epochs,
            batch_size=batch_size,
            lr=lr,
        )
        pow_bf16 = evaluate_probe_on_pairs(
            endpoint=ep,
            probe=pow_probe,
            row_mode="power_only",
            pairs=promo_suite.pairs,
            tokens_m0=pr0_pow_bf16,
            tokens_m1=pr1_pow_bf16,
            coords_m0=pr_c0,
            coords_m1=pr_c1,
            mask_m0=pr_mk0,
            mask_m1=pr_mk1,
        )
        del tr_pow_fp32, pr0_pow_bf16, pr1_pow_bf16, pow_probe

        # 3. Fit & eval metadata_only (ablation_mode="meta_only" + [0:88] masked + timing BF16 torch.equal check)
        tr_meta_fp32 = _encode_suite_examples(fe_meta, train_exs, out_dtype=torch.float32, row_mode="metadata_only", batch_size=batch_size)
        pr0_meta_bf16 = _encode_suite_examples(fe_meta, promo_m0, out_dtype=torch.bfloat16, row_mode="metadata_only", batch_size=batch_size)
        pr1_meta_bf16 = _encode_suite_examples(fe_meta, promo_m1, out_dtype=torch.bfloat16, row_mode="metadata_only", batch_size=batch_size)

        timing_meta_eq_all = True
        if ep == "onset_and_offset":
            for idx_p in range(len(promo_suite.pairs)):
                if not (
                    torch.equal(pr0_meta_bf16[idx_p], pr1_meta_bf16[idx_p])
                    and torch.equal(pr_mk0[idx_p], pr_mk1[idx_p])
                    and torch.equal(pr_c0[idx_p], pr_c1[idx_p])
                ):
                    timing_meta_eq_all = False
                    break

        meta_probe = fit_phase1_probe(
            endpoint=ep,
            probe_kind="shallow",
            row_mode="metadata_only",
            train_tokens=tr_meta_fp32,
            train_coords=tr_coords,
            train_mask=tr_mask,
            train_examples=train_exs,
            d_model=d_model,
            device=dev,
            epochs=epochs,
            batch_size=batch_size,
            lr=lr,
        )
        meta_bf16 = evaluate_probe_on_pairs(
            endpoint=ep,
            probe=meta_probe,
            row_mode="metadata_only",
            pairs=promo_suite.pairs,
            tokens_m0=pr0_meta_bf16,
            tokens_m1=pr1_meta_bf16,
            coords_m0=pr_c0,
            coords_m1=pr_c1,
            mask_m0=pr_mk0,
            mask_m1=pr_mk1,
        )
        del tr_meta_fp32, pr0_meta_bf16, pr1_meta_bf16, meta_probe

        stratum_ids = [p.stratum_id for p in promo_suite.pairs]
        boot = compute_stratified_lcb90(
            sh_bf16["pair_outcomes"],
            sh_swap["pair_outcomes"],
            meta_bf16["pair_outcomes"],
            stratum_ids,
            n_boot=int(n_boot),
            alpha=0.10,
            num_endpoints=len(PHASE1_ENDPOINTS),
            seed=PHASE1_BOOTSTRAP_SEED + PHASE1_ENDPOINTS.index(ep),
        )
        bf16_deg_pp = (float(sh_fp32["both_correct_acc"]) - float(sh_bf16["both_correct_acc"])) * 100.0

        ep_rec: dict[str, Any] = {
            "num_train_pairs": int(num_train_pairs),
            "num_promo_pairs": int(num_promo_pairs),
            "raw_dsp_reference": float(dsp_res["raw_dsp_acc"]),
            "bf16_inverted_reference": float(dsp_res["bf16_inverted_acc"]),
            "bf16_inversion_drop_pp": float(dsp_res["bf16_inversion_drop_pp"]),
            "qr_linear_fp32": float(lin_fp32["both_correct_acc"]),
            "qr_linear_bf16": float(lin_bf16["both_correct_acc"]),
            "qr_shallow_fp32": float(sh_fp32["both_correct_acc"]),
            "qr_shallow_bf16": float(sh_bf16["both_correct_acc"]),
            "bf16_degradation_pp": float(bf16_deg_pp),
            "power_only_bf16": float(pow_bf16["both_correct_acc"]),
            "metadata_only_bf16": float(meta_bf16["both_correct_acc"]),
            "swap_bf16": float(sh_swap["both_correct_acc"]),
            "qr_shallow_lcb90": float(boot["lcb90_bf16"]),
            "qr_shallow_lead_swap_lcb90": float(boot["lcb90_lead_swap"]),
            "qr_shallow_lead_meta_lcb90": float(boot["lcb90_lead_meta"]),
            "qr_shallow_lead_min_lcb90": float(boot["lcb90_lead_min"]),
            "qr_shallow_lead_lcb90": float(boot["lcb90_lead_stronger"]),
            "qr_shallow_sim_lcb90": float(boot["sim_lcb90_bf16"]),
            "qr_shallow_lead_sim_lcb90": float(boot["sim_lcb90_lead_stronger"]),
            "qr_shallow_wilson_lcb90": float(boot["wilson_lcb90"]),
            "stronger_control": str(boot["stronger_control"]),
            "stronger_control_acc": float(boot["stronger_control_acc"]),
            "power_only_bf16_equal_all": bool(c5_power_eq_all),
            "meta_only_bf16_equal_all": bool(timing_meta_eq_all),
            "probe_param_counts": probe_param_counts[ep],
        }
        endpoint_results[ep] = ep_rec

        table_rows["raw_dsp_reference"][ep] = float(dsp_res["raw_dsp_acc"])
        table_rows["bf16_inverted_reference"][ep] = float(dsp_res["bf16_inverted_acc"])
        table_rows["qr_linear_probe"][ep] = float(lin_bf16["both_correct_acc"])
        table_rows["qr_shallow_probe"][ep] = float(sh_bf16["both_correct_acc"])
        table_rows["power_only"][ep] = float(pow_bf16["both_correct_acc"])
        table_rows["metadata_only"][ep] = float(meta_bf16["both_correct_acc"])
        table_rows["swap"][ep] = float(sh_swap["both_correct_acc"])

        gc.collect()
        if dev.type == "cuda":
            torch.cuda.empty_cache()

    gate_verdict = evaluate_phase1_gate(endpoint_results, p0_stress)
    csi_obj = csi_spec if csi_spec is not None else TypedCSIProbeSpec()

    report: dict[str, Any] = {
        "schema": "phase1_legibility_diagnostic_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "wall_time_s": round(time.perf_counter() - t_start, 3),
        "device": str(dev),
        "checkpoint": ckpt_info,
        "external_readers_ship_with_candidate": False,
        "max_reader_params_cap": PHASE1_MAX_READER_PARAMS,
        "probe_param_counts": probe_param_counts,
        "p0_stress": p0_stress,
        "table_rows": table_rows,
        "endpoints": endpoint_results,
        "gate_verdict": gate_verdict,
        "csi_hook": csi_obj.to_report_dict(),
    }

    rr = Path(repo_root).resolve() if repo_root is not None else Path(__file__).resolve().parents[2]
    out_p = Path(out_dir)
    if not out_p.is_absolute():
        out_p = rr / out_p
    out_p.mkdir(parents=True, exist_ok=True)
    report["out_dir_rel"] = repo_rel_posix(out_p, rr)

    json_p = out_p / "phase1_diagnostic_report.json"
    md_p = out_p / "phase1_diagnostic_table.md"
    write_phase1_sanitized_json(json_p, report)
    md_p.write_text(_sanitize_text_full(format_phase1_markdown_table(report)), encoding="utf-8")
    return report


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Phase 1 Frozen-Token P0/P1 Legibility Diagnostic Probe")
    ap.add_argument("--checkpoint", type=str, default="", help="Optional Stage 14B/15 frontend checkpoint (.pt)")
    ap.add_argument("--expected-sha256", type=str, default="", help="Optional expected SHA-256 of checkpoint")
    ap.add_argument("--hidden-size", type=int, default=2560)
    ap.add_argument("--num-train-pairs", type=int, default=2048)
    ap.add_argument("--num-promo-pairs", type=int, default=512)
    ap.add_argument("--num-stress-pages", type=int, default=1000)
    ap.add_argument("--num-weak-cases", type=int, default=200)
    ap.add_argument("--num-c5-stress-pairs", type=int, default=32)
    ap.add_argument("--n-boot", type=int, default=20_000)
    ap.add_argument("--epochs", type=int, default=40)
    ap.add_argument("--batch-size", type=int, default=128)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--device", type=str, default="")
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_phase1")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--dry-run", action="store_true", help="Run fast CPU smoke configuration")
    ap.add_argument("--cpu-smoke", action="store_true", help="Alias for fast CPU smoke configuration")
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    is_smoke = bool(args.dry_run or args.cpu_smoke)
    hidden_size = 320 if (is_smoke and int(args.hidden_size) == 2560 and not str(args.checkpoint).strip()) else int(args.hidden_size)
    num_train_pairs = min(int(args.num_train_pairs), 16) if is_smoke else int(args.num_train_pairs)
    num_promo_pairs = min(int(args.num_promo_pairs), 16) if is_smoke else int(args.num_promo_pairs)
    num_stress_pages = min(int(args.num_stress_pages), 32) if is_smoke else int(args.num_stress_pages)
    num_weak_cases = min(int(args.num_weak_cases), 16) if is_smoke else int(args.num_weak_cases)
    num_c5_stress_pairs = min(int(args.num_c5_stress_pairs), 8) if is_smoke else int(args.num_c5_stress_pairs)
    n_boot = min(int(args.n_boot), 200) if is_smoke else int(args.n_boot)
    epochs = min(int(args.epochs), 4) if is_smoke else int(args.epochs)
    device = str(args.device).strip() or ("cpu" if is_smoke else ("cuda" if torch.cuda.is_available() else "cpu"))

    report = run_phase1_diagnostic(
        checkpoint_path=(str(args.checkpoint).strip() or None),
        expected_sha256=(str(args.expected_sha256).strip() or None),
        hidden_size=hidden_size,
        num_train_pairs=num_train_pairs,
        num_promo_pairs=num_promo_pairs,
        num_stress_pages=num_stress_pages,
        num_weak_cases=num_weak_cases,
        num_c5_stress_pairs=num_c5_stress_pairs,
        n_boot=n_boot,
        epochs=epochs,
        batch_size=int(args.batch_size),
        lr=float(args.lr),
        device=device,
        out_dir=args.out_dir,
        repo_root=args.repo_root,
    )
    print(
        f"[PHASE1] verdict={report['gate_verdict']['verdict']} "
        f"p0_stress_passed={report['p0_stress']['passed']} "
        f"out_dir={report['out_dir_rel']}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
