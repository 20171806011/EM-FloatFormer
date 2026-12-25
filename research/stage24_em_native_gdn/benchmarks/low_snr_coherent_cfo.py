"""Stage 24A Unified Multi-Task Benchmark Suite (Tasks A, B1, B2, C) + Independent DSP Baselines.

Strictly isolated in Domain #30 (`EMFF_STAGE24A_RESONANT_GDN_V1`):
  - Task A (`TASK_A_CFO_SIGN`): Same-Gram Opposite-CFO witness (4 bursts at [4,20,36,52], period-32 pilot,
    opposite CFO pairs +/- 2*pi*k/2048). Stage 20 352-token Gram table is IDENTICAL for +k and -k!
  - Task B1 (`TASK_B_CFO_SIGN`): Low-SNR (-5.0, -2.5, 0.0 dB) continuous CFO chirality (`POS` vs `NEG`)
    over unseen random complex period-32 pilots, random initial carrier phase, single-path & 3-tap static
    multipath, and held-out unseen CFO gap `|nu| in (0.22, 0.32)` during evaluation!
  - Task B2 (`TASK_B_CFO_QUAD`): Low-SNR (-5.0, -2.5, 0.0 dB) 4-way fine frequency-band classification
    (`NEG_HIGH`, `NEG_LOW`, `POS_LOW`, `POS_HIGH`), requiring quantitative phase-rate estimation!
  - Task C (`TASK_C_GAP_PHASE`): Cross-silent-gap (`G in {32, 48, 64, 96, 128}` patches = 1024..4096 samples)
    coherent carrier continuation (`CONT`) vs pi phase reversal (`FLIP`) under unknown continuous CFO &
    unknown initial phase — directly testing cumulative phase transport (`V`) vs non-cumulative (`I`) & `D`!

All tasks use:
  - Fixed 8,192 complex samples -> 256 patches of 32 complex samples (`R0/D/I/V`) OR 352-token Stage 20 table (`T0`)
  - Balanced randomized option-letter mappings (`A/B` or `A/B/C/D`) so letter priors cannot inflate accuracy
  - Strict root-level train/eval separation (disjoint SHA-256 RNG streams + held-out CFO gap in eval)
  - Independent prompt-blind DSP baselines for every task!
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
import os
from pathlib import Path
import sys
from typing import Any, Literal, Sequence

import numpy as np

EMFF_REPO = Path(os.environ.get("EMFF_REPO_DIR", "."))
if str(EMFF_REPO) not in sys.path:
    sys.path.insert(0, str(EMFF_REPO))

from research.stage20_rcg_rnd.data_s20 import (  # noqa: E402
    BURST_LEN,
    PAGE_SAMPLES,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    render_s20_struct_table,
)
from .same_gram_opposite_cfo import (  # noqa: E402
    TASK_A_PILOT_PERIOD,
    add_awgn_by_active_signal_power,
    build_opposite_cfo_pair,
    dsp_coherent_ml_cfo_search,
    dsp_lag32_correlator_sign,
)

S24A_DOMAIN = "EMFF_STAGE24A_RESONANT_GDN_V1"
S24A_SYSTEM_PROMPT = (
    "You are an RF physical-layer baseband analyzer. Read the captured RF signal in <iq_signal> "
    "and answer the query with ONLY the single option letter (A, B, C, or D). No other text."
)

S24ATaskName = Literal["TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD", "TASK_C_GAP_PHASE"]

OPT_2_SIGN: tuple[tuple[tuple[str, str], ...], ...] = (
    (("A", "POS"), ("B", "NEG")),
    (("A", "NEG"), ("B", "POS")),
)
OPT_2_GAP: tuple[tuple[tuple[str, str], ...], ...] = (
    (("A", "CONT"), ("B", "FLIP")),
    (("A", "FLIP"), ("B", "CONT")),
)
OPT_4_QUAD: tuple[tuple[tuple[str, str], ...], ...] = (
    (("A", "NEG_HIGH"), ("B", "NEG_LOW"), ("C", "POS_LOW"), ("D", "POS_HIGH")),
    (("A", "NEG_LOW"), ("B", "POS_LOW"), ("C", "POS_HIGH"), ("D", "NEG_HIGH")),
    (("A", "POS_LOW"), ("B", "POS_HIGH"), ("C", "NEG_HIGH"), ("D", "NEG_LOW")),
    (("A", "POS_HIGH"), ("B", "NEG_HIGH"), ("C", "NEG_LOW"), ("D", "POS_LOW")),
)


@dataclass(frozen=True)
class S24APageSpec:
    page_id: str
    root_id: int
    split: Literal["train", "eval"]
    task: S24ATaskName
    iq_page: np.ndarray            # complex64 [8192]
    snr_db: float | None           # None for noiseless Task A
    channel: str                   # "single_path" | "multipath_3tap"
    true_nu: float                 # normalized cycles per 32-sample patch
    gap_patches: int               # 0 except Task C
    semantic_label: str            # POS/NEG | NEG_HIGH/... | CONT/FLIP
    option_map: tuple[tuple[str, str], ...]
    gold_letter: str
    query_suffix: str
    unseen_cfo_band: bool = False


def _rng(tag: str) -> np.random.Generator:
    digest = hashlib.sha256(f"{S24A_DOMAIN}|{tag}".encode("utf-8")).digest()
    return np.random.Generator(np.random.PCG64(int.from_bytes(digest[:16], "big")))


def _format_suffix(task: S24ATaskName, option_map: Sequence[tuple[str, str]], gap_patches: int = 0) -> str:
    opts = " ".join(f"{k}={v}" for k, v in option_map)
    if task == "TASK_A_CFO_SIGN":
        return f"Query: Carrier frequency offset (CFO) sign of the bursts? Options: {opts}\nAnswer:"
    if task == "TASK_B_CFO_SIGN":
        return f"Query: Carrier frequency offset (CFO) sign under noise/channel? Options: {opts}\nAnswer:"
    if task == "TASK_B_CFO_QUAD":
        return f"Query: Carrier frequency offset (CFO) frequency band? Options: {opts}\nAnswer:"
    if task == "TASK_C_GAP_PHASE":
        return (
            f"Query: Across the silent gap between burst 1 and burst 2 (gap={int(gap_patches)} patches), "
            f"is burst 2 phase-continuous (CONT) or pi-reversed (FLIP) under the carrier CFO? Options: {opts}\nAnswer:"
        )
    raise ValueError(f"Unknown task={task!r}")


def _apply_static_multipath(x: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """3-tap static multipath channel normalized to unit energy."""
    h0 = 1.0 + 0.0j
    h1 = (0.38 * rng.uniform(0.5, 1.0)) * np.exp(1j * rng.uniform(0.0, 2.0 * math.pi))
    h2 = (0.22 * rng.uniform(0.5, 1.0)) * np.exp(1j * rng.uniform(0.0, 2.0 * math.pi))
    d1 = int(rng.integers(1, 5))
    d2 = int(rng.integers(d1 + 1, 10))
    taps = np.zeros(d2 + 1, dtype=np.complex128)
    taps[0] = h0
    taps[d1] = h1
    taps[d2] = h2
    taps /= math.sqrt(float(np.sum(np.abs(taps) ** 2)))
    y = np.convolve(np.asarray(x, dtype=np.complex128), taps, mode="full")[: len(x)]
    return y


def _sample_continuous_nu(rng: np.random.Generator, *, split: Literal["train", "eval"], quad_bin: int | None = None) -> tuple[float, bool]:
    """Sample normalized patch CFO nu = 32 * f_cfo / F_s in [-0.45, -0.05] U [+0.05, +0.45].

    Train strictly excludes the held-out gap `|nu| in (0.22, 0.30)` so eval tests unseen CFO interpolation!
    """
    if quad_bin is not None:
        # 0: NEG_HIGH [-0.45,-0.25), 1: NEG_LOW [-0.25,-0.05], 2: POS_LOW [+0.05,+0.25], 3: POS_HIGH (+0.25,+0.45]
        if split == "train":
            ranges = [(-0.45, -0.30), (-0.22, -0.05), (0.05, 0.22), (0.30, 0.45)]
            lo, hi = ranges[quad_bin]
            return float(rng.uniform(lo, hi)), False
        # Eval mixes in-range + unseen gap (0.22, 0.30)
        ranges = [(-0.45, -0.255), (-0.245, -0.05), (0.05, 0.245), (0.255, 0.45)]
        lo, hi = ranges[quad_bin]
        nu = float(rng.uniform(lo, hi))
        return nu, (0.22 < abs(nu) < 0.30)

    sgn = -1.0 if int(rng.integers(0, 2)) == 0 else 1.0
    if split == "train":
        if int(rng.integers(0, 2)) == 0:
            mag = float(rng.uniform(0.05, 0.22))
        else:
            mag = float(rng.uniform(0.30, 0.45))
        return sgn * mag, False
    # Eval: 50% unseen CFO gap (0.22, 0.30), 50% broader [0.05, 0.45]
    if int(rng.integers(0, 2)) == 0:
        mag = float(rng.uniform(0.225, 0.295))
        return sgn * mag, True
    mag = float(rng.uniform(0.05, 0.45))
    return sgn * mag, (0.22 < mag < 0.30)


def _nu_to_quad_label(nu: float) -> str:
    if nu < -0.25:
        return "NEG_HIGH"
    if nu < 0.0:
        return "NEG_LOW"
    if nu <= 0.25:
        return "POS_LOW"
    return "POS_HIGH"


def _make_random_period32_pilot(rng: np.random.Generator) -> np.ndarray:
    """Unit-modulus random QPSK period-32 pilot."""
    phases = rng.integers(0, 4, size=TASK_A_PILOT_PERIOD) * (math.pi / 2.0)
    return np.exp(1j * phases).astype(np.complex128)


def build_task_b_page(
    *,
    root_id: int,
    split: Literal["train", "eval"],
    task: Literal["TASK_B_CFO_SIGN", "TASK_B_CFO_QUAD"],
    snr_db: float,
    channel: Literal["single_path", "multipath_3tap"],
    quad_bin: int | None = None,
    forced_sign: int | None = None,
    seed: int = 24001,
) -> S24APageSpec:
    """Construct a continuous 8,192-sample IQ page for Task B1 (CFO Sign) or Task B2 (CFO 4-Band)."""
    rng = _rng(f"{split}|{task}|r{root_id}|s{seed}|q{quad_bin}|sgn{forced_sign}")
    pilot_32 = _make_random_period32_pilot(rng)
    # 4 active bursts of length 1024 (32 patches each = 128 active patches total, rich multi-patch coherence)
    # spaced cleanly inside 8192 samples
    burst_starts = (256, 2304, 4352, 6400)
    burst_len = 1024
    pilot_b = np.tile(pilot_32, burst_len // TASK_A_PILOT_PERIOD)

    nu, is_unseen = _sample_continuous_nu(rng, split=split, quad_bin=quad_bin)
    if forced_sign is not None:
        nu = abs(nu) * (1.0 if forced_sign > 0 else -1.0)
    omega = 2.0 * math.pi * nu / float(TASK_A_PILOT_PERIOD)
    phi0 = float(rng.uniform(0.0, 2.0 * math.pi))

    x_clean = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    active_mask = np.zeros(PAGE_SAMPLES, dtype=bool)
    r_idx = np.arange(burst_len, dtype=np.float64)
    for n0 in burst_starts:
        t_abs = float(n0) + r_idx
        x_clean[n0 : n0 + burst_len] = pilot_b * np.exp(1j * (phi0 + omega * t_abs))
        active_mask[n0 : n0 + burst_len] = True

    if channel == "multipath_3tap":
        x_clean = _apply_static_multipath(x_clean, rng)

    iq = add_awgn_by_active_signal_power(x_clean, float(snr_db), rng, active_mask=active_mask)

    if task == "TASK_B_CFO_SIGN":
        sem = "POS" if nu > 0.0 else "NEG"
        opt_map = OPT_2_SIGN[int(rng.integers(0, len(OPT_2_SIGN)))]
    else:
        sem = _nu_to_quad_label(nu)
        opt_map = OPT_4_QUAD[int(rng.integers(0, len(OPT_4_QUAD)))]

    gold = dict((v, k) for k, v in opt_map)[sem]
    return S24APageSpec(
        page_id=f"{split}_{task}_r{root_id:05d}",
        root_id=int(root_id),
        split=split,
        task=task,
        iq_page=iq,
        snr_db=float(snr_db),
        channel=channel,
        true_nu=float(nu),
        gap_patches=0,
        semantic_label=sem,
        option_map=opt_map,
        gold_letter=gold,
        query_suffix=_format_suffix(task, opt_map),
        unseen_cfo_band=is_unseen,
    )


def build_task_c_gap_pair(
    *,
    root_id: int,
    split: Literal["train", "eval"],
    snr_db: float,
    gap_patches: int,
    channel: Literal["single_path", "multipath_3tap"],
    seed: int = 24001,
) -> tuple[S24APageSpec, S24APageSpec]:
    """Construct a PAIRED `(CONT, FLIP)` Task C cross-silent-gap phase-tracking root.

    Burst 1: 48 patches (1,536 samples) -> allows estimating unknown CFO `nu` & carrier phase.
    Silent gap: `gap_patches` patches (`32..128` patches = `1,024..4,096` samples of pure noise/silence).
    Burst 2: 48 patches (1,536 samples) -> either exact coherent continuation (`CONT`) or `pi` phase reversal (`FLIP`).
    Both pages share IDENTICAL Burst 1, IDENTICAL pilot, IDENTICAL CFO, IDENTICAL channel, IDENTICAL gap!
    """
    rng = _rng(f"{split}|TASK_C_GAP_PHASE|r{root_id}|g{gap_patches}|s{seed}")
    pilot_32 = _make_random_period32_pilot(rng)
    b_patches = 48
    b_len = b_patches * TASK_A_PILOT_PERIOD  # 1536 samples
    gap_len = int(gap_patches) * TASK_A_PILOT_PERIOD
    # Center the two bursts + gap inside 8192 samples
    total_span = 2 * b_len + gap_len
    if total_span > PAGE_SAMPLES - 256:
        raise ValueError(f"gap_patches={gap_patches} too wide for PAGE_SAMPLES={PAGE_SAMPLES}")
    start1 = ((PAGE_SAMPLES - total_span) // (2 * TASK_A_PILOT_PERIOD)) * TASK_A_PILOT_PERIOD
    start2 = start1 + b_len + gap_len

    pilot_b = np.tile(pilot_32, b_patches)
    nu, is_unseen = _sample_continuous_nu(rng, split=split, quad_bin=None)
    # Keep |nu| in [0.06, 0.38] so cross-gap coherent continuation is crisp and unambiguous
    nu = math.copysign(min(0.38, max(0.06, abs(nu))), nu)
    omega = 2.0 * math.pi * nu / float(TASK_A_PILOT_PERIOD)
    phi0 = float(rng.uniform(0.0, 2.0 * math.pi))

    t1 = float(start1) + np.arange(b_len, dtype=np.float64)
    t2 = float(start2) + np.arange(b_len, dtype=np.float64)
    b1_wave = pilot_b * np.exp(1j * (phi0 + omega * t1))
    b2_cont = pilot_b * np.exp(1j * (phi0 + omega * t2))
    b2_flip = -b2_cont  # exact pi phase reversal relative to coherent CFO continuation!

    x_cont = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    x_flip = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    active = np.zeros(PAGE_SAMPLES, dtype=bool)
    x_cont[start1 : start1 + b_len] = b1_wave
    x_cont[start2 : start2 + b_len] = b2_cont
    x_flip[start1 : start1 + b_len] = b1_wave
    x_flip[start2 : start2 + b_len] = b2_flip
    active[start1 : start1 + b_len] = True
    active[start2 : start2 + b_len] = True

    if channel == "multipath_3tap":
        # Use identical channel draw for both CONT and FLIP in the pair
        rng_ch = _rng(f"{split}|TASK_C_CH|r{root_id}|s{seed}")
        x_cont = _apply_static_multipath(x_cont, rng_ch)
        rng_ch2 = _rng(f"{split}|TASK_C_CH|r{root_id}|s{seed}")
        x_flip = _apply_static_multipath(x_flip, rng_ch2)

    iq_cont = add_awgn_by_active_signal_power(x_cont, float(snr_db), rng, active_mask=active)
    iq_flip = add_awgn_by_active_signal_power(x_flip, float(snr_db), rng, active_mask=active)

    opt_c = OPT_2_GAP[int(rng.integers(0, len(OPT_2_GAP)))]
    opt_f = OPT_2_GAP[int(rng.integers(0, len(OPT_2_GAP)))]
    gold_c = dict((v, k) for k, v in opt_c)["CONT"]
    gold_f = dict((v, k) for k, v in opt_f)["FLIP"]

    p_cont = S24APageSpec(
        page_id=f"{split}_TASK_C_r{root_id:05d}_CONT",
        root_id=int(root_id),
        split=split,
        task="TASK_C_GAP_PHASE",
        iq_page=iq_cont,
        snr_db=float(snr_db),
        channel=channel,
        true_nu=float(nu),
        gap_patches=int(gap_patches),
        semantic_label="CONT",
        option_map=opt_c,
        gold_letter=gold_c,
        query_suffix=_format_suffix("TASK_C_GAP_PHASE", opt_c, gap_patches=gap_patches),
        unseen_cfo_band=is_unseen,
    )
    p_flip = S24APageSpec(
        page_id=f"{split}_TASK_C_r{root_id:05d}_FLIP",
        root_id=int(root_id),
        split=split,
        task="TASK_C_GAP_PHASE",
        iq_page=iq_flip,
        snr_db=float(snr_db),
        channel=channel,
        true_nu=float(nu),
        gap_patches=int(gap_patches),
        semantic_label="FLIP",
        option_map=opt_f,
        gold_letter=gold_f,
        query_suffix=_format_suffix("TASK_C_GAP_PHASE", opt_f, gap_patches=gap_patches),
        unseen_cfo_band=is_unseen,
    )
    return p_cont, p_flip


def render_page_to_s20_table(iq_page: np.ndarray) -> str:
    """Render any 8,192-sample IQ page through the unmodified Stage 20 352-token Gram extractor (for Arm T0)."""
    st, _, _ = canonicalize_state_and_aliases(extract_s20_operator_state(iq_page, mode="full"))
    return render_s20_struct_table(st)


def build_stage24a_train_and_eval_sets(
    *,
    train_pages_total: int = 768,
    seed: int = 24001,
) -> tuple[list[S24APageSpec], list[S24APageSpec]]:
    """Build deterministic matched training stream (`train_pages_total`) and held-out 384-page eval suite.

    Eval suite (`384` pages, 100% disjoint roots from training):
      - `TASK_A_CFO_SIGN`: 64 pages (32 opposite-CFO pairs covering k=1..31 + k=16, noiseless)
      - `TASK_B_CFO_SIGN`: 128 pages (64 paired +/- roots across SNR {-5, -2.5, 0} dB x {single, multipath})
      - `TASK_B_CFO_QUAD`: 96 pages (24 roots x 4 frequency bins across SNR {-5, -2.5, 0} dB x {single, multipath})
      - `TASK_C_GAP_PHASE`: 96 pages (48 paired CONT/FLIP roots across gaps {32, 48, 64, 96, 128} & SNR {-2.5, 0, +3} dB)
    """
    rng_tr = _rng(f"train_sched|s{seed}")
    train_pages: list[S24APageSpec] = []
    # Mix cleanly in every 8-page micro-epoch:
    #   2 Task A (paired +/-), 2 Task B1 (paired +/-), 2 Task B2 (quad), 2 Task C (paired CONT/FLIP)
    n_blocks = train_pages_total // 8
    for b in range(n_blocks):
        # 1. Task A pair (root_id 0..9999)
        k_a = int(rng_tr.integers(1, 32))
        pair_a = build_opposite_cfo_pair(root_id=b, k_cfo=k_a, seed=seed + 101)
        for sgn, x_iq, sem in ((+1, pair_a.x_pos, "POS"), (-1, pair_a.x_neg, "NEG")):
            # 50% noiseless, 50% +0..+10 dB noise during train for robustness
            if int(rng_tr.integers(0, 2)) == 1:
                snr_a = float(rng_tr.uniform(0.0, 12.0))
                x_use = add_awgn_by_active_signal_power(x_iq, snr_a, rng_tr)
            else:
                snr_a = None
                x_use = x_iq
            opt_a = OPT_2_SIGN[int(rng_tr.integers(0, 2))]
            gold_a = dict((v, k) for k, v in opt_a)[sem]
            train_pages.append(
                S24APageSpec(
                    page_id=f"train_TASK_A_r{b:05d}_{sem}",
                    root_id=b,
                    split="train",
                    task="TASK_A_CFO_SIGN",
                    iq_page=x_use,
                    snr_db=snr_a,
                    channel="single_path",
                    true_nu=float(sgn * 32.0 * k_a / 2048.0),
                    gap_patches=0,
                    semantic_label=sem,
                    option_map=opt_a,
                    gold_letter=gold_a,
                    query_suffix=_format_suffix("TASK_A_CFO_SIGN", opt_a),
                )
            )

        # 2. Task B1 pair (+/-)
        snr_b1 = float(rng_tr.uniform(-5.5, 6.0))
        ch_b1: Literal["single_path", "multipath_3tap"] = "single_path" if (b % 2 == 0) else "multipath_3tap"
        train_pages.append(
            build_task_b_page(root_id=20_000 + 2 * b, split="train", task="TASK_B_CFO_SIGN", snr_db=snr_b1, channel=ch_b1, forced_sign=+1, seed=seed)
        )
        train_pages.append(
            build_task_b_page(root_id=20_000 + 2 * b + 1, split="train", task="TASK_B_CFO_SIGN", snr_db=snr_b1, channel=ch_b1, forced_sign=-1, seed=seed)
        )

        # 3. Task B2 (2 quad pages cycling all 4 bins)
        snr_b2 = float(rng_tr.uniform(-5.5, 6.0))
        ch_b2: Literal["single_path", "multipath_3tap"] = "single_path" if ((b + 1) % 2 == 0) else "multipath_3tap"
        for q_off in range(2):
            qb = (2 * b + q_off) % 4
            train_pages.append(
                build_task_b_page(root_id=40_000 + 2 * b + q_off, split="train", task="TASK_B_CFO_QUAD", snr_db=snr_b2, channel=ch_b2, quad_bin=qb, seed=seed)
            )

        # 4. Task C paired (CONT, FLIP)
        snr_c = float(rng_tr.uniform(-3.0, 8.0))
        gap_c = int((32, 48, 64, 96, 128)[b % 5])
        ch_c: Literal["single_path", "multipath_3tap"] = "single_path" if (b % 2 == 0) else "multipath_3tap"
        pc, pf = build_task_c_gap_pair(root_id=60_000 + b, split="train", snr_db=snr_c, gap_patches=gap_c, channel=ch_c, seed=seed)
        train_pages.extend([pc, pf])

    # ---- HELD-OUT EVAL SUITE (384 pages, 100% disjoint root_id >= 100_000) ----
    eval_pages: list[S24APageSpec] = []
    rng_ev = _rng(f"eval_sched|s{seed}")

    # Eval Task A: 32 noiseless opposite-CFO pairs (64 pages, covering all k=1..31 + k=16)
    k_list_eval = list(range(1, 32)) + [16]
    for idx, k_cfo in enumerate(k_list_eval):
        rid = 100_000 + idx
        pair = build_opposite_cfo_pair(root_id=rid, k_cfo=k_cfo, seed=seed + 999)
        opt_shared = OPT_2_SIGN[idx % 2]  # SAME option map for +k and -k so 352-tok prompt is 100% IDENTICAL!
        for sgn, x_iq, sem in ((+1, pair.x_pos, "POS"), (-1, pair.x_neg, "NEG")):
            gold = dict((v, k) for k, v in opt_shared)[sem]
            eval_pages.append(
                S24APageSpec(
                    page_id=f"eval_TASK_A_r{rid}_{sem}",
                    root_id=rid,
                    split="eval",
                    task="TASK_A_CFO_SIGN",
                    iq_page=x_iq,
                    snr_db=None,
                    channel="single_path",
                    true_nu=float(sgn * 32.0 * k_cfo / 2048.0),
                    gap_patches=0,
                    semantic_label=sem,
                    option_map=opt_shared,
                    gold_letter=gold,
                    query_suffix=_format_suffix("TASK_A_CFO_SIGN", opt_shared),
                )
            )

    # Eval Task B1: 128 pages across SNR in (-5.0, -2.5, 0.0) dB x (single_path, multipath_3tap)
    b1_snrs = (-5.0, -2.5, 0.0)
    b1_chs: tuple[Literal["single_path", "multipath_3tap"], ...] = ("single_path", "multipath_3tap")
    for idx in range(64):
        rid = 120_000 + idx
        snr_db = b1_snrs[idx % 3]
        ch = b1_chs[(idx // 3) % 2]
        eval_pages.append(
            build_task_b_page(root_id=rid, split="eval", task="TASK_B_CFO_SIGN", snr_db=snr_db, channel=ch, forced_sign=+1, seed=seed + 202)
        )
        eval_pages.append(
            build_task_b_page(root_id=rid, split="eval", task="TASK_B_CFO_SIGN", snr_db=snr_db, channel=ch, forced_sign=-1, seed=seed + 203)
        )

    # Eval Task B2: 96 pages (24 roots x 4 quad bins) across SNR (-5.0, -2.5, 0.0) dB x (single, multipath)
    for idx in range(24):
        rid = 140_000 + idx
        snr_db = b1_snrs[idx % 3]
        ch = b1_chs[(idx // 3) % 2]
        for qb in range(4):
            eval_pages.append(
                build_task_b_page(root_id=rid, split="eval", task="TASK_B_CFO_QUAD", snr_db=snr_db, channel=ch, quad_bin=qb, seed=seed + 300 + qb)
            )

    # Eval Task C: 96 pages (48 paired CONT/FLIP roots) across gaps {32,48,64,96,128} & SNR {-2.5, 0.0, +3.0} dB
    c_snrs = (-2.5, 0.0, 3.0)
    c_gaps = (32, 48, 64, 96, 128)
    for idx in range(48):
        rid = 160_000 + idx
        snr_db = c_snrs[idx % 3]
        gap_p = c_gaps[idx % len(c_gaps)]
        ch = b1_chs[idx % 2]
        pc, pf = build_task_c_gap_pair(root_id=rid, split="eval", snr_db=snr_db, gap_patches=gap_p, channel=ch, seed=seed + 404)
        eval_pages.extend([pc, pf])

    return train_pages, eval_pages


# ---------------------------------------------------------------------------
# Independent DSP Baselines on Full Stage 24A Eval Suite
# ---------------------------------------------------------------------------

def dsp_eval_task_c_gap_coherent(page: np.ndarray, gap_patches: int) -> dict[str, Any]:
    """Coherent ML DSP solver for Task C: estimates CFO from Burst 1 + tests CONT vs FLIP on Burst 2."""
    x = np.asarray(page, dtype=np.complex128)
    b_patches = 48
    b_len = b_patches * TASK_A_PILOT_PERIOD
    gap_len = int(gap_patches) * TASK_A_PILOT_PERIOD
    total_span = 2 * b_len + gap_len
    start1 = ((PAGE_SAMPLES - total_span) // (2 * TASK_A_PILOT_PERIOD)) * TASK_A_PILOT_PERIOD
    start2 = start1 + b_len + gap_len

    # Estimate CFO from Burst 1 via zero-padded coherent FFT across its 48 patches
    p1 = x[start1 : start1 + b_len].reshape(b_patches, TASK_A_PILOT_PERIOD)
    p2 = x[start2 : start2 + b_len].reshape(b_patches, TASK_A_PILOT_PERIOD)
    fft_n = 2048
    spec = np.fft.fft(p1, n=fft_n, axis=0)
    power = np.sum(np.abs(spec) ** 2, axis=1)
    freqs = np.fft.fftfreq(fft_n, d=1.0)
    valid = (np.abs(freqs) > 0.04) & (np.abs(freqs) < 0.46)
    idx_v = np.flatnonzero(valid)
    nu_hat = float(freqs[idx_v[int(np.argmax(power[idx_v]))]])
    omega_hat = 2.0 * math.pi * nu_hat / float(TASK_A_PILOT_PERIOD)

    # Fine-refine omega_hat jointly over Burst 1 & Burst 2 coherent sum for exact phase tracking across gap
    t1 = float(start1) + np.arange(b_len, dtype=np.float64)
    t2 = float(start2) + np.arange(b_len, dtype=np.float64)
    best_score = -1.0
    best_label = "CONT"
    # Fine local grid around nu_hat (+/- 1.5 FFT bins)
    dnu_grid = np.linspace(-1.5 / fft_n, 1.5 / fft_n, 31)
    for dnu in dnu_grid:
        om = omega_hat + 2.0 * math.pi * dnu / float(TASK_A_PILOT_PERIOD)
        d1 = (x[start1 : start1 + b_len] * np.exp(-1j * om * t1)).reshape(b_patches, TASK_A_PILOT_PERIOD).mean(axis=0)
        d2 = (x[start2 : start2 + b_len] * np.exp(-1j * om * t2)).reshape(b_patches, TASK_A_PILOT_PERIOD).mean(axis=0)
        corr = float(np.vdot(d1, d2).real)
        if abs(corr) > best_score:
            best_score = abs(corr)
            best_label = "CONT" if corr >= 0.0 else "FLIP"
    return {"pred_label": best_label, "nu_hat": nu_hat, "corr_mag": best_score}


def evaluate_dsp_baselines_on_suite(eval_pages: Sequence[S24APageSpec]) -> dict[str, Any]:
    """Compute prompt-blind DSP reference accuracy across all 4 Stage 24A eval tasks."""
    stats: dict[str, dict[str, int]] = {}
    for p in eval_pages:
        st = stats.setdefault(p.task, {"n": 0, "lag32_ok": 0, "ml_ok": 0})
        st["n"] += 1
        if p.task in ("TASK_A_CFO_SIGN", "TASK_B_CFO_SIGN"):
            l32 = dsp_lag32_correlator_sign(p.iq_page)
            ml = dsp_coherent_ml_cfo_search(p.iq_page)
            st["lag32_ok"] += int(("POS" if l32["pred_sign"] > 0 else "NEG") == p.semantic_label)
            st["ml_ok"] += int(("POS" if ml["pred_sign"] > 0 else "NEG") == p.semantic_label)
        elif p.task == "TASK_B_CFO_QUAD":
            l32 = dsp_lag32_correlator_sign(p.iq_page)
            nu_l32 = l32["est_omega_rad_per_sample"] * float(TASK_A_PILOT_PERIOD) / (2.0 * math.pi)
            ml = dsp_coherent_ml_cfo_search(p.iq_page)
            st["lag32_ok"] += int(_nu_to_quad_label(nu_l32) == p.semantic_label)
            st["ml_ok"] += int(_nu_to_quad_label(ml["nu_hat_cycles_per_patch"]) == p.semantic_label)
        elif p.task == "TASK_C_GAP_PHASE":
            # Lag-32 cannot bridge a 32..128 patch silent gap (chance = 50%); ML coherent tracks across gap
            ml_c = dsp_eval_task_c_gap_coherent(p.iq_page, p.gap_patches)
            st["lag32_ok"] += int("CONT" == p.semantic_label)  # trivial constant baseline
            st["ml_ok"] += int(ml_c["pred_label"] == p.semantic_label)

    out: dict[str, Any] = {}
    for task, st in sorted(stats.items()):
        n = max(1, st["n"])
        out[task] = {
            "n_pages": st["n"],
            "dsp_lag32_acc": round(st["lag32_ok"] / float(n), 4),
            "dsp_coherent_ml_acc": round(st["ml_ok"] / float(n), 4),
        }
    return out
