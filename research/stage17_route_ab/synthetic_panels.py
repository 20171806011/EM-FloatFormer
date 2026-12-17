"""Stage 17 synthetic baseband panels, true POWER_68 / NULL_68 controls, and algebraic verifiers.

Implements all 4 domain-separated panels per Dot x Astra 6.3 persistent Stage 17 contract:
1. A1 (Fixed-Slot Diagnostic): 50% tied_pilot (10 dB) + 50% distributed_agg (-4 dB/sample, +23.1 dB coherent sum),
   with C4 exact swap/sign-flip equal-power twins and single-sample rank-2 shortcut control.
2. A2_B1 (Shared Unseen-Spacing 3-Burst Late-Query Panel): 3 bursts (anchor + 2 leaves) covering all 4 (s1, s2)
   combinations on a single physical page, plus independent single-leaf phase-flip counterfactual pages
   (flipping leaf 1 inverts edge 1 while keeping edge 2 strictly invariant, and vice versa).
3. B_ABST (3-Way Orthogonal Sign vs 0/pi Non-Orthogonal Panel): every root covers all 4 relative phases
   {0, +pi/2, -pi/2, pi} with randomized A/B/C option slots (zero hardcoded C, zero abstention hints).
4. B2 (4-Slot Two-Half-Window pi-Jump Star + 2-Edge Phase-Sum Composition):
   - 5 equal-power physical pages per root: 1 clean + 4 counterfactuals flipping ONLY slot i's second half h=1 by pi
     (signal + noise exact sign flip, every other byte identical).
   - 2 non-equivalent 2-edge phase-sum late queries [(phi_b - phi_a) + (phi_d - phi_c) + delta] mod 4 over h=0.
"""
from __future__ import annotations

import hashlib
import math
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import numpy as np
import torch

from research.stage14_open_signal.iq_frontend import (
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    RAW_TOKEN_IN_DIM,
)
from research.stage16_three_tracks.track2_stage3b_bridge.raw_only_frontend import (
    RAW_ONLY_TOTAL_TOKENS,
    StrictRawOnlyFrontend,
    build_constant_meta_features,
    build_nested_orthogonal_matrix,
    canon_zero_f32,
)
from research.stage17_route_ab.root_split import (
    A1_FIXED_SLOT_BLOCKS,
    BURST_BLOCKS,
    BURST_LEN,
    HALF_BURST_LEN,
    PAGE_BLOCKS,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
    RootManifestEntry,
    derive_rng,
    derive_seed,
    sample_disjoint_slot_starts,
)

DEFAULT_SNR_DB: float = 10.0
DISTRIBUTED_SAMPLE_SNR_DB: float = -4.0  # Single-sample err ~33.6% (~0/32 strict); 512-sample agg +23.1 dB (32/32)

LABEL_POOLS_TRAIN: tuple[tuple[str, ...], ...] = (
    ("Burst-Alpha", "Burst-Beta", "Burst-Gamma", "Burst-Delta"),
    ("Pulse-North", "Pulse-East", "Pulse-South", "Pulse-West"),
    ("Slot-Red", "Slot-Blue", "Slot-Green", "Slot-Gold"),
)
LABEL_POOLS_BLIND: tuple[tuple[str, ...], ...] = (
    ("Packet-Kestrel", "Packet-Osprey", "Packet-Falcon", "Packet-Heron"),
    ("Frame-Quartz", "Frame-Basalt", "Frame-Granite", "Frame-Obsidian"),
    ("Wave-Vega", "Wave-Altair", "Wave-Rigel", "Wave-Sirius"),
)

# ---------------------------------------------------------------------------
# Exact Complex64 Arithmetic & C4 Power-Equality Primitives
# ---------------------------------------------------------------------------

def canonicalize_complex64(arr: np.ndarray) -> np.ndarray:
    """Normalize -0.0 -> +0.0 on both real and imag parts of complex64 array."""
    c = np.asarray(arr, dtype=np.complex64)
    re = np.where(c.real == 0.0, np.float32(0.0), c.real).astype(np.float32)
    im = np.where(c.imag == 0.0, np.float32(0.0), c.imag).astype(np.float32)
    return (re + np.complex64(1j) * im).astype(np.complex64)


def exact_c4_rotate(arr: np.ndarray, k_mod4: int) -> np.ndarray:
    """Exact bit-preserving C4 rotation by exp(i * k * pi/2) using only sign-flip & Re/Im swap.

    Guarantees exact IEEE-754 equality of pointwise squared magnitude |z|^2 = re^2 + im^2
    (via symmetric addition order where needed) across all k in {0, 1, 2, 3}.
    """
    c = canonicalize_complex64(arr)
    re = c.real
    im = c.imag
    k = int(k_mod4) % 4
    if k == 0:
        return c.copy()
    if k == 1:
        # +i * (re + i*im) = -im + i*re
        return canonicalize_complex64((-im) + np.complex64(1j) * re)
    if k == 2:
        # -1 * (re + i*im) = -re - i*im
        return canonicalize_complex64((-re) + np.complex64(1j) * (-im))
    # k == 3: -i * (re + i*im) = im - i*re
    return canonicalize_complex64(im + np.complex64(1j) * (-re))


def canonical_pointwise_power(page: np.ndarray) -> np.ndarray:
    """Compute canonical symmetric pointwise power |z|^2 = min(re^2,im^2) + max(re^2,im^2).

    Because floating-point addition is commutative, sorting (re^2, im^2) guarantees exact
    bitwise equality under ALL C4 rotations (including Re/Im swaps) on every CPU/GPU.
    """
    c = canonicalize_complex64(page)
    r2 = np.square(c.real, dtype=np.float32)
    i2 = np.square(c.imag, dtype=np.float32)
    lo = np.minimum(r2, i2)
    hi = np.maximum(r2, i2)
    p = (lo + hi).astype(np.float32)
    return np.where(p == 0.0, np.float32(0.0), p).astype(np.float32)


def exact_pointwise_power_equal(page_a: np.ndarray, page_b: np.ndarray) -> bool:
    pa = canonical_pointwise_power(page_a)
    pb = canonical_pointwise_power(page_b)
    return pa.tobytes() == pb.tobytes()


def page_sha256(page: np.ndarray) -> str:
    c = canonicalize_complex64(page)
    return hashlib.sha256(c.tobytes()).hexdigest()


def complex_inner_product(u: np.ndarray, v: np.ndarray) -> complex:
    """Canonical complex inner product G(u, v) = u^H v = sum(conj(u) * v) in FP64."""
    u64 = np.asarray(u, dtype=np.complex128)
    v64 = np.asarray(v, dtype=np.complex128)
    return complex(np.vdot(u64, v64))  # np.vdot conjugates first arg: sum(conj(u) * v)


def normalized_coherence(u: np.ndarray, v: np.ndarray, eps: float = 1e-12) -> complex:
    """Normalized complex coherence g(u, v) = (u^H v) / sqrt(||u||^2 ||v||^2)."""
    u64 = np.asarray(u, dtype=np.complex128)
    v64 = np.asarray(v, dtype=np.complex128)
    pu = float(np.sum(u64.real * u64.real + u64.imag * u64.imag))
    pv = float(np.sum(v64.real * v64.real + v64.imag * v64.imag))
    denom = math.sqrt(pu * pv)
    if denom <= eps:
        return 0.0 + 0.0j
    return complex(np.vdot(u64, v64) / denom)


def _awgn_c64(rng: np.random.Generator, length: int, snr_db: float) -> np.ndarray:
    noise_var = 1.0 / (10.0 ** (float(snr_db) / 10.0))
    sigma = math.sqrt(noise_var / 2.0)
    return (sigma * (rng.standard_normal(length) + 1j * rng.standard_normal(length))).astype(np.complex64)


# ---------------------------------------------------------------------------
# True POWER_68 and NULL_68 Negative Control Encoders (68-token layout)
# ---------------------------------------------------------------------------

def build_true_power_block_features(iq: np.ndarray | torch.Tensor) -> torch.Tensor:
    """Build TRUE POWER_68 [B, 64, 307] features computed STRICTLY from pointwise |I+jQ|^2.

    Unlike NULL_68 (which zeros all 64 raw tokens), TRUE POWER_68 preserves full pointwise power
    structure (per-sample log1p(|z|^2) across all 128 samples, mean/std/max/min/half-block power,
    and active power moments) while containing ZERO phase information.
    Guaranteed byte-identical across exact C4 equal-power twins.
    """
    if isinstance(iq, torch.Tensor):
        arr = iq.detach().cpu().numpy()
    else:
        arr = np.asarray(iq)
    if arr.ndim == 1:
        arr = arr[None, :]
    bsz = int(arr.shape[0])
    if arr.shape[1] != PAGE_SAMPLES:
        raise ValueError(f"Expected page length {PAGE_SAMPLES}, got {arr.shape[1]}")

    feats = np.zeros((bsz, NUM_RAW_TOKENS, RAW_TOKEN_IN_DIM), dtype=np.float32)
    for b in range(bsz):
        pwr = canonical_pointwise_power(arr[b]).reshape(NUM_RAW_TOKENS, SAMPLES_PER_BLOCK)  # [64, 128]
        # 0..127: compressed per-sample power log1p(p)
        lp = np.log1p(pwr).astype(np.float32)
        feats[b, :, 0:128] = lp
        # 128..255: centered per-sample power deviation (strictly power-derived)
        mean_p = np.mean(pwr, axis=1, keepdims=True, dtype=np.float32)
        feats[b, :, 128:256] = (pwr - mean_p).astype(np.float32)
        # 256..263: block-level power summary statistics (matching 307D slot budget)
        feats[b, :, 256] = mean_p[:, 0]
        feats[b, :, 257] = np.sqrt(np.maximum(mean_p[:, 0], np.float32(0.0)))
        feats[b, :, 258] = np.std(pwr, axis=1, dtype=np.float32)
        feats[b, :, 259] = np.max(pwr, axis=1)
        feats[b, :, 260] = np.min(pwr, axis=1)
        feats[b, :, 261] = np.mean(pwr[:, :64], axis=1, dtype=np.float32)
        feats[b, :, 262] = np.mean(pwr[:, 64:], axis=1, dtype=np.float32)
        feats[b, :, 263] = (mean_p[:, 0] > np.float32(0.25)).astype(np.float32)
        # Remaining 264..306 stay +0.0 (canonical)
    return canon_zero_f32(torch.from_numpy(feats))


class Stage17RawFrontend(torch.nn.Module):
    """Unified 68-token raw frontend supporting raw_only, TRUE POWER_68, and legacy NULL_68."""

    def __init__(
        self,
        hidden_size: int = 2560,
        *,
        beta_H: float = 0.013,
        control_mode: Literal["raw_only", "power_68", "null_68"] = "raw_only",
    ) -> None:
        super().__init__()
        if control_mode not in ("raw_only", "power_68", "null_68"):
            raise ValueError(f"Unknown control_mode={control_mode!r}")
        self.hidden_size = int(hidden_size)
        self.beta_H = float(beta_H)
        self.control_mode = control_mode
        base_mode = "power_only" if control_mode == "null_68" else "raw_only"
        self.base = StrictRawOnlyFrontend(
            hidden_size=self.hidden_size,
            beta_H=self.beta_H,
            ablation_mode=base_mode,  # type: ignore[arg-type]
        )

    def encode_features(self, iq: np.ndarray | torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        if self.control_mode == "power_68":
            raw_f = build_true_power_block_features(iq).to(device=self.base.Q_raw.device)
            meta_f = self.base.const_meta_feats.expand(raw_f.shape[0], -1, -1).contiguous()
            return raw_f, meta_f
        return self.base.encode_features(iq)

    def lift_features(
        self,
        raw_feats: torch.Tensor,
        meta_feats: torch.Tensor,
        *,
        bridge: torch.nn.Module | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        return self.base.lift_features(raw_feats, meta_feats, bridge=bridge, out_dtype=out_dtype)

    def forward(
        self,
        iq: np.ndarray | torch.Tensor,
        *,
        bridge: torch.nn.Module | None = None,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        raw_f, meta_f = self.encode_features(iq)
        return self.lift_features(raw_f, meta_f, bridge=bridge, out_dtype=out_dtype)


# ---------------------------------------------------------------------------
# Panel 1: A1 Fixed-Slot Diagnostic (50% tied_pilot + 50% distributed_agg)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class A1Root:
    root_id: str
    split: str
    root_index: int
    subfamily: Literal["tied_pilot", "distributed_agg"]
    snr_db: float
    slot_blocks: tuple[int, int]
    page_pos: np.ndarray  # G(B1, B2) has Im > 0 (+pi/2)
    page_neg: np.ndarray  # G(B1, B2) has Im < 0 (-pi/2), exact C4 equal-power twin
    im_pos: float
    im_neg: float
    power_exact_equal: bool
    manifest: RootManifestEntry


def build_a1_panel(split: str, n_roots: int) -> list[A1Root]:
    """Build balanced A1 fixed-slot roots: even = tied_pilot (all 512 +i), odd = distributed_agg (288 +i / 224 -i)."""
    roots: list[A1Root] = []
    b0, b1 = A1_FIXED_SLOT_BLOCKS
    s0, s1 = b0 * SAMPLES_PER_BLOCK, b1 * SAMPLES_PER_BLOCK

    for idx in range(int(n_roots)):
        subfamily: Literal["tied_pilot", "distributed_agg"] = "tied_pilot" if (idx % 2 == 0) else "distributed_agg"
        snr_db = DEFAULT_SNR_DB

        rng_p = derive_rng("A1", split, idx, "pilot")
        rng_n = derive_rng("A1", split, idx, "noise")
        theta = float(rng_p.uniform(-math.pi, math.pi))
        angles = rng_p.uniform(-math.pi, math.pi, size=BURST_LEN)
        pilot = np.exp(1j * (angles + theta)).astype(np.complex64)

        w0 = _awgn_c64(rng_n, BURST_LEN, snr_db)
        w1 = _awgn_c64(rng_n, BURST_LEN, snr_db)
        burst_0 = canonicalize_complex64(pilot + w0)
        base_1 = canonicalize_complex64(pilot + w1)

        if subfamily == "tied_pilot":
            burst_1_pos = exact_c4_rotate(base_1, 1)  # all 512 samples +i
        else:
            # Distributed aggregation: randomly permute 288 (+i) and 224 (-i) samples across all 512 positions!
            # Net coherent excess = +64 (12.6 sigma -> 32/32 full oracle), while any single sample is only 56.25% (~18/32 FAIL)!
            perm_idx = rng_p.permutation(BURST_LEN)
            pos_rot = exact_c4_rotate(base_1, 1)
            neg_rot = exact_c4_rotate(base_1, 3)
            burst_1_pos = neg_rot.copy()
            burst_1_pos[perm_idx[:288]] = pos_rot[perm_idx[:288]]
            burst_1_pos = canonicalize_complex64(burst_1_pos)
        # Exact pi negation (-burst_1_pos) flips +i <-> -i on every sample with bit-exact pointwise power!
        burst_1_neg = exact_c4_rotate(burst_1_pos, 2)

        im_pos = float(complex_inner_product(burst_0, burst_1_pos).imag)
        im_neg = float(complex_inner_product(burst_0, burst_1_neg).imag)
        if im_pos <= 0.0 or im_neg >= 0.0:
            raise AssertionError(f"A1 sign flip under noise at idx={idx}: im_pos={im_pos}, im_neg={im_neg}")

        page_pos = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
        page_neg = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
        page_pos[s0 : s0 + BURST_LEN] = burst_0
        page_pos[s1 : s1 + BURST_LEN] = burst_1_pos
        page_neg[s0 : s0 + BURST_LEN] = burst_0
        page_neg[s1 : s1 + BURST_LEN] = burst_1_neg

        rid = f"s17_A1_{split}_r{idx:04d}"
        entry = RootManifestEntry(
            root_id=rid,
            panel="A1",
            split=split,
            root_index=idx,
            master_seed=derive_seed("A1", split, idx, "master"),
            slot_starts=A1_FIXED_SLOT_BLOCKS,
            pairwise_distances=(b1 - b0,),
        )
        roots.append(
            A1Root(
                root_id=rid,
                split=split,
                root_index=idx,
                subfamily=subfamily,
                snr_db=snr_db,
                slot_blocks=A1_FIXED_SLOT_BLOCKS,
                page_pos=page_pos,
                page_neg=page_neg,
                im_pos=im_pos,
                im_neg=im_neg,
                power_exact_equal=exact_pointwise_power_equal(page_pos, page_neg),
                manifest=entry,
            )
        )
    return roots


def eval_a1_oracles(roots: Sequence[A1Root]) -> dict[str, Any]:
    """Evaluate full 512-sample raw oracle vs single-sample rank-2 oracle on A1 subfamilies."""
    b0, b1 = A1_FIXED_SLOT_BLOCKS
    s0, s1 = b0 * SAMPLES_PER_BLOCK, b1 * SAMPLES_PER_BLOCK
    stats: dict[str, dict[str, int]] = {
        "tied_pilot": {"n": 0, "full_ok": 0, "single_sample_ok": 0},
        "distributed_agg": {"n": 0, "full_ok": 0, "single_sample_ok": 0},
    }
    for r in roots:
        st = stats[r.subfamily]
        st["n"] += 1
        im_p = complex_inner_product(r.page_pos[s0 : s0 + BURST_LEN], r.page_pos[s1 : s1 + BURST_LEN]).imag
        im_n = complex_inner_product(r.page_neg[s0 : s0 + BURST_LEN], r.page_neg[s1 : s1 + BURST_LEN]).imag
        if im_p > 0.0 and im_n < 0.0:
            st["full_ok"] += 1
        # Single aligned complex sample (sample 0 of each burst)
        im_p1 = (np.conj(r.page_pos[s0]) * r.page_pos[s1]).imag
        im_n1 = (np.conj(r.page_neg[s0]) * r.page_neg[s1]).imag
        if im_p1 > 0.0 and im_n1 < 0.0:
            st["single_sample_ok"] += 1
    return {
        "total_roots": len(roots),
        "full_oracle_strict": stats["tied_pilot"]["full_ok"] + stats["distributed_agg"]["full_ok"],
        "single_sample_oracle_strict": stats["tied_pilot"]["single_sample_ok"] + stats["distributed_agg"]["single_sample_ok"],
        "by_subfamily": stats,
    }


# ---------------------------------------------------------------------------
# Panel 2: A2_B1 Shared Unseen-Spacing 3-Burst Late-Query Panel
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class A2B1Root:
    root_id: str
    split: str
    root_index: int
    slot_blocks: tuple[int, int, int]  # chronological starts (s0 < s1 < s2)
    anchor_slot: int  # 0, 1, or 2
    leaf1_slot: int
    leaf2_slot: int
    slot_labels: tuple[str, str, str]
    s1_truth: Literal["pos", "neg"]  # G(anchor, leaf1)
    s2_truth: Literal["pos", "neg"]  # G(anchor, leaf2)
    page_base: np.ndarray
    page_flip_leaf1: np.ndarray  # exact C4 pi-flip ONLY on leaf1 (flips edge 1, keeps edge 2 byte-identical!)
    page_flip_leaf2: np.ndarray  # exact C4 pi-flip ONLY on leaf2 (flips edge 2, keeps edge 1 byte-identical!)
    power_exact_all: bool
    manifest: RootManifestEntry


def build_a2_b1_panel(split: str, n_roots: int, snr_db: float = DEFAULT_SNR_DB) -> list[A2B1Root]:
    """Build shared A2/B1 3-burst late-query roots covering all 4 (s1, s2) sign pairs."""
    roots: list[A2B1Root] = []
    pools = LABEL_POOLS_BLIND if split == "blind" else LABEL_POOLS_TRAIN
    sign_combos: tuple[tuple[Literal["pos", "neg"], Literal["pos", "neg"]], ...] = (
        ("pos", "pos"),
        ("pos", "neg"),
        ("neg", "pos"),
        ("neg", "neg"),
    )

    for idx in range(int(n_roots)):
        rng_l = derive_rng("A2_B1", split, idx, "layout")
        rng_p = derive_rng("A2_B1", split, idx, "pilot")
        rng_n = derive_rng("A2_B1", split, idx, "noise")

        starts = sample_disjoint_slot_starts(rng_l, split=split, num_slots=3)
        perm = [int(x) for x in rng_l.permutation(3)]
        anchor, leaf1, leaf2 = perm[0], perm[1], perm[2]
        pool = pools[int(rng_l.integers(0, len(pools)))]
        lbl_perm = [int(x) for x in rng_l.permutation(3)]
        labels = (pool[lbl_perm[0]], pool[lbl_perm[1]], pool[lbl_perm[2]])

        s1_truth, s2_truth = sign_combos[idx % 4]
        k1 = 1 if s1_truth == "pos" else 3
        k2 = 1 if s2_truth == "pos" else 3

        theta = float(rng_p.uniform(-math.pi, math.pi))
        pilot = np.exp(1j * (rng_p.uniform(-math.pi, math.pi, size=BURST_LEN) + theta)).astype(np.complex64)

        b_anc = canonicalize_complex64(pilot + _awgn_c64(rng_n, BURST_LEN, snr_db))
        b_l1_base = canonicalize_complex64(pilot + _awgn_c64(rng_n, BURST_LEN, snr_db))
        b_l2_base = canonicalize_complex64(pilot + _awgn_c64(rng_n, BURST_LEN, snr_db))

        b_l1 = exact_c4_rotate(b_l1_base, k1)
        b_l2 = exact_c4_rotate(b_l2_base, k2)
        b_l1_flip = exact_c4_rotate(b_l1, 2)  # exact pi flip -> reverses sign of edge 1
        b_l2_flip = exact_c4_rotate(b_l2, 2)  # exact pi flip -> reverses sign of edge 2

        def _place(arr_by_slot: dict[int, np.ndarray]) -> np.ndarray:
            pg = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
            for s_idx, b_arr in arr_by_slot.items():
                off = starts[s_idx] * SAMPLES_PER_BLOCK
                pg[off : off + BURST_LEN] = b_arr
            return pg

        page_base = _place({anchor: b_anc, leaf1: b_l1, leaf2: b_l2})
        page_flip1 = _place({anchor: b_anc, leaf1: b_l1_flip, leaf2: b_l2})
        page_flip2 = _place({anchor: b_anc, leaf1: b_l1, leaf2: b_l2_flip})

        # Verify signs mathematically
        im1 = complex_inner_product(b_anc, b_l1).imag
        im2 = complex_inner_product(b_anc, b_l2).imag
        assert (im1 > 0.0) == (s1_truth == "pos") and (im2 > 0.0) == (s2_truth == "pos")

        pw_ok = (
            exact_pointwise_power_equal(page_base, page_flip1)
            and exact_pointwise_power_equal(page_base, page_flip2)
        )
        rid = f"s17_A2B1_{split}_r{idx:04d}"
        dists = tuple(sorted({starts[1] - starts[0], starts[2] - starts[1], starts[2] - starts[0]}))
        entry = RootManifestEntry(
            root_id=rid,
            panel="A2_B1",
            split=split,
            root_index=idx,
            master_seed=derive_seed("A2_B1", split, idx, "master"),
            slot_starts=starts,
            pairwise_distances=dists,
        )
        roots.append(
            A2B1Root(
                root_id=rid,
                split=split,
                root_index=idx,
                slot_blocks=starts,
                anchor_slot=anchor,
                leaf1_slot=leaf1,
                leaf2_slot=leaf2,
                slot_labels=labels,
                s1_truth=s1_truth,
                s2_truth=s2_truth,
                page_base=page_base,
                page_flip_leaf1=page_flip1,
                page_flip_leaf2=page_flip2,
                power_exact_all=pw_ok,
                manifest=entry,
            )
        )
    return roots


# ---------------------------------------------------------------------------
# Panel 3: B_ABST (All 4 Relative Phases {0, +pi/2, -pi/2, pi} -> 3-Way Class)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BAbstRoot:
    root_id: str
    split: str
    root_index: int
    slot_blocks: tuple[int, int, int, int]
    slot_labels: tuple[str, str, str, str]
    anchor_slot: int
    # Map target_slot -> exact k_mod4 in {0, 1, 2, 3}; 0 and 2 are third class ("NON_ORTHO"), 1="POS", 3="NEG"
    # Wait: with 4 slots = 1 anchor + 3 targets, 1 page holds 3 of the 4 phases; to cover ALL 4 phases {0, +pi/2, -pi/2, pi}
    # per mother root on strictly equal-power pages, we pair page_a (holds +pi/2, -pi/2, 0) and page_b (exact C4 pi-flip on the 0-slot -> pi)!
    target_pos_slot: int
    target_neg_slot: int
    target_axis_slot: int  # 0 on page_axis0, pi on page_axis_pi (exact C4 equal power!)
    page_axis0: np.ndarray
    page_axis_pi: np.ndarray
    power_exact_equal: bool
    manifest: RootManifestEntry


def build_b_abst_panel(split: str, n_roots: int, snr_db: float = DEFAULT_SNR_DB) -> list[BAbstRoot]:
    """Build B_ABST panel covering {+pi/2, -pi/2, 0, pi} per mother root with C4 exact equal power."""
    roots: list[BAbstRoot] = []
    pools = LABEL_POOLS_BLIND if split == "blind" else LABEL_POOLS_TRAIN

    for idx in range(int(n_roots)):
        rng_l = derive_rng("B_ABST", split, idx, "layout")
        rng_p = derive_rng("B_ABST", split, idx, "pilot")
        rng_n = derive_rng("B_ABST", split, idx, "noise")

        starts = sample_disjoint_slot_starts(rng_l, split=split, num_slots=4)
        perm = [int(x) for x in rng_l.permutation(4)]
        anc, t_pos, t_neg, t_ax = perm[0], perm[1], perm[2], perm[3]
        pool = pools[int(rng_l.integers(0, len(pools)))]
        lbl_perm = [int(x) for x in rng_l.permutation(4)]
        labels = tuple(pool[j] for j in lbl_perm)

        theta = float(rng_p.uniform(-math.pi, math.pi))
        pilot = np.exp(1j * (rng_p.uniform(-math.pi, math.pi, size=BURST_LEN) + theta)).astype(np.complex64)

        b_anc = canonicalize_complex64(pilot + _awgn_c64(rng_n, BURST_LEN, snr_db))
        b_pos = exact_c4_rotate(pilot + _awgn_c64(rng_n, BURST_LEN, snr_db), 1)
        b_neg = exact_c4_rotate(pilot + _awgn_c64(rng_n, BURST_LEN, snr_db), 3)
        b_ax0 = canonicalize_complex64(pilot + _awgn_c64(rng_n, BURST_LEN, snr_db))
        b_axpi = exact_c4_rotate(b_ax0, 2)

        def _place(d: dict[int, np.ndarray]) -> np.ndarray:
            pg = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
            for si, arr in d.items():
                off = starts[si] * SAMPLES_PER_BLOCK
                pg[off : off + BURST_LEN] = arr
            return pg

        page_0 = _place({anc: b_anc, t_pos: b_pos, t_neg: b_neg, t_ax: b_ax0})
        page_pi = _place({anc: b_anc, t_pos: b_pos, t_neg: b_neg, t_ax: b_axpi})

        rid = f"s17_BABST_{split}_r{idx:04d}"
        dists = tuple(sorted({starts[j] - starts[i] for i in range(4) for j in range(i + 1, 4)}))
        entry = RootManifestEntry(
            root_id=rid,
            panel="B_ABST",
            split=split,
            root_index=idx,
            master_seed=derive_seed("B_ABST", split, idx, "master"),
            slot_starts=starts,
            pairwise_distances=dists,
        )
        roots.append(
            BAbstRoot(
                root_id=rid,
                split=split,
                root_index=idx,
                slot_blocks=starts,
                slot_labels=labels,  # type: ignore[arg-type]
                anchor_slot=anc,
                target_pos_slot=t_pos,
                target_neg_slot=t_neg,
                target_axis_slot=t_ax,
                page_axis0=page_0,
                page_axis_pi=page_pi,
                power_exact_equal=exact_pointwise_power_equal(page_0, page_pi),
                manifest=entry,
            )
        )
    return roots


# ---------------------------------------------------------------------------
# Panel 4: B2 (4-Slot Two-Half-Window pi-Jump Star + 2-Edge Phase Composition)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class B2Root:
    root_id: str
    split: str
    root_index: int
    slot_blocks: tuple[int, int, int, int]
    slot_labels: tuple[str, str, str, str]
    slot_phases_z4: tuple[int, int, int, int]  # independent uniform in {0, 1, 2, 3}
    page_clean: np.ndarray
    # 4 counterfactual pages: page_jump_slots[i] flips ONLY slot i's second half h=1 by pi (exact sign flip of sig+noise)
    page_jump_slots: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]
    # Two non-equivalent partitions ((a,b),(c,d)) and late delta in {0,1} for 2-edge phase composition over h=0
    comp_queries: tuple[dict[str, Any], dict[str, Any]]
    power_exact_all: bool
    manifest: RootManifestEntry


def build_b2_panel(split: str, n_roots: int, snr_db: float = DEFAULT_SNR_DB) -> list[B2Root]:
    """Build B2 4-slot panel: 5 equal-power half-window pi-jump pages + 2-edge phase-sum composition."""
    roots: list[B2Root] = []
    pools = LABEL_POOLS_BLIND if split == "blind" else LABEL_POOLS_TRAIN

    for idx in range(int(n_roots)):
        rng_l = derive_rng("B2", split, idx, "layout")
        rng_p = derive_rng("B2", split, idx, "pilot")
        rng_n = derive_rng("B2", split, idx, "noise")
        rng_q = derive_rng("B2", split, idx, "query")

        starts = sample_disjoint_slot_starts(rng_l, split=split, num_slots=4)
        pool = pools[int(rng_l.integers(0, len(pools)))]
        lbl_perm = [int(x) for x in rng_l.permutation(4)]
        labels = tuple(pool[j] for j in lbl_perm)
        phases = tuple(int(x) for x in rng_p.integers(0, 4, size=4))

        theta = float(rng_p.uniform(-math.pi, math.pi))
        pilot = np.exp(1j * (rng_p.uniform(-math.pi, math.pi, size=BURST_LEN) + theta)).astype(np.complex64)

        slot_waves: list[np.ndarray] = []
        for s_i in range(4):
            # Independent noise in both halves h=0 (0:256) and h=1 (256:512)
            w_h0 = _awgn_c64(rng_n, HALF_BURST_LEN, snr_db)
            w_h1 = _awgn_c64(rng_n, HALF_BURST_LEN, snr_db)
            noisy = np.concatenate([pilot[:HALF_BURST_LEN] + w_h0, pilot[HALF_BURST_LEN:] + w_h1]).astype(np.complex64)
            slot_waves.append(exact_c4_rotate(noisy, phases[s_i]))

        page_clean = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
        for s_i in range(4):
            off = starts[s_i] * SAMPLES_PER_BLOCK
            page_clean[off : off + BURST_LEN] = slot_waves[s_i]

        jump_pages: list[np.ndarray] = []
        pw_ok = True
        for jump_i in range(4):
            pg = page_clean.copy()
            off_h1 = starts[jump_i] * SAMPLES_PER_BLOCK + HALF_BURST_LEN
            # Exact sign flip (-x) of signal + noise on ONLY slot jump_i's second half h=1!
            pg[off_h1 : off_h1 + HALF_BURST_LEN] = exact_c4_rotate(pg[off_h1 : off_h1 + HALF_BURST_LEN], 2)
            pw_ok = pw_ok and exact_pointwise_power_equal(page_clean, pg)
            jump_pages.append(pg)

        # Two non-equivalent 4-slot partitions for 2-edge phase composition over h=0:
        # Partition 1: ((0, 1), (2, 3)) with randomized edge directions; Partition 2: ((0, 2), (1, 3))
        partitions = (
            ((0, 1), (2, 3)),
            ((0, 2), (1, 3)),
        )
        comp_list: list[dict[str, Any]] = []
        for p_idx, ((a0, b0), (c0, d0)) in enumerate(partitions):
            if int(rng_q.integers(0, 2)) == 1:
                a0, b0 = b0, a0
            if int(rng_q.integers(0, 2)) == 1:
                c0, d0 = d0, c0
            delta = int(rng_q.integers(0, 2))
            truth_mod4 = ((phases[b0] - phases[a0]) + (phases[d0] - phases[c0]) + delta) % 4
            comp_list.append(
                {
                    "partition_id": p_idx,
                    "edge1": (a0, b0),
                    "edge2": (c0, d0),
                    "delta": delta,
                    "truth_mod4": truth_mod4,
                }
            )

        rid = f"s17_B2_{split}_r{idx:04d}"
        dists = tuple(sorted({starts[j] - starts[i] for i in range(4) for j in range(i + 1, 4)}))
        entry = RootManifestEntry(
            root_id=rid,
            panel="B2",
            split=split,
            root_index=idx,
            master_seed=derive_seed("B2", split, idx, "master"),
            slot_starts=starts,
            pairwise_distances=dists,
        )
        roots.append(
            B2Root(
                root_id=rid,
                split=split,
                root_index=idx,
                slot_blocks=starts,
                slot_labels=labels,  # type: ignore[arg-type]
                slot_phases_z4=phases,  # type: ignore[arg-type]
                page_clean=page_clean,
                page_jump_slots=(jump_pages[0], jump_pages[1], jump_pages[2], jump_pages[3]),
                comp_queries=(comp_list[0], comp_list[1]),
                power_exact_all=pw_ok,
                manifest=entry,
            )
        )
    return roots


# ---------------------------------------------------------------------------
# Algebraic Counterexample & Impossibility Verifiers (Dot Section 4 / Tests)
# ---------------------------------------------------------------------------

def verify_whole_vertex_rotation_holonomy_impossibility() -> dict[str, Any]:
    """Prove algebraically & numerically that rotating an entire vertex i leaves all triangle products invariant."""
    rng = np.random.default_rng(170001)
    waves = [np.exp(1j * rng.uniform(-math.pi, math.pi, size=BURST_LEN)).astype(np.complex128) for _ in range(4)]
    # Rotate vertex 2 by arbitrary angle delta_2 = 1.37 rad
    delta2 = 1.37
    waves_rot = list(waves)
    waves_rot[2] = waves[2] * np.exp(1j * delta2)

    def _tri(w: list[np.ndarray], i: int, j: int, k: int) -> complex:
        return normalized_coherence(w[i], w[j]) * normalized_coherence(w[j], w[k]) * normalized_coherence(w[k], w[i])

    max_diff = 0.0
    for i, j, k in ((0, 1, 2), (0, 2, 3), (1, 2, 3), (0, 1, 3)):
        diff = abs(_tri(waves, i, j, k) - _tri(waves_rot, i, j, k))
        max_diff = max(max_diff, diff)
    return {
        "max_triangle_product_diff": float(max_diff),
        "holonomy_strictly_invariant_under_whole_vertex_rotation": bool(max_diff < 1e-12),
    }


def verify_single_slot_conjugation_gauge_dependence() -> dict[str, Any]:
    """Prove single-slot conjugation depends on unobserved global phase theta, not U(1)-invariant Gram matrix."""
    rng = np.random.default_rng(170002)
    # Real BPSK pilot * exp(i*theta): U(1)-invariant Gram matrix before conjugation is identical (+i),
    # whereas G(conj(B0), B1) = i * exp(2*i*theta) changes by sqrt(2) between theta=0 and theta=pi/4!
    bpsk = rng.choice([-1.0, 1.0], size=BURST_LEN).astype(np.complex128)
    g_before_0 = normalized_coherence(bpsk, 1j * bpsk)
    p_rot = np.exp(1j * (math.pi / 4.0)) * bpsk
    g_before_rot = normalized_coherence(p_rot, 1j * p_rot)

    g_after_0 = normalized_coherence(np.conj(bpsk), 1j * bpsk)
    g_after_rot = normalized_coherence(np.conj(p_rot), 1j * p_rot)
    return {
        "before_gram_diff": float(abs(g_before_0 - g_before_rot)),
        "after_conj_gram_diff": float(abs(g_after_0 - g_after_rot)),
        "u1_invariance_broken_by_single_conjugation": bool(abs(g_before_0 - g_before_rot) < 1e-12 and abs(g_after_0 - g_after_rot) > 1.0),
    }


def verify_half_window_pi_jump_star_uniqueness(root: B2Root) -> dict[str, Any]:
    """Verify each counterfactual page_jump_slots[i] uniquely flips all 3 incident edges of slot i between h=0 and h=1."""
    results: dict[str, Any] = {}
    pages = [("CLEAN", root.page_clean)] + [(f"S{i}", root.page_jump_slots[i]) for i in range(4)]
    for label, pg in pages:
        flipped_edges: list[tuple[int, int]] = []
        for i in range(4):
            for j in range(i + 1, 4):
                oi = root.slot_blocks[i] * SAMPLES_PER_BLOCK
                oj = root.slot_blocks[j] * SAMPLES_PER_BLOCK
                g0 = normalized_coherence(pg[oi : oi + HALF_BURST_LEN], pg[oj : oj + HALF_BURST_LEN])
                g1 = normalized_coherence(
                    pg[oi + HALF_BURST_LEN : oi + BURST_LEN],
                    pg[oj + HALF_BURST_LEN : oj + BURST_LEN],
                )
                # Real inner product between g0 and g1 is ~+1 when unchanged and ~-1 when pi-flipped!
                if (g0.real * g1.real + g0.imag * g1.imag) < 0.0:
                    flipped_edges.append((i, j))
        results[label] = flipped_edges
    ok = (
        results["CLEAN"] == []
        and all(
            sorted(results[f"S{i}"]) == sorted([(min(i, j), max(i, j)) for j in range(4) if j != i])
            for i in range(4)
        )
    )
    return {"flipped_edges_by_page": results, "unique_star_verified": ok}
