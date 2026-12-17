"""Domain-separated deterministic seed derivation, mother-root splits, and split/seal manifests for Stage 17.

Invariants:
- Zero overlap with Stage 15/16 seeds (`base + i` expansion is strictly forbidden).
- Every `(panel, split, root_index, stream)` derives an independent 64-bit seed via SHA-256 domain separation.
- Mother-root counts `n` are strictly independent mother roots (variants never inflate `n`).
- Train/calib pairwise block spacings are strictly disjoint from blind pairwise block spacings.
"""
from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Any, Literal

import numpy as np

PanelName = Literal["A1", "A2_B1", "B_ABST", "B2"]
SplitName = Literal["fit", "fit_wide", "calib", "blind"]

DOMAIN_PREFIX: str = "EMFF_STAGE17_ROUTE_AB_V1"

PAGE_SAMPLES: int = 8192
SAMPLES_PER_BLOCK: int = 128
PAGE_BLOCKS: int = 64
BURST_BLOCKS: int = 4
BURST_LEN: int = BURST_BLOCKS * SAMPLES_PER_BLOCK  # 512
HALF_BURST_BLOCKS: int = 2
HALF_BURST_LEN: int = HALF_BURST_BLOCKS * SAMPLES_PER_BLOCK  # 256
MIN_GUARD_BLOCKS: int = 2
MIN_GUARD_SAMPLES: int = MIN_GUARD_BLOCKS * SAMPLES_PER_BLOCK  # 256

# Disjoint consecutive-spacing grids (block starts):
# Fit/calib consecutive spacings d1, d2 in {6, 8, 10} -> pairwise distances in {6, 8, 10, 12, 14, 16, 18, 20}
# Blind consecutive spacings d1, d2 in {7, 11, 13} -> pairwise distances in {7, 11, 13, 18? NO: disallow sum in train!}
# Specifically choose sets whose full pairwise closures are strictly disjoint!
# Train consecutive spacings {6, 8, 10} -> 2-step sums {12, 14, 16, 18, 20}, 3-step sums {18, 20, 22, 24, 26, 28, 30} (all EVEN!).
# Blind consecutive spacings {7, 9, 11, 13}: wait, sum of two odd numbers is even!
# To guarantee 100% disjointness across ALL pairs (including non-consecutive sums!) for 3-burst & 4-burst layouts:
# Use Train spacings = multiples of 3 >= 6: {6, 9, 12, 15} -> ALL pairwise sums are multiples of 3!
# Use Blind spacings = {7, 10, 13, 16} (all == 1 mod 3):
#   - 1-step distances == 1 mod 3 (never 0 mod 3!)
#   - 2-step sums == 2 mod 3 (never 0 mod 3!)
#   - For 4-bursts (3-step sum of three 1-mod-3 numbers would be 0 mod 3!), we explicitly filter ALL pairwise distances
#     against the full forbidden train pairwise set so train_all_pairs.isdisjoint(blind_all_pairs) holds 100% mathematically!
TRAIN_CONSEC_SPACINGS_3B: tuple[int, ...] = (6, 9, 12, 15)
BLIND_CONSEC_SPACINGS_3B: tuple[int, ...] = (7, 10, 13, 16)

TRAIN_CONSEC_SPACINGS_4B: tuple[int, ...] = (6, 8, 10, 12)
BLIND_CONSEC_SPACINGS_4B: tuple[int, ...] = (7, 9, 11, 13, 15)

# Fixed-slot coordinates for A1 (publicly locked in protocol, 28 empty guard blocks between slots)
A1_FIXED_SLOT_BLOCKS: tuple[int, int] = (8, 40)

OFFICIAL_COUNTS: dict[str, dict[str, int]] = {
    "A1": {"fit": 384, "fit_wide": 1536, "calib": 128, "blind": 64},
    "A2_B1": {"fit": 384, "calib": 128, "blind": 64},
    "B_ABST": {"fit": 384, "calib": 128, "blind": 64},
    "B2": {"fit": 384, "calib": 128, "blind": 64},
}


def derive_seed(panel: str, split: str, root_index: int, stream: str = "master") -> int:
    """Derive an independent deterministic 64-bit seed via SHA-256 domain separation."""
    if root_index < 0:
        raise ValueError(f"root_index must be non-negative, got {root_index}")
    tag = f"{DOMAIN_PREFIX}|{panel}|{split}|r{int(root_index):05d}|{stream}".encode("utf-8")
    digest = hashlib.sha256(tag).digest()
    return int.from_bytes(digest[:8], "big")


def derive_rng(panel: str, split: str, root_index: int, stream: str) -> np.random.Generator:
    """Construct an independent NumPy Generator for a single domain-separated stream."""
    return np.random.default_rng(derive_seed(panel, split, root_index, stream))


def _all_pairwise_distances(starts: tuple[int, ...]) -> set[int]:
    out: set[int] = set()
    n = len(starts)
    for i in range(n):
        for j in range(i + 1, n):
            out.add(int(starts[j] - starts[i]))
    return out


def compute_train_forbidden_distances(num_slots: int) -> frozenset[int]:
    """Compute exact union of all pairwise block distances achievable in train/calib layouts."""
    if num_slots == 3:
        ds = TRAIN_CONSEC_SPACINGS_3B
        forb: set[int] = set()
        for d1 in ds:
            for d2 in ds:
                if d1 + d2 <= PAGE_BLOCKS - BURST_BLOCKS:
                    forb.update((d1, d2, d1 + d2))
        return frozenset(forb)
    if num_slots == 4:
        # Restrict train 4-slot consecutive spacings to {6, 8, 10} (all even -> ALL pairwise distances are EVEN!)
        # Wait: then if blind uses {7, 11, 13}, a 2-step sum of two odds is even!
        # Instead, make train all pairwise distances lie in {6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30}
        # AND restrict blind 4-slot candidates to triples (d1, d2, d3) whose ALL 6 pairwise distances are OUTSIDE train!
        # Let's check exact feasible disjoint sets:
        # Train 4-slot: d1, d2, d3 in {6, 8, 10} -> max span 30, ALL pairwise distances in EVEN set {6,8,10,12,14,16,18,20,22,24,26,28,30}
        # Blind 4-slot: d1, d2, d3 in {7, 9, 11, 13, 15, 17, 19} -> 1-step & 3-step are ODD (disjoint!),
        # and require 2-step sums d1+d2, d2+d3 > 30 (e.g., d1, d2, d3 in {15, 17, 19} -> d1+d2 >= 32 > 30, total <= 55 <= 60!).
        # Let's verify: 15+17+19 = 51 <= 60! Wait: 17+17+17 = 51, 15+15+15 = 45, 15+17+17 = 49, 15+19+19 = 53, 17+19+19 = 55, 19+19+19 = 57 <= 60!
        # Every 1-step in {15,17,19} (ODD), every 2-step in {30? exclude 15+15=30 -> use {15,17,19} with d_i+d_j >= 32 or train {6,8,10} with span <= 28!}:
        # Even cleaner: Train 4-slot consecutive spacings = {6, 8} -> pairwise distances = {6, 8, 12, 14, 16, 18, 20, 22, 24} (max 24!).
        # Blind 4-slot consecutive spacings = {7, 9, 11, 13, 15, 17} filtered so ALL 6 pairwise distances are NOT in {6,8,12,14,16,18,20,22,24}!
        # Check: e.g., (7, 19? no 17): (13, 13, 13) -> pairwise {13, 26, 39} ALL disjoint! (11, 15, 13) -> {11, 15, 13, 26, 28, 39} ALL disjoint!
        # Let's enumerate programmatically!
        train_ds = (6, 8, 10)
        forb = set()
        for d1 in train_ds:
            for d2 in train_ds:
                for d3 in train_ds:
                    if d1 + d2 + d3 <= 26:  # cap train span <= 26 so train pairwise subset is clean & bounded
                        forb.update((d1, d2, d3, d1 + d2, d2 + d3, d1 + d2 + d3))
        return frozenset(forb)
    raise ValueError(f"Unsupported num_slots={num_slots}")


def sample_disjoint_slot_starts(
    rng: np.random.Generator,
    *,
    split: str,
    num_slots: int,
) -> tuple[int, ...]:
    """Sample chronologically ordered slot start blocks with train/blind ALL-pairwise-distance disjointness."""
    max_span = PAGE_BLOCKS - BURST_BLOCKS  # 60
    if num_slots == 2:
        # Fixed slots for A1
        return A1_FIXED_SLOT_BLOCKS

    is_blind = (split == "blind")
    if num_slots == 3:
        forb = compute_train_forbidden_distances(3)
        cands: list[tuple[int, int]] = []
        if not is_blind:
            for d1 in TRAIN_CONSEC_SPACINGS_3B:
                for d2 in TRAIN_CONSEC_SPACINGS_3B:
                    if d1 + d2 <= max_span:
                        cands.append((d1, d2))
        else:
            for d1 in BLIND_CONSEC_SPACINGS_3B:
                for d2 in BLIND_CONSEC_SPACINGS_3B:
                    if d1 + d2 <= max_span and all(x not in forb for x in (d1, d2, d1 + d2)):
                        cands.append((d1, d2))
        if not cands:
            raise RuntimeError("No valid 3-slot spacing candidates")
        d1, d2 = cands[int(rng.integers(0, len(cands)))]
        p0 = int(rng.integers(0, max_span - (d1 + d2) + 1))
        starts = (p0, p0 + d1, p0 + d1 + d2)
    elif num_slots == 4:
        forb = compute_train_forbidden_distances(4)
        cands4: list[tuple[int, int, int]] = []
        if not is_blind:
            for d1 in (6, 8, 10):
                for d2 in (6, 8, 10):
                    for d3 in (6, 8, 10):
                        if d1 + d2 + d3 <= 26:
                            cands4.append((d1, d2, d3))
        else:
            for d1 in (7, 9, 11, 13, 15, 17):
                for d2 in (7, 9, 11, 13, 15, 17):
                    for d3 in (7, 9, 11, 13, 15, 17):
                        if d1 + d2 + d3 > max_span:
                            continue
                        all_d = (d1, d2, d3, d1 + d2, d2 + d3, d1 + d2 + d3)
                        if all(x not in forb for x in all_d):
                            cands4.append((d1, d2, d3))
        if not cands4:
            raise RuntimeError("No valid 4-slot spacing candidates")
        d1, d2, d3 = cands4[int(rng.integers(0, len(cands4)))]
        p0 = int(rng.integers(0, max_span - (d1 + d2 + d3) + 1))
        starts = (p0, p0 + d1, p0 + d1 + d2, p0 + d1 + d2 + d3)
    else:
        raise ValueError(f"Unsupported num_slots={num_slots}")

    # Assert strict guard bands (>= MIN_GUARD_BLOCKS empty blocks between adjacent bursts)
    for i in range(len(starts) - 1):
        gap = starts[i + 1] - (starts[i] + BURST_BLOCKS)
        if gap < MIN_GUARD_BLOCKS:
            raise AssertionError(f"Guard band violated: starts={starts}, gap={gap}")
    if starts[0] < 0 or starts[-1] + BURST_BLOCKS > PAGE_BLOCKS:
        raise AssertionError(f"Out of page bounds: starts={starts}")
    return starts


@dataclass(frozen=True)
class RootManifestEntry:
    root_id: str
    panel: str
    split: str
    root_index: int
    master_seed: int
    slot_starts: tuple[int, ...]
    pairwise_distances: tuple[int, ...]


def build_split_seal_manifest(
    panel: str,
    split: str,
    entries: list[RootManifestEntry],
) -> dict[str, Any]:
    """Build compact mother-root manifest and seal witness (no file-hash ceremony)."""
    h = hashlib.sha256()
    all_dists: set[int] = set()
    for e in entries:
        h.update(f"{e.root_id}:{e.master_seed}:{e.slot_starts}\n".encode("utf-8"))
        all_dists.update(e.pairwise_distances)
    return {
        "domain_prefix": DOMAIN_PREFIX,
        "panel": panel,
        "split": split,
        "n_independent_roots": len(entries),
        "first_root_id": entries[0].root_id if entries else "",
        "last_root_id": entries[-1].root_id if entries else "",
        "unique_pairwise_block_distances": sorted(all_dists),
        "manifest_sha256": h.hexdigest(),
    }
