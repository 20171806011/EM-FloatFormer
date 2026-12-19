"""Qwen3.5-4B Track 1A 2-Hop Addressing Mechanistic Interpretability & Causal Circuit Probing Suite.

Designed for the hybrid 32-layer Qwen3.5-4B architecture (24 GatedDeltaNet layers +
8 Full-Attention layers at indices {3, 7, 11, 15, 19, 23, 27, 31}, 3:1 interleave,
partial_rotary_factor=0.25, mamba_ssm_dtype="float32").

Modules:
  (a) GradientEnergyProfiler: Per-layer L0..L31 gradient energy & L7/L31 RMS ratio
      profiler separating GDN vs Full-Attention layers (supports live PyTorch
      models AND read-only sparse/full JSON training receipts without fabricating
      missing layers).
  (b) AttentionHeadAttribution: Per-(layer, head) hop-1 (a) vs hop-2 (b) retrieval
      attribution over Full-Attention layers combining attention mass, gradient-
      weighted (attn * grad) causal attribution, head role classification, Gini
      concentration, and optional head-ablation logit drop.
  (c) CausalActivationPatcher: Interchange intervention (patching pos_a / pos_b /
      pos_a+pos_b residual streams from counterfactual T1 / T2 / T1&T2 views into
      CLEAN views via PyTorch forward hooks). Tracks targeted flip-to-donor rate,
      flip-away-from-clean rate, factored partial-composition target consistency
      on T1&T2 (separating factored vs entangled circuits), exact a->b->s->r->L
      chain consistency, normalized indirect effect (logit-diff recovery), exact
      Clopper-Pearson bounds, and exact McNemar counts.
  (d) GDNStateRankProbe: FP64 SVD spectral probe of GDN recurrent state matrices
      S_t (Roy-Vetterli Shannon eRank, stable rank, participation ratio, energy
      ranks 90/95/99, spectral decay slope, finite-safe condition number), temporal
      trajectories across prompt spans, and cross-view perturbation rank / subspace
      orthogonality (delta S_T1 vs delta S_T2).
  (e) HybridQwen35MockModel & CLI (`--mock`, `--receipt-json`): Deterministic, fast
      single-thread CPU surrogate with grounded, memorizer, and suffix-shortcut
      regimes verifying end-to-end probe sensitivity and fail-closed controls.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, field
import hashlib
import json
import math
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from . import (
    CF_DONOR_VIEWS,
    CF_VIEWS,
    CIRCUIT_PROBE_SCHEMA_VERSION,
    CIRCUIT_PROBE_SPEC_ID,
    OPTION_LETTERS,
    QWEN35_4B_FULL_ATTN_LAYER_SET,
    QWEN35_4B_FULL_ATTN_LAYERS,
    QWEN35_4B_GDN_LAYERS,
    QWEN35_4B_MAMBA_SSM_DTYPE,
    QWEN35_4B_NUM_LAYERS,
    QWEN35_4B_PARTIAL_ROTARY_FACTOR,
    TWO_HOP_VARS,
)

EPS: float = 1e-12
LAYER_TYPE_FA: str = "full_attn"
LAYER_TYPE_GDN: str = "gdn"
NON_TARGET_CORRUPT_ALERT_THRESH: float = 0.15


# ---------------------------------------------------------------------------
# Numeric Safety, Canonical Naming & Exact Discrete Statistics (SciPy-free)
# ---------------------------------------------------------------------------

def canonicalize_cf_view(view_name: str) -> str:
    """Normalize counterfactual view tag (`T12` -> `T1&T2`)."""
    norm = str(view_name).strip().upper()
    if norm == "T12":
        return "T1&T2"
    if norm in CF_VIEWS:
        return norm
    raise ValueError(f"Unsupported counterfactual view {view_name!r}; expected one of {CF_VIEWS} (or alias 'T12')")


def layer_type_of(layer_idx: int, full_attn_layers: frozenset[int] = QWEN35_4B_FULL_ATTN_LAYER_SET) -> str:
    return LAYER_TYPE_FA if int(layer_idx) in full_attn_layers else LAYER_TYPE_GDN


def ensure_finite_float(value: float, label: str = "value") -> float:
    fval = float(value)
    if not math.isfinite(fval):
        raise ValueError(f"Non-finite float detected for {label}: {value!r}")
    return fval


def assert_finite_json(obj: Any, path: str = "$") -> None:
    """Recursively verify that a JSON-like structure contains zero NaN/Inf floats."""
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite JSON value at {path}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_finite_json(v, f"{path}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_finite_json(v, f"{path}[{i}]")
        return
    raise TypeError(f"Unsupported JSON type at {path}: {type(obj).__name__}")


def write_finite_json_lf(path: Path, payload: Mapping[str, Any]) -> None:
    assert_finite_json(payload)
    rendered = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(rendered.encode("utf-8"))


def _log_binom_pmf(n: int, k: int, p: float) -> float:
    if k < 0 or k > n:
        return -math.inf
    if p <= 0.0:
        return 0.0 if k == 0 else -math.inf
    if p >= 1.0:
        return 0.0 if k == n else -math.inf
    return (
        math.lgamma(n + 1)
        - math.lgamma(k + 1)
        - math.lgamma(n - k + 1)
        + k * math.log(p)
        + (n - k) * math.log(1.0 - p)
    )


def _binom_cdf(n: int, k: int, p: float) -> float:
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    if p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 0.0
    total = sum(math.exp(_log_binom_pmf(n, i, p)) for i in range(0, k + 1))
    return min(1.0, max(0.0, total))


def _binom_sf(n: int, k: int, p: float) -> float:
    """Upper tail P(X >= k) for X ~ Bin(n, p)."""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    if p <= 0.0:
        return 0.0
    if p >= 1.0:
        return 1.0
    total = sum(math.exp(_log_binom_pmf(n, i, p)) for i in range(k, n + 1))
    return min(1.0, max(0.0, total))


def clopper_pearson_one_sided_bounds(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact 1-sided Clopper-Pearson (lower, upper) bounds at significance level alpha."""
    if n < 0 or k < 0 or k > n:
        raise ValueError(f"Invalid binomial counts k={k}, n={n}")
    if not (0.0 < alpha < 1.0):
        raise ValueError(f"alpha must be in (0, 1), got {alpha}")
    if n == 0:
        return 0.0, 1.0

    # Exact lower bound: P(Bin(n, p_lo) >= k) = alpha
    if k == 0:
        p_lo = 0.0
    elif k == n:
        p_lo = alpha ** (1.0 / n)
    else:
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if _binom_sf(n, k, mid) < alpha:
                lo = mid
            else:
                hi = mid
        p_lo = 0.5 * (lo + hi)

    # Exact upper bound: P(Bin(n, p_hi) <= k) = alpha
    if k == n:
        p_hi = 1.0
    elif k == 0:
        p_hi = 1.0 - (alpha ** (1.0 / n))
    else:
        lo, hi = 0.0, 1.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if _binom_cdf(n, k, mid) > alpha:
                lo = mid
            else:
                hi = mid
        p_hi = 0.5 * (lo + hi)

    return ensure_finite_float(p_lo, "cp_lo"), ensure_finite_float(p_hi, "cp_hi")


def clopper_pearson_two_sided(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    return clopper_pearson_one_sided_bounds(k, n, alpha=0.5 * alpha)


def exact_mcnemar_test(n_pos: int, n_neg: int) -> dict[str, Any]:
    """Exact binomial McNemar p-values (1-sided greater + 2-sided) for discordant pairs."""
    if n_pos < 0 or n_neg < 0:
        raise ValueError(f"Discordant counts must be non-negative: ({n_pos}, {n_neg})")
    total = n_pos + n_neg
    if total == 0:
        return {
            "n_pos": 0,
            "n_neg": 0,
            "n_discordant": 0,
            "p_one_sided_greater": 1.0,
            "p_two_sided": 1.0,
        }
    p_one = _binom_sf(total, n_pos, 0.5)
    p_two = min(1.0, 2.0 * min(_binom_sf(total, n_pos, 0.5), _binom_cdf(total, n_pos, 0.5)))
    return {
        "n_pos": int(n_pos),
        "n_neg": int(n_neg),
        "n_discordant": int(total),
        "p_one_sided_greater": ensure_finite_float(p_one, "mcnemar_p_one"),
        "p_two_sided": ensure_finite_float(p_two, "mcnemar_p_two"),
    }


def gini_coefficient(values: Sequence[float]) -> float:
    arr = np.asarray(values, dtype=np.float64)
    if arr.size == 0:
        return 0.0
    if np.any(~np.isfinite(arr)):
        raise ValueError("Non-finite input to gini_coefficient")
    arr = np.maximum(arr, 0.0)
    total = float(arr.sum())
    if total <= EPS:
        return 0.0
    sorted_vals = np.sort(arr)
    n = sorted_vals.size
    idx = np.arange(1, n + 1, dtype=np.float64)
    g = float((2.0 * np.sum(idx * sorted_vals)) / (n * total) - (n + 1.0) / n)
    return ensure_finite_float(max(0.0, min(1.0, g)), "gini")


def _safe_ratio(num: float, den: float) -> float | None:
    if not (math.isfinite(num) and math.isfinite(den)):
        return None
    if abs(den) <= EPS:
        return None
    return ensure_finite_float(num / den, "ratio")


def _safe_mean(values: Sequence[float]) -> float:
    if not values:
        return 0.0
    arr = np.asarray(values, dtype=np.float64)
    if not np.all(np.isfinite(arr)):
        raise ValueError("Non-finite values in _safe_mean")
    return ensure_finite_float(float(arr.mean()), "mean")


# ---------------------------------------------------------------------------
# Track 1A 2-Hop Addressing Domain Algebra & Counterfactual Quad Generator
# ---------------------------------------------------------------------------

def solve_two_hop_vars(
    phases: Sequence[int],
    e1: tuple[int, int],
    e2: tuple[int, int],
    delta: int,
    option_map: Sequence[str],
) -> dict[str, Any]:
    """Exact Z4^4 2-hop Track 1A oracle matching Stage 20 / Stage 22A semantics."""
    if len(phases) != 4:
        raise ValueError(f"Expected 4 slot phases, got {len(phases)}")
    if len(option_map) != 4 or set(option_map) != set(OPTION_LETTERS):
        raise ValueError(f"option_map must be a permutation of {OPTION_LETTERS}, got {option_map!r}")
    a = (int(phases[e1[1]]) - int(phases[e1[0]])) % 4
    b = (int(phases[e2[1]]) - int(phases[e2[0]])) % 4
    s = (a + b) % 4
    r = (s + int(delta)) % 4
    ltr = str(option_map[r])
    return {"a": a, "b": b, "s": s, "r": r, "L": ltr, "L_idx": OPTION_LETTERS.index(ltr)}


@dataclass(frozen=True)
class TwoHopSpanMap:
    """Explicit non-overlapping token positions / spans for probing."""

    seq_len: int = 24
    prefix_sink_span: tuple[int, ...] = (0, 1)
    slot_span: tuple[int, ...] = (2, 3, 4, 5)
    hop1_evidence_span: tuple[int, ...] = (6, 7, 8, 9)
    hop2_evidence_span: tuple[int, ...] = (10, 11, 12, 13)
    delta_pos: int = 14
    option_map_span: tuple[int, ...] = (15, 16, 17, 18)
    pos_a: int = 19
    pos_b: int = 20
    pos_s: int = 21
    pos_r: int = 22
    pos_L: int = 23

    @property
    def distractor_span(self) -> tuple[int, ...]:
        return self.slot_span + (self.delta_pos,) + self.option_map_span

    def var_position(self, var_name: str) -> int:
        mapping = {
            "a": self.pos_a,
            "b": self.pos_b,
            "s": self.pos_s,
            "r": self.pos_r,
            "L": self.pos_L,
        }
        if var_name not in mapping:
            raise ValueError(f"Unknown variable {var_name!r}")
        return mapping[var_name]

    def validate(self) -> None:
        all_pos = (
            list(self.prefix_sink_span)
            + list(self.slot_span)
            + list(self.hop1_evidence_span)
            + list(self.hop2_evidence_span)
            + [self.delta_pos]
            + list(self.option_map_span)
            + [self.pos_a, self.pos_b, self.pos_s, self.pos_r, self.pos_L]
        )
        if any(p < 0 or p >= self.seq_len for p in all_pos):
            raise ValueError(f"Span position out of bounds [0, {self.seq_len})")
        if len(all_pos) != len(set(all_pos)):
            raise ValueError("TwoHopSpanMap spans overlap; spans must be disjoint")


@dataclass(frozen=True)
class TwoHopViewSample:
    """Single canonical view (CLEAN, T1, T2, or T1&T2) of a 2-hop root."""

    root_id: str
    view_op: str
    structural_class: str
    phases: tuple[int, int, int, int]
    e1: tuple[int, int]
    e2: tuple[int, int]
    delta: int
    option_map: tuple[str, str, str, str]
    truth: dict[str, Any]
    t1_step: int
    t2_step: int
    is_b_eq_2: bool


@dataclass(frozen=True)
class TwoHopCounterfactualQuad:
    """Matched CLEAN / T1 / T2 / T1&T2 counterfactual family sharing one root."""

    root_id: str
    structural_class: str
    views: dict[str, TwoHopViewSample]

    def get(self, view_op: str) -> TwoHopViewSample:
        return self.views[canonicalize_cf_view(view_op)]


def build_two_hop_counterfactual_quads(
    n_roots: int = 16,
    *,
    seed: int = 22100,
    ensure_b_eq_2_coverage: bool = True,
) -> list[TwoHopCounterfactualQuad]:
    """Generate deterministic C4-balanced CLEAN/T1/T2/T1&T2 2-hop counterfactual quads.

    Follows exact Stage 22A Track 1A Stack v2 decoupled-slot rotation rules:
      - T1 changes edge e1 phase difference (a) while holding edge e2 (b) invariant.
      - T2 changes edge e2 phase difference (b) while holding edge e1 (a) invariant.
      - T1&T2 changes BOTH a and b simultaneously (tracking s cancellation honestly).
    Balances `four_distinct` and `shared_node` topologies and randomizes option_map.
    """
    if n_roots <= 0:
        raise ValueError(f"n_roots must be > 0, got {n_roots}")
    rng = np.random.Generator(np.random.PCG64(int(seed)))
    quads: list[TwoHopCounterfactualQuad] = []

    for idx in range(n_roots):
        perm = [int(x) for x in rng.permutation(4)]
        is_four_distinct = (idx % 2 == 0)
        if is_four_distinct:
            s_class = "four_distinct"
            e1 = (perm[0], perm[1])
            e2 = (perm[2], perm[3])
            t1_slot, t1_sign = perm[1], +1
            t2_slot, t2_sign = perm[3], +1
        else:
            s_class = "shared_node"
            e1 = (perm[0], perm[2])
            e2 = (perm[3], perm[2])
            t1_slot, t1_sign = perm[0], -1
            t2_slot, t2_sign = perm[3], -1

        phases_clean = [int(x) for x in rng.integers(0, 4, size=4)]
        if ensure_b_eq_2_coverage and (idx % 4 == 3):
            b_cur = (phases_clean[e2[1]] - phases_clean[e2[0]]) % 4
            fix_db = (2 - b_cur) % 4
            phases_clean[t2_slot] = (phases_clean[t2_slot] + t2_sign * fix_db) % 4

        delta = int(rng.integers(0, 4))
        om_perm = [OPTION_LETTERS[int(i)] for i in rng.permutation(4)]
        option_map = (om_perm[0], om_perm[1], om_perm[2], om_perm[3])

        t1_step = int(rng.choice([1, 2, 3]))
        t2_step = int(rng.choice([1, 2, 3]))
        root_id = f"probe_r{idx:04d}"
        views: dict[str, TwoHopViewSample] = {}

        for vop in CF_VIEWS:
            ph = list(phases_clean)
            if vop in ("T1", "T1&T2"):
                ph[t1_slot] = (ph[t1_slot] + t1_sign * t1_step) % 4
            if vop in ("T2", "T1&T2"):
                ph[t2_slot] = (ph[t2_slot] + t2_sign * t2_step) % 4
            truth = solve_two_hop_vars(ph, e1, e2, delta, option_map)
            views[vop] = TwoHopViewSample(
                root_id=root_id,
                view_op=vop,
                structural_class=s_class,
                phases=(ph[0], ph[1], ph[2], ph[3]),
                e1=e1,
                e2=e2,
                delta=delta,
                option_map=option_map,
                truth=truth,
                t1_step=(t1_step if vop in ("T1", "T1&T2") else 0),
                t2_step=(t2_step if vop in ("T2", "T1&T2") else 0),
                is_b_eq_2=(int(truth["b"]) == 2),
            )

        # Invariant assertions matching Stage 22A Stack v2 counterfactual contract
        tc = views["CLEAN"].truth
        t1 = views["T1"].truth
        t2 = views["T2"].truth
        t12 = views["T1&T2"].truth
        if not (t1["a"] != tc["a"] and t1["b"] == tc["b"]):
            raise AssertionError(f"T1 invariant violated for {root_id}")
        if not (t2["a"] == tc["a"] and t2["b"] != tc["b"]):
            raise AssertionError(f"T2 invariant violated for {root_id}")
        if not (t12["a"] != tc["a"] and t12["b"] != tc["b"]):
            raise AssertionError(f"T1&T2 invariant violated for {root_id}")

        quads.append(TwoHopCounterfactualQuad(root_id=root_id, structural_class=s_class, views=views))
    return quads


def roots_from_s22a_v2_items(
    items: Sequence[Any],
    *,
    max_roots: int | None = None,
) -> list[TwoHopCounterfactualQuad]:
    """Optional read-only adapter converting Stage 22A Stack v2 `S22AV2SumEvalItem` lists.

    Expects items grouped by `(root_id, comp_name)` containing all 4 views
    `{CLEAN, T1, T2, T12}` with `query.expr_spec` and `query.option_map`.
    """
    grouped: dict[tuple[str, str], dict[str, Any]] = {}
    for it in items:
        key = (str(it.root_id), str(it.comp_name))
        vop = canonicalize_cf_view(str(it.view_op))
        grouped.setdefault(key, {})[vop] = it

    quads: list[TwoHopCounterfactualQuad] = []
    for (rid, cname) in sorted(grouped.keys()):
        vmap = grouped[(rid, cname)]
        if not all(v in vmap for v in CF_VIEWS):
            continue
        views: dict[str, TwoHopViewSample] = {}
        s_class = str(vmap["CLEAN"].query.meta.get("structural_class", "unknown"))
        for vop in CF_VIEWS:
            it = vmap[vop]
            q = it.query
            e1 = (int(q.expr_spec["e1"][0]), int(q.expr_spec["e1"][1]))
            e2 = (int(q.expr_spec["e2"][0]), int(q.expr_spec["e2"][1]))
            delta = int(q.expr_spec["delta"])
            om_dict = {int(val): str(ltr) for ltr, val in q.option_map}
            om_tuple = (om_dict[0], om_dict[1], om_dict[2], om_dict[3])
            tf = q.truth_fields
            truth = {
                "a": int(tf["a"]),
                "b": int(tf["b"]),
                "s": int(tf["s"]),
                "r": int(tf["r"]),
                "L": str(tf["L"]),
                "L_idx": OPTION_LETTERS.index(str(tf["L"])),
            }
            # Slot phases can be reconstructed modulo a global constant since only diffs enter
            ph = [0, 0, 0, 0]
            ph[e1[1]] = truth["a"]
            if e2[0] == e1[1]:
                ph[e2[1]] = (ph[e2[0]] + truth["b"]) % 4
            elif e2[1] == e1[1]:
                ph[e2[0]] = (ph[e2[1]] - truth["b"]) % 4
            else:
                ph[e2[1]] = truth["b"]
            views[vop] = TwoHopViewSample(
                root_id=f"{rid}_{cname}",
                view_op=vop,
                structural_class=s_class,
                phases=(ph[0], ph[1], ph[2], ph[3]),
                e1=e1,
                e2=e2,
                delta=delta,
                option_map=om_tuple,
                truth=truth,
                t1_step=int(it.t_step_1),
                t2_step=int(it.t_step_2),
                is_b_eq_2=(truth["b"] == 2),
            )
        quads.append(TwoHopCounterfactualQuad(root_id=f"{rid}_{cname}", structural_class=s_class, views=views))
        if max_roots is not None and len(quads) >= max_roots:
            break
    return quads


# ---------------------------------------------------------------------------
# (a) Per-Layer L0..L31 Gradient Energy & L7/L31 RMS Ratio Profiler
# ---------------------------------------------------------------------------

def _summarize_layer_gradient_table(
    per_layer_norms_by_step: Mapping[int, Sequence[float]],
    *,
    num_layers: int = QWEN35_4B_NUM_LAYERS,
    full_attn_layers: frozenset[int] = QWEN35_4B_FULL_ATTN_LAYER_SET,
    param_counts: Mapping[int, int] | None = None,
    early_cluster: tuple[int, int] = (3, 15),
    nonfinite_count: int = 0,
    source_label: str = "unknown",
) -> dict[str, Any]:
    """Build exact GDN vs Full-Attention gradient energy & L7/L31 RMS summary."""
    observed = sorted(int(k) for k in per_layer_norms_by_step.keys())
    for lidx in observed:
        if lidx < 0 or lidx >= num_layers:
            raise ValueError(f"Layer index {lidx} out of bounds [0, {num_layers})")
    missing = [i for i in range(num_layers) if i not in set(observed)]
    obs_set = set(observed)

    # Validate finite step norms
    step_lengths = {len(per_layer_norms_by_step[l]) for l in observed}
    if len(step_lengths) > 1:
        raise ValueError(f"Inconsistent step counts across layers: {sorted(step_lengths)}")
    n_steps = next(iter(step_lengths)) if step_lengths else 0
    for lidx in observed:
        for val in per_layer_norms_by_step[lidx]:
            if not math.isfinite(float(val)) or float(val) < 0.0:
                raise ValueError(f"Invalid gradient norm {val!r} at layer {lidx}")

    per_layer: dict[str, dict[str, Any]] = {}
    energy_sum_by_layer: dict[int, float] = {}
    mean_norm_by_layer: dict[int, float] = {}
    temporal_rms_by_layer: dict[int, float] = {}
    param_rms_by_layer: dict[int, float] = {}

    for lidx in observed:
        arr = np.asarray(per_layer_norms_by_step[lidx], dtype=np.float64)
        e_arr = arr ** 2
        e_sum = float(e_arr.sum())
        m_norm = float(arr.mean()) if arr.size > 0 else 0.0
        t_rms = float(math.sqrt(e_arr.mean())) if arr.size > 0 else 0.0
        pc = int(param_counts[lidx]) if (param_counts is not None and lidx in param_counts) else None
        p_rms = (t_rms / math.sqrt(max(1, pc))) if (pc is not None and pc > 0) else None

        energy_sum_by_layer[lidx] = e_sum
        mean_norm_by_layer[lidx] = m_norm
        temporal_rms_by_layer[lidx] = t_rms
        if p_rms is not None:
            param_rms_by_layer[lidx] = p_rms

    total_energy = sum(energy_sum_by_layer.values())
    gdn_obs = [l for l in observed if l not in full_attn_layers]
    fa_obs = [l for l in observed if l in full_attn_layers]
    gdn_energy = sum(energy_sum_by_layer[l] for l in gdn_obs)
    fa_energy = sum(energy_sum_by_layer[l] for l in fa_obs)

    early_lo, early_hi = early_cluster
    early_layers = [l for l in observed if early_lo <= l <= early_hi]
    early_energy = sum(energy_sum_by_layer[l] for l in early_layers)

    # Mean-of-ratios vs ratio-of-sums across steps (Helium-16 A1 reconciliation)
    early_step_ratios: list[float] = []
    gdn_step_ratios: list[float] = []
    fa_step_ratios: list[float] = []
    l7_l31_step_ratios: list[float] = []
    for t in range(n_steps):
        tot_t = sum(float(per_layer_norms_by_step[l][t]) ** 2 for l in observed)
        if tot_t > EPS:
            e_t = sum(float(per_layer_norms_by_step[l][t]) ** 2 for l in early_layers)
            early_step_ratios.append(e_t / tot_t)
            if gdn_obs:
                g_t = sum(float(per_layer_norms_by_step[l][t]) ** 2 for l in gdn_obs)
                gdn_step_ratios.append(g_t / tot_t)
            if fa_obs:
                f_t = sum(float(per_layer_norms_by_step[l][t]) ** 2 for l in fa_obs)
                fa_step_ratios.append(f_t / tot_t)
        if 7 in obs_set and 31 in obs_set:
            n31 = float(per_layer_norms_by_step[31][t])
            if n31 > EPS:
                l7_l31_step_ratios.append(float(per_layer_norms_by_step[7][t]) / n31)

    for lidx in observed:
        ltype = layer_type_of(lidx, full_attn_layers)
        type_total = fa_energy if ltype == LAYER_TYPE_FA else gdn_energy
        pc = int(param_counts[lidx]) if (param_counts is not None and lidx in param_counts) else None
        per_layer[str(lidx)] = {
            "layer_idx": lidx,
            "layer_type": ltype,
            "n_steps": n_steps,
            "param_count": pc,
            "grad_energy_sum": ensure_finite_float(energy_sum_by_layer[lidx], "grad_energy_sum"),
            "grad_norm_mean": ensure_finite_float(mean_norm_by_layer[lidx], "grad_norm_mean"),
            "grad_norm_temporal_rms": ensure_finite_float(temporal_rms_by_layer[lidx], "grad_norm_temporal_rms"),
            "grad_param_rms": (
                ensure_finite_float(param_rms_by_layer[lidx], "grad_param_rms")
                if lidx in param_rms_by_layer
                else None
            ),
            "energy_share_total": _safe_ratio(energy_sum_by_layer[lidx], total_energy),
            "energy_share_within_type": _safe_ratio(energy_sum_by_layer[lidx], type_total),
        }

    # Explicit L7/L31 ratios (never fabricated if either layer unobserved)
    l7_l31_mean_ratio = (
        _safe_ratio(mean_norm_by_layer[7], mean_norm_by_layer[31])
        if (7 in obs_set and 31 in obs_set)
        else None
    )
    l7_l31_rms_ratio = (
        _safe_ratio(temporal_rms_by_layer[7], temporal_rms_by_layer[31])
        if (7 in obs_set and 31 in obs_set)
        else None
    )
    l7_l31_energy_ratio = (
        _safe_ratio(energy_sum_by_layer[7], energy_sum_by_layer[31])
        if (7 in obs_set and 31 in obs_set)
        else None
    )
    l7_l31_param_rms_ratio = (
        _safe_ratio(param_rms_by_layer[7], param_rms_by_layer[31])
        if (7 in param_rms_by_layer and 31 in param_rms_by_layer)
        else None
    )

    gdn_mean_rms = _safe_mean([temporal_rms_by_layer[l] for l in gdn_obs]) if gdn_obs else None
    fa_mean_rms = _safe_mean([temporal_rms_by_layer[l] for l in fa_obs]) if fa_obs else None

    return {
        "source": source_label,
        "num_layers_expected": num_layers,
        "n_steps": n_steps,
        "observed_layers": observed,
        "missing_layers": missing,
        "is_full_32_layer_profile": len(missing) == 0,
        "nonfinite_grad_count": int(nonfinite_count),
        "total_grad_energy": ensure_finite_float(total_energy, "total_grad_energy"),
        "by_layer_type": {
            LAYER_TYPE_GDN: {
                "observed_layers": gdn_obs,
                "observed_count": len(gdn_obs),
                "expected_count": num_layers - len(full_attn_layers),
                "total_energy": (ensure_finite_float(gdn_energy, "gdn_energy") if gdn_obs else None),
                "energy_share_ratio_of_sums": (
                    _safe_ratio(gdn_energy, total_energy) if gdn_obs else None
                ),
                "energy_share_mean_of_ratios": (
                    _safe_mean(gdn_step_ratios) if gdn_step_ratios else None
                ),
                "mean_temporal_rms": gdn_mean_rms,
                "mean_energy_per_layer": (
                    ensure_finite_float(gdn_energy / len(gdn_obs), "gdn_mean_e") if gdn_obs else None
                ),
            },
            LAYER_TYPE_FA: {
                "observed_layers": fa_obs,
                "observed_count": len(fa_obs),
                "expected_count": len(full_attn_layers),
                "total_energy": (ensure_finite_float(fa_energy, "fa_energy") if fa_obs else None),
                "energy_share_ratio_of_sums": (
                    _safe_ratio(fa_energy, total_energy) if fa_obs else None
                ),
                "energy_share_mean_of_ratios": (
                    _safe_mean(fa_step_ratios) if fa_step_ratios else None
                ),
                "mean_temporal_rms": fa_mean_rms,
                "mean_energy_per_layer": (
                    ensure_finite_float(fa_energy / len(fa_obs), "fa_mean_e") if fa_obs else None
                ),
            },
        },
        "gdn_vs_full_attn_energy_ratio": (
            _safe_ratio(gdn_energy, fa_energy) if (gdn_obs and fa_obs) else None
        ),
        "gdn_vs_full_attn_per_layer_energy_ratio": (
            _safe_ratio(gdn_energy / len(gdn_obs), fa_energy / len(fa_obs))
            if (gdn_obs and fa_obs)
            else None
        ),
        "gdn_vs_full_attn_rms_ratio": (
            _safe_ratio(gdn_mean_rms, fa_mean_rms)
            if (gdn_mean_rms is not None and fa_mean_rms is not None)
            else None
        ),
        "early_cluster": {
            "range": [early_lo, early_hi],
            "observed_layers": early_layers,
            "energy_share_ratio_of_sums": _safe_ratio(early_energy, total_energy),
            "energy_share_mean_of_ratios": (
                _safe_mean(early_step_ratios) if early_step_ratios else None
            ),
        },
        "l7_over_l31": {
            "available": (7 in obs_set and 31 in obs_set),
            "mean_norm_ratio": l7_l31_mean_ratio,
            "temporal_rms_ratio": l7_l31_rms_ratio,
            "energy_ratio": l7_l31_energy_ratio,
            "param_rms_ratio": l7_l31_param_rms_ratio,
            "stepwise_ratio_mean": (_safe_mean(l7_l31_step_ratios) if l7_l31_step_ratios else None),
            "exceeds_10x_rms": (
                bool(l7_l31_rms_ratio > 10.0) if l7_l31_rms_ratio is not None else None
            ),
        },
        "per_layer": per_layer,
    }


def profile_model_gradient_energy(
    layer_modules: Sequence[nn.Module],
    *,
    full_attn_layers: frozenset[int] = QWEN35_4B_FULL_ATTN_LAYER_SET,
    param_filter: Callable[[str, nn.Parameter], bool] | None = None,
    source_label: str = "live_model_autograd",
) -> dict[str, Any]:
    """Profile per-layer L0..L31 gradient energy from populated `.grad` tensors.

    Separates GDN vs Full-Attention layers without fabricating zero values for
    frozen/ungrad layers; layers with zero parameters carrying `.grad` are
    reported in `missing_layers`.
    """
    norms: dict[int, list[float]] = {}
    param_counts: dict[int, int] = {}
    nonfinite = 0
    for lidx, mod in enumerate(layer_modules):
        sq_sum = 0.0
        n_elem = 0
        has_grad = False
        for pname, param in mod.named_parameters():
            if param.grad is None:
                continue
            if param_filter is not None and not param_filter(pname, param):
                continue
            has_grad = True
            g = param.grad.detach().to(dtype=torch.float64)
            bad = int((~torch.isfinite(g)).sum().item())
            if bad > 0:
                nonfinite += bad
                raise ValueError(f"Non-finite gradient detected in layer {lidx} param {pname!r} ({bad} elems)")
            sq_sum += float(torch.sum(g * g).item())
            n_elem += int(g.numel())
        if has_grad:
            norms[lidx] = [math.sqrt(sq_sum)]
            param_counts[lidx] = n_elem
    return _summarize_layer_gradient_table(
        norms,
        num_layers=len(layer_modules),
        full_attn_layers=full_attn_layers,
        param_counts=param_counts,
        nonfinite_count=nonfinite,
        source_label=source_label,
    )


def profile_receipt_gradient_energy(
    receipt: Mapping[str, Any],
    *,
    step_window: tuple[int, int] | None = None,
    num_layers: int = QWEN35_4B_NUM_LAYERS,
    full_attn_layers: frozenset[int] = QWEN35_4B_FULL_ATTN_LAYER_SET,
    source_label: str = "training_receipt",
) -> dict[str, Any]:
    """Profile gradient energy from a Stage 22 training receipt (e.g. `a_d0r_receipt.json`).

    Strictly preserves sparsity: if a receipt logs only the 8 Full-Attention layers
    `{3,7,11,15,19,23,27,31}`, GDN layers remain in `missing_layers` and GDN summary
    metrics return `None`.
    """
    history = receipt.get("history")
    if not isinstance(history, list) or not history:
        final_tel = receipt.get("final_step_telemetry")
        if isinstance(final_tel, dict) and isinstance(final_tel.get("grad_norm_by_layer"), dict):
            entries = [final_tel]
        else:
            raise ValueError("Receipt lacks non-empty 'history' or 'final_step_telemetry.grad_norm_by_layer'")
    else:
        entries = history

    lo, hi = step_window if step_window is not None else (-1, 10**9)
    selected: list[Mapping[str, Any]] = []
    for entry in entries:
        if not isinstance(entry, dict):
            continue
        step = int(entry.get("step", -1))
        gmap = entry.get("grad_norm_by_layer")
        if lo <= step <= hi and isinstance(gmap, dict) and gmap:
            selected.append(entry)

    if not selected:
        raise ValueError(f"No history entries with grad_norm_by_layer in step_window={step_window}")

    all_keys = sorted({int(k) for e in selected for k in e["grad_norm_by_layer"].keys()})
    norms_by_layer: dict[int, list[float]] = {k: [] for k in all_keys}
    nonfinite = 0
    for e in selected:
        nonfinite += int(e.get("nonfinite_grad_count", 0))
        gmap = e["grad_norm_by_layer"]
        for k in all_keys:
            raw = gmap.get(str(k), gmap.get(k))
            if raw is None:
                raise ValueError(f"Layer {k} missing at step {e.get('step')}")
            norms_by_layer[k].append(ensure_finite_float(float(raw), f"layer_{k}_step_{e.get('step')}"))

    return _summarize_layer_gradient_table(
        norms_by_layer,
        num_layers=num_layers,
        full_attn_layers=full_attn_layers,
        nonfinite_count=nonfinite,
        source_label=source_label,
    )


# ---------------------------------------------------------------------------
# (b) Attention-Head Retrieval Attribution (Hop-1 `a` vs Hop-2 `b`)
# ---------------------------------------------------------------------------

def _classify_head_role(
    mass_h1_at_a: float,
    mass_h2_at_a: float,
    mass_h1_at_b: float,
    mass_h2_at_b: float,
    mass_posa_at_b: float,
    mass_sink_avg: float,
    *,
    retrieval_thresh: float = 0.25,
    relay_thresh: float = 0.25,
    sink_thresh: float = 0.55,
    selectivity_margin: float = 0.15,
) -> str:
    if mass_sink_avg >= sink_thresh:
        return "sink_or_format"
    if mass_posa_at_b >= relay_thresh and mass_posa_at_b >= max(mass_h1_at_b, mass_h2_at_b) + 0.05:
        return "relay_a_to_b"
    h1_ok = (mass_h1_at_a >= retrieval_thresh and (mass_h1_at_a - mass_h2_at_a) >= selectivity_margin)
    h2_ok = (mass_h2_at_b >= retrieval_thresh and (mass_h2_at_b - mass_h1_at_b) >= selectivity_margin)
    if h1_ok and h2_ok:
        return "hop1_retriever" if (mass_h1_at_a - mass_h2_at_a) >= (mass_h2_at_b - mass_h1_at_b) else "hop2_retriever"
    if h1_ok:
        return "hop1_retriever"
    if h2_ok:
        return "hop2_retriever"
    return "diffuse"


def compute_attention_head_attribution(
    attn_by_layer: Mapping[int, torch.Tensor],
    span_map: TwoHopSpanMap,
    *,
    grad_attn_by_layer: Mapping[int, torch.Tensor] | None = None,
    full_attn_layers: frozenset[int] = QWEN35_4B_FULL_ATTN_LAYER_SET,
    attn_sum_tol: float = 1e-2,
) -> dict[str, Any]:
    """Attribute Full-Attention heads to hop-1 (a) vs hop-2 (b) retrieval and relay roles.

    Args:
        attn_by_layer: Map `layer_idx -> Tensor[B, H, T, T]` (or `[H, T, T]`) of
            post-softmax causal attention probabilities.
        span_map: Explicit disjoint token spans (`hop1_evidence_span`,
            `hop2_evidence_span`, `pos_a`, `pos_b`, `prefix_sink_span`, `distractor_span`).
        grad_attn_by_layer: Optional map `layer_idx -> Tensor` matching `attn_by_layer`
            holding `dL / d_attn` for Attn-Grad attribution.
    """
    span_map.validate()
    if not attn_by_layer:
        raise ValueError("attn_by_layer must be non-empty")

    h1_idx = list(span_map.hop1_evidence_span)
    h2_idx = list(span_map.hop2_evidence_span)
    sink_idx = list(span_map.prefix_sink_span)
    dist_idx = list(span_map.distractor_span)
    qa = span_map.pos_a
    qb = span_map.pos_b

    head_records: list[dict[str, Any]] = []
    per_layer_summary: dict[str, dict[str, Any]] = {}
    role_counts: Counter[str] = Counter()

    h1_scores_all: list[float] = []
    h2_scores_all: list[float] = []
    h1_grad_scores_all: list[float] = []
    h2_grad_scores_all: list[float] = []

    for lidx in sorted(attn_by_layer.keys()):
        if lidx not in full_attn_layers:
            raise ValueError(
                f"Layer {lidx} is a GDN layer, not a Full-Attention layer; "
                f"expected subset of {sorted(full_attn_layers)}"
            )
        w = attn_by_layer[lidx].detach().to(dtype=torch.float64)
        if w.ndim == 3:
            w = w.unsqueeze(0)
        if w.ndim != 4:
            raise ValueError(f"Expected 3D/4D attention tensor at layer {lidx}, got shape {tuple(w.shape)}")
        if not bool(torch.all(torch.isfinite(w)).item()):
            raise ValueError(f"Non-finite attention probabilities at layer {lidx}")
        if w.shape[-1] < span_map.seq_len or w.shape[-2] < span_map.seq_len:
            raise ValueError(
                f"Attention tensor shape {tuple(w.shape)} smaller than span_map.seq_len={span_map.seq_len}"
            )
        row_sums = w[:, :, [qa, qb], :].sum(dim=-1)
        max_sum_err = float((row_sums - 1.0).abs().max().item())
        if max_sum_err > attn_sum_tol:
            raise ValueError(
                f"Attention rows at layer {lidx} do not sum to 1.0 (max_err={max_sum_err:.4e} > {attn_sum_tol})"
            )

        g_t: torch.Tensor | None = None
        if grad_attn_by_layer is not None and lidx in grad_attn_by_layer:
            g_t = grad_attn_by_layer[lidx].detach().to(dtype=torch.float64)
            if g_t.ndim == 3:
                g_t = g_t.unsqueeze(0)
            if g_t.shape != w.shape:
                raise ValueError(f"grad_attn shape {tuple(g_t.shape)} != attn shape {tuple(w.shape)} at layer {lidx}")
            if not bool(torch.all(torch.isfinite(g_t)).item()):
                raise ValueError(f"Non-finite grad_attn at layer {lidx}")

        n_heads = int(w.shape[1])
        layer_h1_at_a: list[float] = []
        layer_h2_at_b: list[float] = []
        layer_relay: list[float] = []
        layer_roles: Counter[str] = Counter()

        for hidx in range(n_heads):
            wa = w[:, hidx, qa, :]  # [B, T]
            wb = w[:, hidx, qb, :]  # [B, T]

            m_h1_a = float(wa[:, h1_idx].sum(dim=-1).mean().item())
            m_h2_a = float(wa[:, h2_idx].sum(dim=-1).mean().item())
            m_sink_a = float(wa[:, sink_idx].sum(dim=-1).mean().item())
            m_dist_a = float(wa[:, dist_idx].sum(dim=-1).mean().item())

            m_h1_b = float(wb[:, h1_idx].sum(dim=-1).mean().item())
            m_h2_b = float(wb[:, h2_idx].sum(dim=-1).mean().item())
            m_posa_b = float(wb[:, qa].mean().item())
            m_sink_b = float(wb[:, sink_idx].sum(dim=-1).mean().item())
            m_dist_b = float(wb[:, dist_idx].sum(dim=-1).mean().item())

            # Entropy (nats) of attention rows at pos_a and pos_b
            wa_clamped = torch.clamp(wa[:, : qa + 1], min=EPS)
            wb_clamped = torch.clamp(wb[:, : qb + 1], min=EPS)
            ent_a = float((-(wa_clamped * torch.log(wa_clamped)).sum(dim=-1)).mean().item())
            ent_b = float((-(wb_clamped * torch.log(wb_clamped)).sum(dim=-1)).mean().item())

            sel_a = (m_h1_a - m_h2_a) / (m_h1_a + m_h2_a + EPS)
            sel_b = (m_h2_b - m_h1_b) / (m_h2_b + m_h1_b + EPS)

            ag_h1_a: float | None = None
            ag_h2_a: float | None = None
            ag_h1_b: float | None = None
            ag_h2_b: float | None = None
            ag_relay_b: float | None = None
            ag_signed_h1_a: float | None = None
            ag_signed_h2_b: float | None = None
            if g_t is not None:
                ga = g_t[:, hidx, qa, :]
                gb = g_t[:, hidx, qb, :]
                ag_h1_a = ensure_finite_float(float((wa[:, h1_idx] * ga[:, h1_idx].abs()).sum(dim=-1).mean().item()), "ag")
                ag_h2_a = ensure_finite_float(float((wa[:, h2_idx] * ga[:, h2_idx].abs()).sum(dim=-1).mean().item()), "ag")
                ag_h1_b = ensure_finite_float(float((wb[:, h1_idx] * gb[:, h1_idx].abs()).sum(dim=-1).mean().item()), "ag")
                ag_h2_b = ensure_finite_float(float((wb[:, h2_idx] * gb[:, h2_idx].abs()).sum(dim=-1).mean().item()), "ag")
                ag_relay_b = ensure_finite_float(float((wb[:, qa] * gb[:, qa].abs()).mean().item()), "ag")
                ag_signed_h1_a = ensure_finite_float(float((wa[:, h1_idx] * ga[:, h1_idx]).sum(dim=-1).mean().item()), "ag")
                ag_signed_h2_b = ensure_finite_float(float((wb[:, h2_idx] * gb[:, h2_idx]).sum(dim=-1).mean().item()), "ag")
                h1_grad_scores_all.append(ag_h1_a)
                h2_grad_scores_all.append(ag_h2_b)

            role = _classify_head_role(
                m_h1_a, m_h2_a, m_h1_b, m_h2_b, m_posa_b, 0.5 * (m_sink_a + m_sink_b)
            )
            role_counts[role] += 1
            layer_roles[role] += 1
            layer_h1_at_a.append(m_h1_a)
            layer_h2_at_b.append(m_h2_b)
            layer_relay.append(m_posa_b)
            h1_scores_all.append(m_h1_a)
            h2_scores_all.append(m_h2_b)

            head_records.append({
                "layer_idx": lidx,
                "head_idx": hidx,
                "role": role,
                "pos_a": {
                    "mass_hop1": ensure_finite_float(m_h1_a),
                    "mass_hop2": ensure_finite_float(m_h2_a),
                    "mass_distractor": ensure_finite_float(m_dist_a),
                    "mass_sink": ensure_finite_float(m_sink_a),
                    "selectivity_hop1_vs_hop2": ensure_finite_float(sel_a),
                    "entropy_nats": ensure_finite_float(ent_a),
                    "attn_grad_abs_hop1": ag_h1_a,
                    "attn_grad_abs_hop2": ag_h2_a,
                    "attn_grad_signed_hop1": ag_signed_h1_a,
                },
                "pos_b": {
                    "mass_hop1": ensure_finite_float(m_h1_b),
                    "mass_hop2": ensure_finite_float(m_h2_b),
                    "mass_relay_pos_a": ensure_finite_float(m_posa_b),
                    "mass_distractor": ensure_finite_float(m_dist_b),
                    "mass_sink": ensure_finite_float(m_sink_b),
                    "selectivity_hop2_vs_hop1": ensure_finite_float(sel_b),
                    "entropy_nats": ensure_finite_float(ent_b),
                    "attn_grad_abs_hop1": ag_h1_b,
                    "attn_grad_abs_hop2": ag_h2_b,
                    "attn_grad_abs_relay_pos_a": ag_relay_b,
                    "attn_grad_signed_hop2": ag_signed_h2_b,
                },
            })

        per_layer_summary[str(lidx)] = {
            "layer_idx": lidx,
            "num_heads": n_heads,
            "max_hop1_mass_at_pos_a": ensure_finite_float(max(layer_h1_at_a)),
            "mean_hop1_mass_at_pos_a": _safe_mean(layer_h1_at_a),
            "max_hop2_mass_at_pos_b": ensure_finite_float(max(layer_h2_at_b)),
            "mean_hop2_mass_at_pos_b": _safe_mean(layer_h2_at_b),
            "max_relay_mass_pos_a_to_pos_b": ensure_finite_float(max(layer_relay)),
            "hop1_head_gini": gini_coefficient(layer_h1_at_a),
            "hop2_head_gini": gini_coefficient(layer_h2_at_b),
            "role_counts": dict(sorted(layer_roles.items())),
        }

    top_hop1 = sorted(
        head_records,
        key=lambda r: (
            r["pos_a"]["attn_grad_abs_hop1"]
            if r["pos_a"]["attn_grad_abs_hop1"] is not None
            else r["pos_a"]["mass_hop1"],
            r["pos_a"]["selectivity_hop1_vs_hop2"],
        ),
        reverse=True,
    )[:5]
    top_hop2 = sorted(
        head_records,
        key=lambda r: (
            r["pos_b"]["attn_grad_abs_hop2"]
            if r["pos_b"]["attn_grad_abs_hop2"] is not None
            else r["pos_b"]["mass_hop2"],
            r["pos_b"]["selectivity_hop2_vs_hop1"],
        ),
        reverse=True,
    )[:5]
    top_relay = sorted(
        head_records,
        key=lambda r: (
            r["pos_b"]["attn_grad_abs_relay_pos_a"]
            if r["pos_b"]["attn_grad_abs_relay_pos_a"] is not None
            else r["pos_b"]["mass_relay_pos_a"],
        ),
        reverse=True,
    )[:5]

    return {
        "has_grad_attribution": bool(grad_attn_by_layer),
        "n_full_attn_layers_probed": len(per_layer_summary),
        "n_heads_total": len(head_records),
        "role_counts": dict(sorted(role_counts.items())),
        "global_hop1_gini": gini_coefficient(h1_scores_all),
        "global_hop2_gini": gini_coefficient(h2_scores_all),
        "global_hop1_attn_grad_gini": (
            gini_coefficient(h1_grad_scores_all) if h1_grad_scores_all else None
        ),
        "global_hop2_attn_grad_gini": (
            gini_coefficient(h2_grad_scores_all) if h2_grad_scores_all else None
        ),
        "top_hop1_heads": [
            {
                "layer_idx": r["layer_idx"],
                "head_idx": r["head_idx"],
                "role": r["role"],
                "mass_hop1": r["pos_a"]["mass_hop1"],
                "selectivity": r["pos_a"]["selectivity_hop1_vs_hop2"],
                "attn_grad_abs_hop1": r["pos_a"]["attn_grad_abs_hop1"],
            }
            for r in top_hop1
        ],
        "top_hop2_heads": [
            {
                "layer_idx": r["layer_idx"],
                "head_idx": r["head_idx"],
                "role": r["role"],
                "mass_hop2": r["pos_b"]["mass_hop2"],
                "selectivity": r["pos_b"]["selectivity_hop2_vs_hop1"],
                "attn_grad_abs_hop2": r["pos_b"]["attn_grad_abs_hop2"],
            }
            for r in top_hop2
        ],
        "top_relay_heads": [
            {
                "layer_idx": r["layer_idx"],
                "head_idx": r["head_idx"],
                "role": r["role"],
                "mass_relay_pos_a": r["pos_b"]["mass_relay_pos_a"],
                "attn_grad_abs_relay_pos_a": r["pos_b"]["attn_grad_abs_relay_pos_a"],
            }
            for r in top_relay
        ],
        "per_layer": per_layer_summary,
        "heads": head_records,
    }


# ---------------------------------------------------------------------------
# (d) Effective GDN Recurrent State Rank & Singular Value Spectrum Probe
# ---------------------------------------------------------------------------

def analyze_matrix_spectrum(
    matrix: np.ndarray | torch.Tensor,
    *,
    num_rank_rel_tol: float = 1e-6,
    cond_cap: float = 1e12,
    top_k_sv: int = 8,
) -> dict[str, Any]:
    """Compute exact FP64 SVD spectrum & effective rank metrics for a 2D state matrix.

    Returns finite-safe JSON values only (no Inf/NaN). Zero matrices report eRank=0.0
    and `is_degenerate=True`.
    """
    if isinstance(matrix, torch.Tensor):
        t = matrix.detach().to(device="cpu", dtype=torch.float64)
    else:
        t = torch.as_tensor(np.asarray(matrix, dtype=np.float64), dtype=torch.float64)
    if t.ndim != 2:
        raise ValueError(f"Expected 2D matrix for SVD analysis, got shape {tuple(t.shape)}")
    if not bool(torch.all(torch.isfinite(t)).item()):
        raise ValueError("Non-finite entry in recurrent state matrix")

    r_max = min(int(t.shape[0]), int(t.shape[1]))
    sv = torch.linalg.svdvals(t).clamp(min=0.0).numpy()
    sv_sum = float(sv.sum())
    sv_sq = sv ** 2
    fro_sq = float(sv_sq.sum())
    fro_norm = math.sqrt(fro_sq)

    if sv_sum <= EPS or fro_sq <= EPS:
        return {
            "shape": [int(t.shape[0]), int(t.shape[1])],
            "max_possible_rank": int(r_max),
            "is_degenerate": True,
            "fro_norm": 0.0,
            "spectral_norm": 0.0,
            "shannon_effective_rank": 0.0,
            "normalized_effective_rank": 0.0,
            "stable_rank": 0.0,
            "participation_ratio": 0.0,
            "energy_rank_90": 0,
            "energy_rank_95": 0,
            "energy_rank_99": 0,
            "numerical_rank": 0,
            "top1_energy_frac": 0.0,
            "spectral_decay_slope": 0.0,
            "condition_number_capped": 0.0,
            "singular_values_top_k": [0.0] * min(top_k_sv, r_max),
        }

    p = sv / sv_sum
    p_pos = p[p > EPS]
    h_nats = -float(np.sum(p_pos * np.log(p_pos)))
    erank = math.exp(h_nats)

    s1 = float(sv[0])
    s1_sq = s1 * s1
    stable_rank = fro_sq / s1_sq
    sv_q = float(np.sum(sv_sq ** 2))
    participation = (fro_sq * fro_sq) / max(sv_q, EPS)

    cum_energy = np.cumsum(sv_sq) / fro_sq
    er90 = int(np.searchsorted(cum_energy, 0.90) + 1)
    er95 = int(np.searchsorted(cum_energy, 0.95) + 1)
    er99 = int(np.searchsorted(cum_energy, 0.99) + 1)
    num_rank = int(np.sum(sv >= num_rank_rel_tol * s1))

    # Log-log spectral decay slope over positive singular values above tol
    valid_mask = sv >= max(num_rank_rel_tol * s1, EPS)
    if int(np.sum(valid_mask)) >= 2:
        ks = np.arange(1, r_max + 1, dtype=np.float64)[valid_mask]
        x = np.log(ks)
        y = np.log(sv[valid_mask])
        x_c = x - x.mean()
        denom = float(np.sum(x_c * x_c))
        slope = float(np.sum(x_c * (y - y.mean())) / denom) if denom > EPS else 0.0
    else:
        slope = 0.0

    s_min = float(sv[-1])
    raw_cond = s1 / max(s_min, s1 / cond_cap)
    cond_capped = min(cond_cap, raw_cond)

    return {
        "shape": [int(t.shape[0]), int(t.shape[1])],
        "max_possible_rank": int(r_max),
        "is_degenerate": False,
        "fro_norm": ensure_finite_float(fro_norm),
        "spectral_norm": ensure_finite_float(s1),
        "shannon_effective_rank": ensure_finite_float(erank),
        "normalized_effective_rank": ensure_finite_float(erank / max(1, r_max)),
        "stable_rank": ensure_finite_float(stable_rank),
        "participation_ratio": ensure_finite_float(participation),
        "energy_rank_90": min(r_max, er90),
        "energy_rank_95": min(r_max, er95),
        "energy_rank_99": min(r_max, er99),
        "numerical_rank": num_rank,
        "top1_energy_frac": ensure_finite_float(s1_sq / fro_sq),
        "spectral_decay_slope": ensure_finite_float(slope),
        "condition_number_capped": ensure_finite_float(cond_capped),
        "singular_values_top_k": [ensure_finite_float(float(v)) for v in sv[:top_k_sv]],
    }


def _aggregate_state_tensor_spectrum(
    state: torch.Tensor,
    *,
    num_rank_rel_tol: float = 1e-6,
    top_k_sv: int = 8,
) -> dict[str, Any]:
    """Analyze `[d_k, d_v]`, `[H, d_k, d_v]`, or `[B, H, d_k, d_v]` GDN state tensor."""
    t = state.detach().to(device="cpu", dtype=torch.float64)
    if t.ndim == 2:
        mats = [t]
    elif t.ndim == 3:
        mats = [t[h] for h in range(t.shape[0])]
    elif t.ndim == 4:
        mats = [t[b, h] for b in range(t.shape[0]) for h in range(t.shape[1])]
    else:
        raise ValueError(f"Unsupported GDN state rank {t.ndim}; expected 2D/3D/4D")

    specs = [
        analyze_matrix_spectrum(m, num_rank_rel_tol=num_rank_rel_tol, top_k_sv=top_k_sv)
        for m in mats
    ]
    return {
        "n_matrices": len(specs),
        "state_dtype_observed": str(state.dtype),
        "is_degenerate_all": all(s["is_degenerate"] for s in specs),
        "mean_fro_norm": _safe_mean([s["fro_norm"] for s in specs]),
        "mean_shannon_effective_rank": _safe_mean([s["shannon_effective_rank"] for s in specs]),
        "min_shannon_effective_rank": ensure_finite_float(min(s["shannon_effective_rank"] for s in specs)),
        "max_shannon_effective_rank": ensure_finite_float(max(s["shannon_effective_rank"] for s in specs)),
        "mean_normalized_effective_rank": _safe_mean([s["normalized_effective_rank"] for s in specs]),
        "mean_stable_rank": _safe_mean([s["stable_rank"] for s in specs]),
        "mean_participation_ratio": _safe_mean([s["participation_ratio"] for s in specs]),
        "mean_energy_rank_90": _safe_mean([float(s["energy_rank_90"]) for s in specs]),
        "mean_energy_rank_95": _safe_mean([float(s["energy_rank_95"]) for s in specs]),
        "mean_energy_rank_99": _safe_mean([float(s["energy_rank_99"]) for s in specs]),
        "mean_top1_energy_frac": _safe_mean([s["top1_energy_frac"] for s in specs]),
        "mean_spectral_decay_slope": _safe_mean([s["spectral_decay_slope"] for s in specs]),
        "mean_condition_number_capped": _safe_mean([s["condition_number_capped"] for s in specs]),
        "mean_singular_values_top_k": [
            _safe_mean([s["singular_values_top_k"][i] for s in specs])
            for i in range(len(specs[0]["singular_values_top_k"]))
        ],
    }


def _subspace_cosine_alignment(delta_a: torch.Tensor, delta_b: torch.Tensor) -> dict[str, Any]:
    """Compute Frobenius cosine and top-1 principal-angle cosine between delta-state matrices."""
    a = delta_a.detach().to(device="cpu", dtype=torch.float64).reshape(-1, delta_a.shape[-2], delta_a.shape[-1])
    b = delta_b.detach().to(device="cpu", dtype=torch.float64).reshape(-1, delta_b.shape[-2], delta_b.shape[-1])
    if a.shape != b.shape:
        raise ValueError(f"Delta state shape mismatch: {tuple(a.shape)} vs {tuple(b.shape)}")

    frob_cos_list: list[float] = []
    principal_cos_list: list[float] = []
    for i in range(a.shape[0]):
        ai = a[i]
        bi = b[i]
        if not (bool(torch.all(torch.isfinite(ai)).item()) and bool(torch.all(torch.isfinite(bi)).item())):
            raise ValueError("Non-finite value in delta GDN state")
        na = float(torch.linalg.matrix_norm(ai, ord="fro").item())
        nb = float(torch.linalg.matrix_norm(bi, ord="fro").item())
        if na <= EPS or nb <= EPS:
            frob_cos_list.append(0.0)
            principal_cos_list.append(0.0)
            continue
        frob_cos_list.append(float(torch.sum(ai * bi).item() / (na * nb)))
        ua, sa, _ = torch.linalg.svd(ai, full_matrices=False)
        ub, sb, _ = torch.linalg.svd(bi, full_matrices=False)
        ka = int(max(1, torch.sum(sa >= 1e-4 * sa[0]).item()))
        kb = int(max(1, torch.sum(sb >= 1e-4 * sb[0]).item()))
        cross = ua[:, :ka].T @ ub[:, :kb]
        cs = torch.linalg.svdvals(cross)
        principal_cos_list.append(float(min(1.0, max(0.0, float(cs[0].item())))))

    return {
        "mean_abs_frobenius_cosine": _safe_mean([abs(c) for c in frob_cos_list]),
        "mean_signed_frobenius_cosine": _safe_mean(frob_cos_list),
        "mean_top_principal_angle_cos": _safe_mean(principal_cos_list),
    }


def probe_gdn_recurrent_states(
    states_clean_by_layer: Mapping[int, torch.Tensor],
    *,
    states_by_view: Mapping[str, Mapping[int, torch.Tensor]] | None = None,
    trajectories_by_layer: Mapping[int, torch.Tensor] | None = None,
    span_map: TwoHopSpanMap | None = None,
    full_attn_layers: frozenset[int] = QWEN35_4B_FULL_ATTN_LAYER_SET,
    num_layers: int = QWEN35_4B_NUM_LAYERS,
) -> dict[str, Any]:
    """Probe effective rank, SVD spectrum, forgetting trajectory & T1/T2 orthogonality for GDN layers."""
    if not states_clean_by_layer:
        raise ValueError("states_clean_by_layer must be non-empty")

    gdn_expected = [i for i in range(num_layers) if i not in full_attn_layers]
    observed = sorted(int(k) for k in states_clean_by_layer.keys())
    for lidx in observed:
        if lidx in full_attn_layers:
            raise ValueError(f"Layer {lidx} is Full-Attention, not a GDN recurrent layer")
    missing = [i for i in gdn_expected if i not in set(observed)]

    per_layer: dict[str, dict[str, Any]] = {}
    eranks: list[float] = []
    sranks: list[float] = []
    t1_t2_cos: list[float] = []
    t1_t2_pcos: list[float] = []

    for lidx in observed:
        entry: dict[str, Any] = {
            "layer_idx": lidx,
            "layer_type": LAYER_TYPE_GDN,
            "clean": _aggregate_state_tensor_spectrum(states_clean_by_layer[lidx]),
        }
        eranks.append(entry["clean"]["mean_shannon_effective_rank"])
        sranks.append(entry["clean"]["mean_stable_rank"])

        # Cross-view perturbation rank & T1 vs T2 subspace orthogonality
        if states_by_view:
            deltas: dict[str, torch.Tensor] = {}
            delta_specs: dict[str, dict[str, Any]] = {}
            for raw_v, vmap in states_by_view.items():
                vop = canonicalize_cf_view(raw_v)
                if vop == "CLEAN" or lidx not in vmap:
                    continue
                d_s = vmap[lidx].detach().to(dtype=torch.float64) - states_clean_by_layer[lidx].detach().to(dtype=torch.float64)
                deltas[vop] = d_s
                delta_specs[vop] = _aggregate_state_tensor_spectrum(d_s)
            entry["delta_by_view"] = delta_specs
            if "T1" in deltas and "T2" in deltas:
                align = _subspace_cosine_alignment(deltas["T1"], deltas["T2"])
                entry["t1_vs_t2_delta_alignment"] = align
                t1_t2_cos.append(align["mean_abs_frobenius_cosine"])
                t1_t2_pcos.append(align["mean_top_principal_angle_cos"])

        # Temporal norm & rank trajectory across spans (forgetting / compression diagnostic)
        if trajectories_by_layer is not None and lidx in trajectories_by_layer:
            traj = trajectories_by_layer[lidx].detach().to(device="cpu", dtype=torch.float64)
            # Expect [T, ..., d_k, d_v]
            t_len = int(traj.shape[0])
            if t_len >= 2:
                if span_map is not None and t_len >= span_map.seq_len:
                    checkpoints = {
                        "after_hop1": span_map.hop1_evidence_span[-1],
                        "after_hop2": span_map.hop2_evidence_span[-1],
                        "at_pos_a": span_map.pos_a,
                        "at_pos_b": span_map.pos_b,
                    }
                else:
                    checkpoints = {
                        "early": 0,
                        "mid": t_len // 2,
                        "late": t_len - 1,
                    }
                traj_report: dict[str, dict[str, float]] = {}
                for cname, tidx in checkpoints.items():
                    sp = _aggregate_state_tensor_spectrum(traj[tidx])
                    traj_report[cname] = {
                        "pos": int(tidx),
                        "mean_fro_norm": sp["mean_fro_norm"],
                        "mean_shannon_effective_rank": sp["mean_shannon_effective_rank"],
                        "mean_stable_rank": sp["mean_stable_rank"],
                    }
                if "after_hop1" in traj_report and "at_pos_a" in traj_report:
                    entry["hop1_to_pos_a_norm_retention"] = _safe_ratio(
                        traj_report["at_pos_a"]["mean_fro_norm"],
                        traj_report["after_hop1"]["mean_fro_norm"],
                    )
                if "after_hop2" in traj_report and "at_pos_b" in traj_report:
                    entry["hop2_to_pos_b_norm_retention"] = _safe_ratio(
                        traj_report["at_pos_b"]["mean_fro_norm"],
                        traj_report["after_hop2"]["mean_fro_norm"],
                    )
                entry["trajectory"] = traj_report

        per_layer[str(lidx)] = entry

    return {
        "mamba_ssm_dtype_expected": QWEN35_4B_MAMBA_SSM_DTYPE,
        "observed_gdn_layers": observed,
        "missing_gdn_layers": missing,
        "is_full_24_gdn_profile": len(missing) == 0,
        "summary": {
            "mean_clean_shannon_erank": _safe_mean(eranks),
            "min_clean_shannon_erank": ensure_finite_float(min(eranks)),
            "max_clean_shannon_erank": ensure_finite_float(max(eranks)),
            "mean_clean_stable_rank": _safe_mean(sranks),
            "mean_t1_vs_t2_abs_fro_cos": (_safe_mean(t1_t2_cos) if t1_t2_cos else None),
            "mean_t1_vs_t2_principal_cos": (_safe_mean(t1_t2_pcos) if t1_t2_pcos else None),
        },
        "per_layer": per_layer,
    }


# ---------------------------------------------------------------------------
# (e) Authentic Hybrid 32-Layer Qwen3.5-4B CPU Surrogate (24 GDN + 8 FA)
# ---------------------------------------------------------------------------

def _apply_partial_rope(
    q: torch.Tensor,
    k: torch.Tensor,
    rotary_dim: int,
    base: float = 10000.0,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Apply rotary position embeddings strictly to `[..., :rotary_dim]` (NoPE on remainder)."""
    if rotary_dim <= 0:
        return q, k
    if rotary_dim % 2 != 0:
        raise ValueError(f"rotary_dim must be even, got {rotary_dim}")
    seq_len = q.shape[-2]
    device = q.device
    dtype = q.dtype
    inv_freq = 1.0 / (base ** (torch.arange(0, rotary_dim, 2, device=device, dtype=torch.float32) / rotary_dim))
    pos = torch.arange(seq_len, device=device, dtype=torch.float32)
    freqs = torch.outer(pos, inv_freq)  # [T, rotary_dim/2]
    cos = freqs.cos().to(dtype)[None, None, :, :]
    sin = freqs.sin().to(dtype)[None, None, :, :]

    def _rot(x: torch.Tensor) -> torch.Tensor:
        x_rot = x[..., :rotary_dim]
        x_nope = x[..., rotary_dim:]
        x0 = x_rot[..., 0::2]
        x1 = x_rot[..., 1::2]
        y0 = x0 * cos - x1 * sin
        y1 = x0 * sin + x1 * cos
        return torch.cat([torch.stack([y0, y1], dim=-1).flatten(-2), x_nope], dim=-1)

    return _rot(q), _rot(k)


# Fixed orthonormal semantic slot coordinates inside `d_model=64` for transparent CPU probing
_CH_A_OH = slice(0, 4)
_CH_B_OH = slice(4, 8)
_CH_S_OH = slice(8, 12)
_CH_R_OH = slice(12, 16)
_CH_L_OH = slice(16, 20)
_CH_DELTA_OH = slice(20, 24)
_CH_OM_FLAT = slice(24, 40)  # 4 x 4 map r -> L_idx
_CH_CLEAN_A_BACKUP = slice(40, 44)  # used ONLY by `memorizer` / `shortcut_suffix` negative controls
_CH_CLEAN_B_BACKUP = slice(44, 48)
_CH_POS_ROLE = slice(48, 56)  # 8 role tags
_CH_MEM_KEY = slice(56, 64)   # 8 key/slot coordinates for GDN recurrence

_ROLE_SINK = 0
_ROLE_SLOT = 1
_ROLE_H1 = 2
_ROLE_H2 = 3
_ROLE_DELTA = 4
_ROLE_OM = 5
_ROLE_QUERY_AB = 6
_ROLE_COMPUTE = 7


def encode_quads_to_tensors(
    quads: Sequence[TwoHopCounterfactualQuad],
    view_op: str,
    span_map: TwoHopSpanMap,
    *,
    d_model: int = 64,
    device: torch.device | str = "cpu",
) -> dict[str, torch.Tensor]:
    """Encode a batch of 2-hop views into continuous token embeddings & gold target tensors.

    Also attaches clean-root backup channels (`_CH_CLEAN_A_BACKUP`, `_CH_CLEAN_B_BACKUP`)
    exclusively read by the `memorizer` and `shortcut_suffix` negative-control regimes
    (the `grounded` circuit strictly ignores them!).
    """
    span_map.validate()
    if d_model < 64:
        raise ValueError(f"d_model must be >= 64, got {d_model}")
    vop = canonicalize_cf_view(view_op)
    bsz = len(quads)
    x = torch.zeros(bsz, span_map.seq_len, d_model, dtype=torch.float32, device=device)

    y_a = torch.zeros(bsz, dtype=torch.long, device=device)
    y_b = torch.zeros(bsz, dtype=torch.long, device=device)
    y_s = torch.zeros(bsz, dtype=torch.long, device=device)
    y_r = torch.zeros(bsz, dtype=torch.long, device=device)
    y_L = torch.zeros(bsz, dtype=torch.long, device=device)
    deltas = torch.zeros(bsz, dtype=torch.long, device=device)
    om_idx = torch.zeros(bsz, 4, dtype=torch.long, device=device)

    for i, q in enumerate(quads):
        sv = q.get(vop)
        cv = q.get("CLEAN")
        a_v, b_v, s_v, r_v = int(sv.truth["a"]), int(sv.truth["b"]), int(sv.truth["s"]), int(sv.truth["r"])
        l_v = int(sv.truth["L_idx"])
        y_a[i], y_b[i], y_s[i], y_r[i], y_L[i] = a_v, b_v, s_v, r_v, l_v
        deltas[i] = int(sv.delta)
        for rv in range(4):
            om_idx[i, rv] = OPTION_LETTERS.index(sv.option_map[rv])

        # Sink tokens
        for p in span_map.prefix_sink_span:
            x[i, p, 48 + _ROLE_SINK] = 1.0
            x[i, p, 56 + (p % 2)] = 1.0

        # Slot phase table tokens (S0..S3)
        for sidx, p in enumerate(span_map.slot_span):
            x[i, p, 48 + _ROLE_SLOT] = 1.0
            x[i, p, 56 + sidx] = 1.0
            x[i, p, 0 + sv.phases[sidx]] = 1.0

        # Hop-1 evidence span encodes edge e1 phases + slot IDs (clean one-hot phase-diff on span)
        u1, v1 = sv.e1
        p_h1 = span_map.hop1_evidence_span
        for k, p in enumerate(p_h1):
            x[i, p, 48 + _ROLE_H1] = 1.0
            x[i, p, 56 + 4] = 1.0  # shared hop-1 retrieval key
            x[i, p, 56 + (k % 2)] = 0.25
            x[i, p, 0 + a_v] = 1.0
        x[i, p_h1[0], 56 + u1] = 0.5
        x[i, p_h1[1], 56 + v1] = 0.5

        # Hop-2 evidence span encodes edge e2 phases + slot IDs (clean one-hot phase-diff on span)
        u2, v2 = sv.e2
        p_h2 = span_map.hop2_evidence_span
        for k, p in enumerate(p_h2):
            x[i, p, 48 + _ROLE_H2] = 1.0
            x[i, p, 56 + 5] = 1.0  # shared hop-2 retrieval key
            x[i, p, 56 + 2 + (k % 2)] = 0.25
            x[i, p, 4 + b_v] = 1.0
        x[i, p_h2[0], 56 + u2] = 0.5
        x[i, p_h2[1], 56 + v2] = 0.5

        # Delta token
        x[i, span_map.delta_pos, 48 + _ROLE_DELTA] = 1.0
        x[i, span_map.delta_pos, 20 + sv.delta] = 1.0

        # Option-map tokens
        for rv, p in enumerate(span_map.option_map_span):
            x[i, p, 48 + _ROLE_OM] = 1.0
            lidx_rv = OPTION_LETTERS.index(sv.option_map[rv])
            x[i, p, 24 + 4 * rv + lidx_rv] = 1.0

        # Query & emission positions
        x[i, span_map.pos_a, 48 + _ROLE_QUERY_AB] = 1.0
        x[i, span_map.pos_a, 56 + 4] = 1.0  # queries hop-1 key
        x[i, span_map.pos_b, 48 + _ROLE_QUERY_AB] = 1.0
        x[i, span_map.pos_b, 56 + 5] = 1.0  # queries hop-2 key

        # Downstream compute tokens carry delta & option_map context (NEVER target a, b!)
        for p in (span_map.pos_s, span_map.pos_r, span_map.pos_L):
            x[i, p, 48 + _ROLE_COMPUTE] = 1.0
            x[i, p, 20 + sv.delta] = 1.0
            for rv in range(4):
                x[i, p, 24 + 4 * rv + OPTION_LETTERS.index(sv.option_map[rv])] = 1.0

        # Clean-root shortcut channel (STRICTLY ignored by grounded circuit!)
        x[i, span_map.pos_a, 40 + int(cv.truth["a"])] = 1.0
        x[i, span_map.pos_b, 44 + int(cv.truth["b"])] = 1.0
        x[i, span_map.pos_s, 40 + int(cv.truth["a"])] = 1.0
        x[i, span_map.pos_s, 44 + int(cv.truth["b"])] = 1.0
        x[i, span_map.pos_r, 40 + int(cv.truth["a"])] = 1.0
        x[i, span_map.pos_r, 44 + int(cv.truth["b"])] = 1.0
        x[i, span_map.pos_L, 40 + int(cv.truth["a"])] = 1.0
        x[i, span_map.pos_L, 44 + int(cv.truth["b"])] = 1.0

    return {
        "inputs_embeds": x,
        "a": y_a,
        "b": y_b,
        "s": y_s,
        "r": y_r,
        "L": y_L,
        "delta": deltas,
        "option_map_idx": om_idx,
    }


def _cyclic_shift_matrix_z4(shift: int) -> torch.Tensor:
    mat = torch.zeros(4, 4, dtype=torch.float32)
    for k in range(4):
        mat[(k + shift) % 4, k] = 1.0
    return mat


class MockGDNLayer(nn.Module):
    """Differentiable GatedDeltaNet linear-recurrence surrogate accumulating FP32 state S_t."""

    def __init__(
        self,
        layer_idx: int,
        d_model: int = 64,
        n_heads: int = 2,
        d_k: int = 8,
        d_v: int = 8,
        *,
        decay_logit_init: float = 2.6,
        gate_scale: float = 0.05,
    ) -> None:
        super().__init__()
        self.layer_idx = int(layer_idx)
        self.n_heads = int(n_heads)
        self.d_k = int(d_k)
        self.d_v = int(d_v)
        self.k_proj = nn.Linear(d_model, n_heads * d_k, bias=False)
        self.v_proj = nn.Linear(d_model, n_heads * d_v, bias=False)
        self.o_proj = nn.Linear(n_heads * d_v, d_model, bias=False)
        self.a_log = nn.Parameter(torch.full((n_heads,), float(decay_logit_init), dtype=torch.float32))
        self.beta_logit = nn.Parameter(torch.full((n_heads,), 0.4, dtype=torch.float32))
        self.gate_scale = float(gate_scale)
        # Initialize orthogonal-ish projections so T1/T2 occupy separable subspaces with low residual crosstalk
        nn.init.orthogonal_(self.k_proj.weight)
        nn.init.orthogonal_(self.v_proj.weight)
        nn.init.normal_(self.o_proj.weight, std=0.004)
        self.last_state: torch.Tensor | None = None
        self.last_state_trajectory: torch.Tensor | None = None

    def forward(self, x: torch.Tensor, *, record_trajectory: bool = False) -> torch.Tensor:
        bsz, seq_len, _ = x.shape
        # Exact FP32 state accumulation mirroring Qwen3.5-4B `mamba_ssm_dtype="float32"`
        x32 = x.float()
        k = F.normalize(self.k_proj(x32).view(bsz, seq_len, self.n_heads, self.d_k), dim=-1)
        v = self.v_proj(x32).view(bsz, seq_len, self.n_heads, self.d_v)
        alpha = torch.sigmoid(self.a_log).view(1, self.n_heads, 1, 1)
        beta = torch.sigmoid(self.beta_logit).view(1, self.n_heads, 1, 1)

        state = torch.zeros(bsz, self.n_heads, self.d_k, self.d_v, dtype=torch.float32, device=x.device)
        outs: list[torch.Tensor] = []
        traj: list[torch.Tensor] = []
        for t in range(seq_len):
            kt = k[:, t]  # [B, H, d_k]
            vt = v[:, t]  # [B, H, d_v]
            # Delta-rule update: S_t = alpha * S_{t-1} + beta * k_t^T (v_t - S_{t-1}^T k_t)
            pred = torch.einsum("bhk,bhkv->bhv", kt, state)
            err = vt - pred
            state = alpha * state + beta * torch.einsum("bhk,bhv->bhkv", kt, err)
            out_t = torch.einsum("bhk,bhkv->bhv", kt, state)
            outs.append(out_t)
            if record_trajectory:
                traj.append(state.detach().clone())

        self.last_state = state.detach().clone()
        self.last_state_trajectory = torch.stack(traj, dim=0) if record_trajectory else None
        y = torch.stack(outs, dim=1).reshape(bsz, seq_len, self.n_heads * self.d_v)
        delta = self.o_proj(y).to(x.dtype)
        # Stronger residual weight on early/mid layers reproduces L3..L15 gradient concentration
        return x + self.gate_scale * delta


class MockFullAttentionLayer(nn.Module):
    """Differentiable GQA causal softmax attention surrogate with partial RoPE (0.25)."""

    def __init__(
        self,
        layer_idx: int,
        d_model: int = 64,
        n_q_heads: int = 4,
        n_kv_heads: int = 2,
        head_dim: int = 16,
        partial_rotary_factor: float = QWEN35_4B_PARTIAL_ROTARY_FACTOR,
        *,
        span_map: TwoHopSpanMap | None = None,
        circuit_mode: str = "grounded",
        attn_resid_scale: float = 0.04,
    ) -> None:
        super().__init__()
        self.layer_idx = int(layer_idx)
        self.n_q_heads = int(n_q_heads)
        self.n_kv_heads = int(n_kv_heads)
        self.head_dim = int(head_dim)
        self.rotary_dim = int(round(head_dim * partial_rotary_factor))
        if self.rotary_dim % 2 != 0:
            self.rotary_dim -= 1
        self.span_map = span_map or TwoHopSpanMap()
        self.circuit_mode = str(circuit_mode)
        self.attn_resid_scale = float(attn_resid_scale)

        self.q_proj = nn.Linear(d_model, n_q_heads * head_dim, bias=False)
        self.k_proj = nn.Linear(d_model, n_kv_heads * head_dim, bias=False)
        self.v_proj = nn.Linear(d_model, n_kv_heads * head_dim, bias=False)
        self.o_proj = nn.Linear(n_q_heads * head_dim, d_model, bias=False)
        self._init_structured_weights()

        self.last_attn: torch.Tensor | None = None
        self.capture_attn: bool = False
        self.ablate_heads: set[int] = set()

    def _init_structured_weights(self) -> None:
        nn.init.normal_(self.q_proj.weight, std=0.03)
        nn.init.normal_(self.k_proj.weight, std=0.03)
        nn.init.normal_(self.v_proj.weight, std=0.03)
        nn.init.normal_(self.o_proj.weight, std=0.004)

        # Construct sharp, authentic Q/K/V retrieval heads on grounded circuit layers:
        #   - L7:  Head 0 = hop-1 retriever (pos_a -> hop1_evidence_span)
        #   - L11: Head 1 = hop-2 retriever (pos_b -> hop2_evidence_span)
        #   - L15: Head 2 = relay (pos_b/pos_s -> pos_a)
        with torch.no_grad():
            if self.layer_idx == 7 and self.circuit_mode in ("grounded", "shortcut_suffix"):
                # KV group 0 (serves Q heads 0, 1): key detects hop-1 evidence (ch 60) exclusively
                self.q_proj.weight[0 * self.head_dim : 1 * self.head_dim].zero_()
                self.k_proj.weight[0 * self.head_dim : 1 * self.head_dim].zero_()
                self.v_proj.weight[0 * self.head_dim : 1 * self.head_dim].zero_()
                self.o_proj.weight[:, 0 * self.head_dim : 1 * self.head_dim].zero_()
                np_slot = self.rotary_dim
                # Only pos_a carries ch 56+4 without ch 56+5; sign-gate prevents pos_b bleed
                self.q_proj.weight[0 * self.head_dim + np_slot, 56 + 4] = 10.0
                self.q_proj.weight[0 * self.head_dim + np_slot, 56 + 5] = -10.0
                self.k_proj.weight[0 * self.head_dim + np_slot, 48 + _ROLE_H1] = 10.0
                self.k_proj.weight[0 * self.head_dim + np_slot + 1, 56 + 4] = 10.0
                self.q_proj.weight[0 * self.head_dim + np_slot + 1, 48 + _ROLE_QUERY_AB] = 10.0
                self.q_proj.weight[0 * self.head_dim + np_slot + 1, 56 + 5] = -10.0
                # Value carries channels `a` (0..3)
                for c in range(4):
                    self.v_proj.weight[0 * self.head_dim + c, c] = 4.0
                    self.o_proj.weight[c, 0 * self.head_dim + c] = 4.0
                # Silence sibling Q head 1 so it does not pollute hop-1 KV group
                self.q_proj.weight[1 * self.head_dim : 2 * self.head_dim].zero_()
                self.o_proj.weight[:, 1 * self.head_dim : 2 * self.head_dim].zero_()

            if self.layer_idx == 11 and self.circuit_mode in ("grounded", "shortcut_suffix"):
                # KV group 0 (serves Q heads 0, 1): Q head 1 targets hop-2 evidence exclusively
                self.q_proj.weight[1 * self.head_dim : 2 * self.head_dim].zero_()
                self.k_proj.weight[0 * self.head_dim : 1 * self.head_dim].zero_()
                self.v_proj.weight[0 * self.head_dim : 1 * self.head_dim].zero_()
                self.o_proj.weight[:, 1 * self.head_dim : 2 * self.head_dim].zero_()
                np_slot = self.rotary_dim
                self.q_proj.weight[1 * self.head_dim + np_slot, 56 + 5] = 10.0
                self.q_proj.weight[1 * self.head_dim + np_slot, 56 + 4] = -10.0
                self.k_proj.weight[0 * self.head_dim + np_slot, 48 + _ROLE_H2] = 10.0
                self.k_proj.weight[0 * self.head_dim + np_slot + 1, 56 + 5] = 10.0
                self.q_proj.weight[1 * self.head_dim + np_slot + 1, 48 + _ROLE_QUERY_AB] = 10.0
                self.q_proj.weight[1 * self.head_dim + np_slot + 1, 56 + 4] = -10.0
                for c in range(4):
                    self.v_proj.weight[0 * self.head_dim + c, 4 + c] = 4.0
                    self.o_proj.weight[4 + c, 1 * self.head_dim + c] = 4.0
                # Silence sibling Q head 0 so pos_a stays strictly isolated from hop-2
                self.q_proj.weight[0 * self.head_dim : 1 * self.head_dim].zero_()
                self.o_proj.weight[:, 0 * self.head_dim : 1 * self.head_dim].zero_()

            if self.layer_idx == 15 and self.circuit_mode in ("grounded", "shortcut_suffix"):
                # Relay head (Q head 2 -> KV group 1): pos_b attends strongly to pos_a
                # and writes `a` (ch 0..3) cleanly without corrupting ch 4..7 (`b`).
                self.q_proj.weight[2 * self.head_dim : 3 * self.head_dim].zero_()
                self.k_proj.weight[1 * self.head_dim : 2 * self.head_dim].zero_()
                self.v_proj.weight[1 * self.head_dim : 2 * self.head_dim].zero_()
                self.o_proj.weight[:, 2 * self.head_dim : 3 * self.head_dim].zero_()
                np_slot = self.rotary_dim
                self.q_proj.weight[2 * self.head_dim + np_slot, 48 + _ROLE_QUERY_AB] = 8.0
                self.q_proj.weight[2 * self.head_dim + np_slot, 48 + _ROLE_COMPUTE] = 8.0
                self.q_proj.weight[2 * self.head_dim + np_slot + 1, 56 + 5] = 8.0
                self.q_proj.weight[2 * self.head_dim + np_slot + 1, 56 + 4] = -8.0
                self.k_proj.weight[1 * self.head_dim + np_slot, 48 + _ROLE_QUERY_AB] = 8.0
                self.k_proj.weight[1 * self.head_dim + np_slot + 1, 56 + 4] = 8.0
                self.k_proj.weight[1 * self.head_dim + np_slot + 1, 56 + 5] = -8.0
                for c in range(4):
                    self.v_proj.weight[1 * self.head_dim + c, c] = 4.0
                    self.o_proj.weight[c, 2 * self.head_dim + c] = 4.0

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq_len, _ = x.shape
        q = self.q_proj(x).view(bsz, seq_len, self.n_q_heads, self.head_dim).transpose(1, 2)
        k = self.k_proj(x).view(bsz, seq_len, self.n_kv_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(x).view(bsz, seq_len, self.n_kv_heads, self.head_dim).transpose(1, 2)

        q, k = _apply_partial_rope(q, k, self.rotary_dim)
        # GQA expansion without mutating KV memory
        rep = self.n_q_heads // self.n_kv_heads
        k_exp = k.repeat_interleave(rep, dim=1)
        v_exp = v.repeat_interleave(rep, dim=1)

        scores = torch.matmul(q, k_exp.transpose(-2, -1)) / math.sqrt(self.head_dim)
        causal_mask = torch.triu(torch.ones(seq_len, seq_len, device=x.device, dtype=torch.bool), diagonal=1)
        scores = scores.masked_fill(causal_mask[None, None, :, :], -1e9)
        attn = F.softmax(scores, dim=-1)

        if self.capture_attn:
            if attn.requires_grad:
                attn.retain_grad()
            self.last_attn = attn
        else:
            self.last_attn = None

        attn_use = attn
        if self.ablate_heads:
            mask = torch.ones(1, self.n_q_heads, 1, 1, dtype=attn.dtype, device=attn.device)
            for hidx in self.ablate_heads:
                mask[0, int(hidx), 0, 0] = 0.0
            attn_use = attn * mask

        ctx = torch.matmul(attn_use, v_exp)
        ctx = ctx.transpose(1, 2).contiguous().view(bsz, seq_len, self.n_q_heads * self.head_dim)
        delta = self.o_proj(ctx)
        return x + self.attn_resid_scale * delta


class HybridQwen35MockModel(nn.Module):
    """Compact 32-layer hybrid (24 GDN + 8 FA) CPU surrogate with genuine causal 2-hop circuits.

    Circuit modes:
      - `grounded`: Authentic causal 2-hop circuit (`pos_a` retrieves `a`, `pos_b` retrieves `b`,
        residual carries `a` from `pos_a` and `b` from `pos_b` through `L15..L31` into exact
        Z4 arithmetic `s=(a+b)%4`, `r=(s+delta)%4`, `L=opt_map[r]`).
      - `memorizer`: Negative control ignoring signal evidence and emitting clean-root backup.
      - `shortcut_suffix`: Negative control emitting causal `a` & `b`, but reading clean-root
        backup for `s, r, L` (breaks a->s->r->L causal chain consistency!).
    """

    def __init__(
        self,
        *,
        d_model: int = 64,
        num_layers: int = QWEN35_4B_NUM_LAYERS,
        full_attn_layers: tuple[int, ...] = QWEN35_4B_FULL_ATTN_LAYERS,
        span_map: TwoHopSpanMap | None = None,
        circuit_mode: str = "grounded",
        seed: int = 22100,
    ) -> None:
        super().__init__()
        if circuit_mode not in ("grounded", "memorizer", "shortcut_suffix"):
            raise ValueError(f"Unsupported circuit_mode={circuit_mode!r}")
        self.d_model = int(d_model)
        self.num_layers = int(num_layers)
        self.full_attn_layers = tuple(full_attn_layers)
        self.full_attn_set = frozenset(full_attn_layers)
        self.span_map = span_map or TwoHopSpanMap()
        self.circuit_mode = str(circuit_mode)

        torch.manual_seed(int(seed))
        layers: list[nn.Module] = []
        for idx in range(self.num_layers):
            # Tapered residual gain yields realistic L3..L15 > L19..L31 gradient concentration
            if idx <= 15:
                gain = 0.09 if idx == 7 else 0.055
            else:
                gain = 0.008 if idx == 31 else 0.015
            if idx in self.full_attn_set:
                layers.append(
                    MockFullAttentionLayer(
                        idx,
                        d_model=d_model,
                        span_map=self.span_map,
                        circuit_mode=circuit_mode,
                        attn_resid_scale=gain,
                    )
                )
            else:
                layers.append(
                    MockGDNLayer(
                        idx,
                        d_model=d_model,
                        decay_logit_init=(2.8 if idx <= 15 else 2.2),
                        gate_scale=gain,
                    )
                )
        self.layers = nn.ModuleList(layers)
        self.ablate_layer_hooks: bool = False
        self.register_buffer("_shift_mats", torch.stack([_cyclic_shift_matrix_z4(k) for k in range(4)], dim=0))

    def set_capture_attn(self, enabled: bool) -> None:
        for lidx in self.full_attn_layers:
            mod = self.layers[lidx]
            assert isinstance(mod, MockFullAttentionLayer)
            mod.capture_attn = bool(enabled)

    def get_captured_attns(self) -> dict[int, torch.Tensor]:
        out: dict[int, torch.Tensor] = {}
        for lidx in self.full_attn_layers:
            mod = self.layers[lidx]
            assert isinstance(mod, MockFullAttentionLayer)
            if mod.last_attn is not None:
                out[lidx] = mod.last_attn
        return out

    def get_gdn_states(self, *, with_trajectory: bool = False) -> tuple[dict[int, torch.Tensor], dict[int, torch.Tensor]]:
        states: dict[int, torch.Tensor] = {}
        trajs: dict[int, torch.Tensor] = {}
        for lidx in range(self.num_layers):
            if lidx in self.full_attn_set:
                continue
            mod = self.layers[lidx]
            assert isinstance(mod, MockGDNLayer)
            if mod.last_state is not None:
                states[lidx] = mod.last_state
            if with_trajectory and mod.last_state_trajectory is not None:
                trajs[lidx] = mod.last_state_trajectory
        return states, trajs

    def _compute_variable_logits(self, h: torch.Tensor) -> dict[str, torch.Tensor]:
        """Readout Z4 logits for a, b, s, r, L from final residual stream `h` [B, T, D].

        Crucially, downstream positions (`pos_s`, `pos_r`, `pos_L`) depend causally on the
        residual stream vectors at `pos_a` and `pos_b` in `grounded` mode so activation
        patching at `pos_a` or `pos_b` propagates cleanly through `s -> r -> L`.
        """
        sm = self.span_map
        temp = 8.0
        if self.circuit_mode == "grounded":
            logits_a = temp * h[:, sm.pos_a, _CH_A_OH]
            logits_b = temp * h[:, sm.pos_b, _CH_B_OH]
            pa = F.softmax(logits_a, dim=-1)  # [B, 4]
            pb = F.softmax(logits_b, dim=-1)  # [B, 4]
            # Exact differentiable Z4 circular convolution: shift_mats[b, s, a] = 1 iff s = (a + b) mod 4
            ps = torch.einsum("ni,nj,jsi->ns", pa, pb, self._shift_mats)
            logits_s = temp * torch.log(torch.clamp(ps, min=1e-4))
            pd = F.softmax(temp * h[:, sm.pos_r, _CH_DELTA_OH], dim=-1)
            pr = torch.einsum("ns,nd,drs->nr", ps, pd, self._shift_mats)
            logits_r = temp * torch.log(torch.clamp(pr, min=1e-4))
            om_mat = F.softmax(temp * h[:, sm.pos_L, _CH_OM_FLAT].view(-1, 4, 4), dim=-1)  # [B, 4(r), 4(L)]
            pl = torch.einsum("nr,nrl->nl", pr, om_mat)
            logits_L = temp * torch.log(torch.clamp(pl, min=1e-4))
        elif self.circuit_mode == "memorizer":
            # Negative control: reads clean-root backup channels, ignoring evidence & pos_a/pos_b
            logits_a = temp * h[:, sm.pos_a, _CH_CLEAN_A_BACKUP]
            logits_b = temp * h[:, sm.pos_b, _CH_CLEAN_B_BACKUP]
            pa = F.softmax(temp * h[:, sm.pos_s, _CH_CLEAN_A_BACKUP], dim=-1)
            pb = F.softmax(temp * h[:, sm.pos_s, _CH_CLEAN_B_BACKUP], dim=-1)
            ps = torch.einsum("ni,nj,jsi->ns", pa, pb, self._shift_mats)
            logits_s = temp * torch.log(torch.clamp(ps, min=1e-4))
            pd = F.softmax(temp * h[:, sm.pos_r, _CH_DELTA_OH], dim=-1)
            pr = torch.einsum("ns,nd,drs->nr", ps, pd, self._shift_mats)
            logits_r = temp * torch.log(torch.clamp(pr, min=1e-4))
            om_mat = F.softmax(temp * h[:, sm.pos_L, _CH_OM_FLAT].view(-1, 4, 4), dim=-1)
            pl = torch.einsum("nr,nrl->nl", pr, om_mat)
            logits_L = temp * torch.log(torch.clamp(pl, min=1e-4))
        else:
            # shortcut_suffix: causal a and b, but bypassed clean-root backup for s, r, L
            logits_a = temp * h[:, sm.pos_a, _CH_A_OH]
            logits_b = temp * h[:, sm.pos_b, _CH_B_OH]
            pa = F.softmax(temp * h[:, sm.pos_s, _CH_CLEAN_A_BACKUP], dim=-1)
            pb = F.softmax(temp * h[:, sm.pos_s, _CH_CLEAN_B_BACKUP], dim=-1)
            ps = torch.einsum("ni,nj,jsi->ns", pa, pb, self._shift_mats)
            logits_s = temp * torch.log(torch.clamp(ps, min=1e-4))
            pd = F.softmax(temp * h[:, sm.pos_r, _CH_DELTA_OH], dim=-1)
            pr = torch.einsum("ns,nd,drs->nr", ps, pd, self._shift_mats)
            logits_r = temp * torch.log(torch.clamp(pr, min=1e-4))
            om_mat = F.softmax(temp * h[:, sm.pos_L, _CH_OM_FLAT].view(-1, 4, 4), dim=-1)
            pl = torch.einsum("nr,nrl->nl", pr, om_mat)
            logits_L = temp * torch.log(torch.clamp(pl, min=1e-4))

        return {"a": logits_a, "b": logits_b, "s": logits_s, "r": logits_r, "L": logits_L}

    def forward(
        self,
        inputs_embeds: torch.Tensor,
        *,
        record_gdn_trajectory: bool = False,
        teacher_forced_ab: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> dict[str, torch.Tensor]:
        h = inputs_embeds
        for idx, layer in enumerate(self.layers):
            if idx in self.full_attn_set:
                h = layer(h)
            else:
                h = layer(h, record_trajectory=record_gdn_trajectory)

        if teacher_forced_ab is not None and self.circuit_mode == "grounded":
            # Optional teacher-forced override of a,b channels at pos_a/pos_b solely when requested
            a_tf, b_tf = teacher_forced_ab
            h_tf = h.clone()
            h_tf[:, self.span_map.pos_a, _CH_A_OH] = F.one_hot(a_tf, num_classes=4).to(h.dtype)
            h_tf[:, self.span_map.pos_b, _CH_B_OH] = F.one_hot(b_tf, num_classes=4).to(h.dtype)
            return self._compute_variable_logits(h_tf)

        return self._compute_variable_logits(h)


def compute_head_ablation_sensitivity(
    model: HybridQwen35MockModel,
    batch_clean: Mapping[str, torch.Tensor],
    candidates: Sequence[tuple[int, int]],
) -> list[dict[str, Any]]:
    """Zero-ablate individual Full-Attention heads and measure gold logit drop on a and b."""
    model.eval()
    with torch.no_grad():
        base_out = model(batch_clean["inputs_embeds"])
        base_la = float(base_out["a"].gather(1, batch_clean["a"][:, None]).mean().item())
        base_lb = float(base_out["b"].gather(1, batch_clean["b"][:, None]).mean().item())

        results: list[dict[str, Any]] = []
        for lidx, hidx in candidates:
            layer = model.layers[int(lidx)]
            assert isinstance(layer, MockFullAttentionLayer)
            layer.ablate_heads.add(int(hidx))
            try:
                abl_out = model(batch_clean["inputs_embeds"])
            finally:
                layer.ablate_heads.discard(int(hidx))
            abl_la = float(abl_out["a"].gather(1, batch_clean["a"][:, None]).mean().item())
            abl_lb = float(abl_out["b"].gather(1, batch_clean["b"][:, None]).mean().item())
            results.append({
                "layer_idx": int(lidx),
                "head_idx": int(hidx),
                "gold_logit_drop_a": ensure_finite_float(base_la - abl_la),
                "gold_logit_drop_b": ensure_finite_float(base_lb - abl_lb),
            })
    return results


# ---------------------------------------------------------------------------
# (c) Causal Activation Patching / Interchange Intervention
# ---------------------------------------------------------------------------

def _extract_predictions(logits_map: Mapping[str, torch.Tensor]) -> dict[str, list[int]]:
    return {
        v: [int(x) for x in torch.argmax(logits_map[v], dim=-1).cpu().tolist()]
        for v in TWO_HOP_VARS
    }


def _logit_diff(logits: torch.Tensor, donor_y: torch.Tensor, clean_y: torch.Tensor) -> torch.Tensor:
    """Per-sample logit(donor_y) - logit(clean_y)."""
    d_val = logits.gather(1, donor_y[:, None]).squeeze(1)
    c_val = logits.gather(1, clean_y[:, None]).squeeze(1)
    return d_val - c_val


def _target_id(sample: TwoHopViewSample, var_name: str) -> int:
    return int(sample.truth["L_idx"]) if var_name == "L" else int(sample.truth[var_name])


def _expected_factored_targets(
    clean_sample: TwoHopViewSample,
    donor_sample: TwoHopViewSample,
    patch_positions: Sequence[int],
    span_map: TwoHopSpanMap,
) -> dict[str, int]:
    """Expected 2-hop outputs under a perfectly factored causal circuit after patching."""
    patch_a = span_map.pos_a in patch_positions
    patch_b = span_map.pos_b in patch_positions
    a_exp = int(donor_sample.truth["a"]) if patch_a else int(clean_sample.truth["a"])
    b_exp = int(donor_sample.truth["b"]) if patch_b else int(clean_sample.truth["b"])
    s_exp = (a_exp + b_exp) % 4
    r_exp = (s_exp + int(clean_sample.delta)) % 4
    l_exp = OPTION_LETTERS.index(clean_sample.option_map[r_exp])
    return {"a": a_exp, "b": b_exp, "s": s_exp, "r": r_exp, "L": l_exp}


def run_causal_activation_patching(
    model: nn.Module,
    layer_modules: Sequence[nn.Module],
    quads: Sequence[TwoHopCounterfactualQuad],
    span_map: TwoHopSpanMap,
    *,
    patch_layers: Sequence[int] = (3, 7, 11, 15, 19, 23, 27, 31),
    donor_views: Sequence[str] = CF_DONOR_VIEWS,
    patch_site: str = "pos_a",
    encode_fn: Callable[[Sequence[TwoHopCounterfactualQuad], str, TwoHopSpanMap], dict[str, torch.Tensor]] = encode_quads_to_tensors,
    extract_logits_fn: Callable[[Any], dict[str, torch.Tensor]] | None = None,
) -> dict[str, Any]:
    """Interchange intervention patching donor residual stream into CLEAN at specified layers.

    Works on BOTH `HybridQwen35MockModel` and arbitrary HuggingFace Transformer modules
    via standard PyTorch `register_forward_hook` on `layer_modules[layer_idx]`.
    """
    span_map.validate()
    if patch_site == "pos_a":
        patch_positions = (span_map.pos_a,)
    elif patch_site == "pos_b":
        patch_positions = (span_map.pos_b,)
    elif patch_site == "pos_a_and_pos_b":
        patch_positions = (span_map.pos_a, span_map.pos_b)
    else:
        raise ValueError(f"Unsupported patch_site={patch_site!r}; expected pos_a, pos_b, or pos_a_and_pos_b")

    if extract_logits_fn is None:
        extract_logits_fn = lambda out: out

    model.eval()
    n_roots = len(quads)
    clean_batch = encode_fn(quads, "CLEAN", span_map)

    with torch.no_grad():
        clean_logits = extract_logits_fn(model(clean_batch["inputs_embeds"]))
        clean_preds = _extract_predictions(clean_logits)
        clean_acc = {
            v: sum(1 for i, q in enumerate(quads) if clean_preds[v][i] == _target_id(q.get("CLEAN"), v)) / max(1, n_roots)
            for v in TWO_HOP_VARS
        }

    by_view: dict[str, dict[str, Any]] = {}
    for raw_v in donor_views:
        vop = canonicalize_cf_view(raw_v)
        if vop == "CLEAN":
            raise ValueError("donor_views must contain counterfactual views only (T1, T2, T1&T2)")
        donor_batch = encode_fn(quads, vop, span_map)

        # Capture donor residual stream outputs at all requested layers in one forward pass
        donor_cache: dict[int, torch.Tensor] = {}
        cap_hooks = []

        def _make_capture_hook(lidx: int) -> Callable[[nn.Module, Any, Any], None]:
            def _hook(_mod: nn.Module, _inp: Any, out: Any) -> None:
                h = out[0] if isinstance(out, tuple) else out
                donor_cache[lidx] = h.detach().clone()
            return _hook

        for lidx in patch_layers:
            cap_hooks.append(layer_modules[int(lidx)].register_forward_hook(_make_capture_hook(int(lidx))))
        try:
            with torch.no_grad():
                donor_logits = extract_logits_fn(model(donor_batch["inputs_embeds"]))
        finally:
            for hk in cap_hooks:
                hk.remove()

        per_layer_res: dict[str, dict[str, Any]] = {}
        for lidx in patch_layers:
            lidx = int(lidx)
            donor_h = donor_cache[lidx]

            def _patch_hook(_mod: nn.Module, _inp: Any, out: Any) -> Any:
                if isinstance(out, tuple):
                    h_cur = out[0].clone()
                    for pos in patch_positions:
                        h_cur[:, pos, :] = donor_h[:, pos, :]
                    return (h_cur,) + out[1:]
                h_cur = out.clone()
                for pos in patch_positions:
                    h_cur[:, pos, :] = donor_h[:, pos, :]
                return h_cur

            hk = layer_modules[lidx].register_forward_hook(_patch_hook)
            try:
                with torch.no_grad():
                    patched_logits = extract_logits_fn(model(clean_batch["inputs_embeds"]))
            finally:
                hk.remove()

            patched_preds = _extract_predictions(patched_logits)
            var_stats: dict[str, dict[str, Any]] = {}
            chain_consistent = 0
            for i, q in enumerate(quads):
                sv_c = q.get("CLEAN")
                a_p, b_p, s_p, r_p, l_p = (
                    patched_preds["a"][i],
                    patched_preds["b"][i],
                    patched_preds["s"][i],
                    patched_preds["r"][i],
                    patched_preds["L"][i],
                )
                s_ok = (s_p == (a_p + b_p) % 4)
                r_ok = (r_p == (s_p + sv_c.delta) % 4)
                l_ok = (l_p == OPTION_LETTERS.index(sv_c.option_map[r_p]))
                if s_ok and r_ok and l_ok:
                    chain_consistent += 1

            for v in TWO_HOP_VARS:
                eligible_donor_change = 0
                eligible_factored_change = 0
                flipped_to_donor = 0
                flipped_to_factored = 0
                flipped_away_from_clean = 0
                non_target_corrupt = 0
                n_non_target_eligible = 0
                n_clean_correct = 0

                ld_clean_list: list[float] = []
                ld_donor_list: list[float] = []
                ld_patch_list: list[float] = []

                c_t = torch.tensor([_target_id(q.get("CLEAN"), v) for q in quads], dtype=torch.long)
                d_t = torch.tensor([_target_id(q.get(vop), v) for q in quads], dtype=torch.long)
                ld_c = _logit_diff(clean_logits[v].detach().cpu(), d_t, c_t)
                ld_d = _logit_diff(donor_logits[v].detach().cpu(), d_t, c_t)
                ld_p = _logit_diff(patched_logits[v].detach().cpu(), d_t, c_t)

                for i, q in enumerate(quads):
                    sv_c = q.get("CLEAN")
                    sv_d = q.get(vop)
                    y_c = _target_id(sv_c, v)
                    y_d = _target_id(sv_d, v)
                    y_exp = _expected_factored_targets(sv_c, sv_d, patch_positions, span_map)[v]
                    y_p = patched_preds[v][i]
                    y_pred_c = clean_preds[v][i]

                    if y_pred_c == y_c:
                        n_clean_correct += 1
                    if y_p != y_c:
                        flipped_away_from_clean += 1
                    if y_d != y_c:
                        eligible_donor_change += 1
                        if y_p == y_d:
                            flipped_to_donor += 1
                        ld_clean_list.append(float(ld_c[i].item()))
                        ld_donor_list.append(float(ld_d[i].item()))
                        ld_patch_list.append(float(ld_p[i].item()))
                    else:
                        n_non_target_eligible += 1
                        if y_p != y_c:
                            non_target_corrupt += 1

                    if y_exp != y_c:
                        eligible_factored_change += 1
                        if y_p == y_exp:
                            flipped_to_factored += 1

                # Normalized indirect effect (logit-diff recovery) on eligible donor-flip items
                nie: float | None = None
                mean_ld_delta: float | None = None
                if ld_clean_list:
                    mc = _safe_mean(ld_clean_list)
                    md = _safe_mean(ld_donor_list)
                    mp = _safe_mean(ld_patch_list)
                    mean_ld_delta = ensure_finite_float(mp - mc)
                    if abs(md - mc) > 1e-4:
                        nie = ensure_finite_float((mp - mc) / (md - mc))

                cp_lo, cp_hi = clopper_pearson_two_sided(flipped_to_donor, eligible_donor_change)
                # Discordance against CLEAN baseline: patched matches factored target vs clean matches factored target
                n_pos_mc = 0
                n_neg_mc = 0
                for i, q in enumerate(quads):
                    sv_c = q.get("CLEAN")
                    sv_d = q.get(vop)
                    y_exp = _expected_factored_targets(sv_c, sv_d, patch_positions, span_map)[v]
                    if y_exp == _target_id(sv_c, v):
                        continue
                    p_hit = (patched_preds[v][i] == y_exp)
                    c_hit = (clean_preds[v][i] == y_exp)
                    if p_hit and not c_hit:
                        n_pos_mc += 1
                    elif c_hit and not p_hit:
                        n_neg_mc += 1

                var_stats[v] = {
                    "n_roots": n_roots,
                    "clean_correct_count": n_clean_correct,
                    "eligible_donor_change_count": eligible_donor_change,
                    "flipped_to_donor_count": flipped_to_donor,
                    "flip_to_donor_rate": _safe_ratio(float(flipped_to_donor), float(eligible_donor_change)),
                    "flip_to_donor_cp95_two_sided": [cp_lo, cp_hi],
                    "eligible_factored_change_count": eligible_factored_change,
                    "flipped_to_factored_count": flipped_to_factored,
                    "flip_to_factored_rate": _safe_ratio(float(flipped_to_factored), float(eligible_factored_change)),
                    "flip_away_from_clean_count": flipped_away_from_clean,
                    "flip_away_from_clean_rate": ensure_finite_float(flipped_away_from_clean / max(1, n_roots)),
                    "non_target_eligible_count": n_non_target_eligible,
                    "non_target_corrupt_count": non_target_corrupt,
                    "non_target_corrupt_rate": _safe_ratio(float(non_target_corrupt), float(n_non_target_eligible)),
                    "mean_logit_diff_delta": mean_ld_delta,
                    "normalized_indirect_effect": nie,
                    "mcnemar_factored_vs_clean": exact_mcnemar_test(n_pos_mc, n_neg_mc),
                }

            per_layer_res[str(lidx)] = {
                "layer_idx": lidx,
                "layer_type": layer_type_of(lidx),
                "exact_chain_consistency_count": chain_consistent,
                "exact_chain_consistency_rate": ensure_finite_float(chain_consistent / max(1, n_roots)),
                "by_var": var_stats,
            }

        # Peak causal layer for hop-1 (`a`) and hop-2 (`b`) under factored target
        peak_a = max(
            per_layer_res.values(),
            key=lambda r: (
                r["by_var"]["a"]["flip_to_factored_rate"] or 0.0,
                r["by_var"]["a"]["normalized_indirect_effect"] or -1e9,
            ),
        )
        peak_b = max(
            per_layer_res.values(),
            key=lambda r: (
                r["by_var"]["b"]["flip_to_factored_rate"] or 0.0,
                r["by_var"]["b"]["normalized_indirect_effect"] or -1e9,
            ),
        )
        by_view[vop] = {
            "donor_view": vop,
            "patch_site": patch_site,
            "patch_positions": list(patch_positions),
            "peak_layer_a": int(peak_a["layer_idx"]),
            "peak_layer_b": int(peak_b["layer_idx"]),
            "per_layer": per_layer_res,
        }

    return {
        "patch_site": patch_site,
        "patch_positions": list(patch_positions),
        "n_roots": n_roots,
        "clean_accuracy": {v: ensure_finite_float(clean_acc[v]) for v in TWO_HOP_VARS},
        "by_donor_view": by_view,
    }


def classify_circuit_probe_verdict(
    patching_report: Mapping[str, Any],
    *,
    min_t1_flip_rate: float = 0.70,
    min_chain_consistency: float = 0.85,
    max_non_target_corrupt: float = NON_TARGET_CORRUPT_ALERT_THRESH,
) -> dict[str, Any]:
    """Fail-closed mechanistic verdict separating grounded 2-hop circuits from memorizers/shortcuts."""
    t1_sec = patching_report["by_donor_view"].get("T1")
    if t1_sec is None:
        return {"status": "INCOMPLETE_MISSING_T1", "passed": False}

    # Evaluate at peak causal layer for variable `a`
    peak_l = str(t1_sec["peak_layer_a"])
    entry = t1_sec["per_layer"][peak_l]
    bv = entry["by_var"]

    a_flip = float(bv["a"]["flip_to_donor_rate"] or 0.0)
    s_flip = float(bv["s"]["flip_to_donor_rate"] or 0.0)
    r_flip = float(bv["r"]["flip_to_donor_rate"] or 0.0)
    l_flip = float(bv["L"]["flip_to_donor_rate"] or 0.0)
    b_corrupt = float(bv["b"]["non_target_corrupt_rate"] or 0.0)
    chain_ok = float(entry["exact_chain_consistency_rate"])

    t12_sec = patching_report["by_donor_view"].get("T1&T2")
    t12_factored_ok = True
    t12_b_leak = 0.0
    if t12_sec is not None and patching_report.get("patch_site") == "pos_a":
        e12 = t12_sec["per_layer"][str(t12_sec["peak_layer_a"])]
        bv12 = e12["by_var"]
        t12_b_leak = float(bv12["b"]["flip_to_donor_rate"] or 0.0)
        s12_fact = float(bv12["s"]["flip_to_factored_rate"] or 0.0)
        t12_factored_ok = (s12_fact >= min_t1_flip_rate and t12_b_leak <= max_non_target_corrupt)

    if a_flip < min_t1_flip_rate:
        status = "CIRCUIT_UNGROUNDED_OR_PRIOR_BOUND"
        passed = False
    elif chain_ok < min_chain_consistency or min(s_flip, r_flip, l_flip) < min_t1_flip_rate:
        status = "CIRCUIT_SHORTCUT_BROKEN_CHAIN"
        passed = False
    elif b_corrupt > max_non_target_corrupt or not t12_factored_ok:
        status = "CIRCUIT_ENTANGLED_OR_NON_SPECIFIC"
        passed = False
    else:
        status = "PASS_CAUSAL_FACTORED_TWO_HOP"
        passed = True

    return {
        "status": status,
        "passed": passed,
        "evaluated_layer_t1": int(peak_l),
        "t1_flip_a": ensure_finite_float(a_flip),
        "t1_flip_s": ensure_finite_float(s_flip),
        "t1_flip_r": ensure_finite_float(r_flip),
        "t1_flip_L": ensure_finite_float(l_flip),
        "t1_non_target_b_corrupt": ensure_finite_float(b_corrupt),
        "t1_chain_consistency": ensure_finite_float(chain_ok),
        "t12_pos_a_b_leak": ensure_finite_float(t12_b_leak),
    }


# ---------------------------------------------------------------------------
# End-to-End Mock Probe Orchestrator & CLI
# ---------------------------------------------------------------------------

def run_full_mock_probe(
    *,
    n_roots: int = 16,
    seed: int = 22100,
    circuit_mode: str = "grounded",
    d_model: int = 64,
    patch_layers: Sequence[int] = (3, 7, 11, 15, 19, 23, 27, 31),
) -> dict[str, Any]:
    """Run all 4 probes end-to-end on the deterministic 32-layer hybrid mock model."""
    span_map = TwoHopSpanMap()
    quads = build_two_hop_counterfactual_quads(n_roots=n_roots, seed=seed)
    model = HybridQwen35MockModel(d_model=d_model, span_map=span_map, circuit_mode=circuit_mode, seed=seed)

    # 1. Forward + backward for (a) gradient energy & (b) attn-grad attribution
    model.train()
    model.zero_grad(set_to_none=True)
    model.set_capture_attn(True)
    batch_clean = encode_quads_to_tensors(quads, "CLEAN", span_map, d_model=d_model)
    out_clean = model(batch_clean["inputs_embeds"], record_gdn_trajectory=True)
    loss = sum(F.cross_entropy(out_clean[v], batch_clean[v]) for v in TWO_HOP_VARS) / float(len(TWO_HOP_VARS))
    loss.backward()

    grad_profile = profile_model_gradient_energy(model.layers, source_label=f"mock_{circuit_mode}_autograd")

    attns = model.get_captured_attns()
    grad_attns = {lidx: w.grad for lidx, w in attns.items() if w.grad is not None}
    attn_attr = compute_attention_head_attribution(attns, span_map, grad_attn_by_layer=grad_attns)

    # Capture CLEAN GDN states & trajectories BEFORE head-ablation overwrites buffers!
    states_clean, trajs_clean = model.get_gdn_states(with_trajectory=True)

    # 2. Head ablation check on top-2 hop-1 and top-2 hop-2 attributed heads
    model.set_capture_attn(False)
    ablate_cands = []
    seen: set[tuple[int, int]] = set()
    for r in attn_attr["top_hop1_heads"][:2] + attn_attr["top_hop2_heads"][:2]:
        key = (int(r["layer_idx"]), int(r["head_idx"]))
        if key not in seen:
            seen.add(key)
            ablate_cands.append(key)
    head_ablation = compute_head_ablation_sensitivity(model, batch_clean, ablate_cands)

    # 3. (d) GDN recurrent state rank, trajectory & T1/T2 perturbation orthogonality
    states_by_view: dict[str, dict[int, torch.Tensor]] = {}
    model.eval()
    with torch.no_grad():
        for vop in CF_DONOR_VIEWS:
            bv = encode_quads_to_tensors(quads, vop, span_map, d_model=d_model)
            _ = model(bv["inputs_embeds"], record_gdn_trajectory=False)
            sv, _ = model.get_gdn_states(with_trajectory=False)
            states_by_view[vop] = sv
    gdn_probe = probe_gdn_recurrent_states(
        states_clean,
        states_by_view=states_by_view,
        trajectories_by_layer=trajs_clean,
        span_map=span_map,
    )

    # 4. (c) Causal activation patching (`pos_a` AND `pos_b` sites)
    patch_pos_a = run_causal_activation_patching(
        model, model.layers, quads, span_map, patch_layers=patch_layers, patch_site="pos_a"
    )
    patch_pos_b = run_causal_activation_patching(
        model, model.layers, quads, span_map, patch_layers=patch_layers, patch_site="pos_b"
    )
    verdict = classify_circuit_probe_verdict(patch_pos_a)

    payload: dict[str, Any] = {
        "spec_id": CIRCUIT_PROBE_SPEC_ID,
        "schema_version": CIRCUIT_PROBE_SCHEMA_VERSION,
        "mode": "mock_cpu",
        "circuit_mode": circuit_mode,
        "seed": int(seed),
        "n_roots": int(n_roots),
        "loss_clean": ensure_finite_float(float(loss.item())),
        "architecture": {
            "num_layers": QWEN35_4B_NUM_LAYERS,
            "full_attn_layers": list(QWEN35_4B_FULL_ATTN_LAYERS),
            "gdn_layers": list(QWEN35_4B_GDN_LAYERS),
            "partial_rotary_factor": QWEN35_4B_PARTIAL_ROTARY_FACTOR,
            "mamba_ssm_dtype": QWEN35_4B_MAMBA_SSM_DTYPE,
            "surrogate_d_model": int(d_model),
        },
        "gradient_energy_profile": grad_profile,
        "attention_head_attribution": attn_attr,
        "head_ablation_sensitivity": head_ablation,
        "causal_patching_pos_a": patch_pos_a,
        "causal_patching_pos_b": patch_pos_b,
        "gdn_state_rank_probe": gdn_probe,
        "verdict": verdict,
    }
    digest_bytes = json.dumps(payload, sort_keys=True, allow_nan=False).encode("utf-8")
    payload["report_sha256"] = hashlib.sha256(digest_bytes).hexdigest()
    assert_finite_json(payload)
    return payload


def _parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Qwen3.5-4B Track 1A 2-hop causal circuit probing suite")
    p.add_argument("--mock", action="store_true", help="Run deterministic CPU verification on 32-layer hybrid mock model")
    p.add_argument("--circuit-mode", choices=("grounded", "memorizer", "shortcut_suffix"), default="grounded")
    p.add_argument("--n-roots", type=int, default=16)
    p.add_argument("--seed", type=int, default=22100)
    p.add_argument("--receipt-json", type=str, default=None, help="Optional read-only training receipt JSON to profile")
    p.add_argument("--step-window", type=int, nargs=2, default=None, metavar=("START", "END"))
    p.add_argument("--out-json", type=str, default=None, help="Optional path to write pure-LF finite JSON report")
    return p.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = _parse_args(argv)
    torch.set_num_threads(1)

    if args.receipt_json:
        raw_text = Path(args.receipt_json).read_text(encoding="utf-8")
        receipt_obj = json.loads(raw_text)
        sw = (int(args.step_window[0]), int(args.step_window[1])) if args.step_window else None
        grad_prof = profile_receipt_gradient_energy(receipt_obj, step_window=sw, source_label="receipt_audit")
        payload: dict[str, Any] = {
            "spec_id": CIRCUIT_PROBE_SPEC_ID,
            "schema_version": CIRCUIT_PROBE_SCHEMA_VERSION,
            "mode": "receipt_audit",
            "step_window": list(sw) if sw is not None else None,
            "gradient_energy_profile": grad_prof,
        }
        assert_finite_json(payload)
        if args.out_json:
            write_finite_json_lf(Path(args.out_json), payload)
        summary = {
            "mode": "receipt_audit",
            "observed_layers": grad_prof["observed_layers"],
            "n_steps": grad_prof["n_steps"],
            "is_full_32_layer_profile": grad_prof["is_full_32_layer_profile"],
            "early_L3_L15_share_ros": grad_prof["early_cluster"]["energy_share_ratio_of_sums"],
            "early_L3_L15_share_mor": grad_prof["early_cluster"]["energy_share_mean_of_ratios"],
            "l7_over_l31_mean_norm": grad_prof["l7_over_l31"]["mean_norm_ratio"],
            "l7_over_l31_temporal_rms": grad_prof["l7_over_l31"]["temporal_rms_ratio"],
            "l7_over_l31_exceeds_10x_rms": grad_prof["l7_over_l31"]["exceeds_10x_rms"],
        }
        print(json.dumps(summary, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if not args.mock:
        raise SystemExit("Pass --mock for CPU verification or --receipt-json for read-only receipt profiling.")

    report = run_full_mock_probe(
        n_roots=int(args.n_roots),
        seed=int(args.seed),
        circuit_mode=str(args.circuit_mode),
    )
    if args.out_json:
        write_finite_json_lf(Path(args.out_json), report)

    gprof = report["gradient_energy_profile"]
    gdn_s = report["gdn_state_rank_probe"]["summary"]
    summary = {
        "spec_id": report["spec_id"],
        "mode": report["mode"],
        "circuit_mode": report["circuit_mode"],
        "n_roots": report["n_roots"],
        "verdict": report["verdict"],
        "l7_over_l31_temporal_rms": gprof["l7_over_l31"]["temporal_rms_ratio"],
        "early_L3_L15_energy_share": gprof["early_cluster"]["energy_share_ratio_of_sums"],
        "gdn_energy_share": gprof["by_layer_type"][LAYER_TYPE_GDN]["energy_share_ratio_of_sums"],
        "full_attn_energy_share": gprof["by_layer_type"][LAYER_TYPE_FA]["energy_share_ratio_of_sums"],
        "top_hop1_head": report["attention_head_attribution"]["top_hop1_heads"][0],
        "top_hop2_head": report["attention_head_attribution"]["top_hop2_heads"][0],
        "gdn_mean_shannon_erank": gdn_s["mean_clean_shannon_erank"],
        "gdn_mean_t1_vs_t2_principal_cos": gdn_s["mean_t1_vs_t2_principal_cos"],
        "report_sha256": report["report_sha256"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
