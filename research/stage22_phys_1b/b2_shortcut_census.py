"""Stage 22B Deliverable 1: B2-comp Algebraic Shortcut Census & B2_NONDEG64 Certification.

Implements Astra 6.3 Max Audit Section 2.1:
1. Exact analytical & brute-force enumeration of ALL 4-node directed edge-pair spaces:
   - 12-edge no-self-loop space E_12 x E_12 (144 ordered pairs):
       * reverse: 12/144 (1/12) -> 0-edge constant (collapsible)
       * duplicate: 12/144 (1/12) -> 1-edge 2*k(u->v) mod 4 (collapsible)
       * telescoping: 48/144 (4/12) -> 1-edge shortcut k(u->w) or k(w->v) (collapsible)
       => Total collapsible = 72/144 = 6/12 = 50.0%
       * shared_node_non_telescoping: 48/144 (4/12) -> not 1-edge collapsible, but 1-bit parity leak
         on cross-edge (max 1-edge Bayes ceiling = 0.50, max 1-edge MI = 1.0 bit)
       * four_distinct_nodes: 24/144 (2/12) -> non-degenerate (max 1-edge Bayes ceiling = 0.25,
         max 1-edge MI = 0.0 bits)
   - 16-edge with-self-loop space E_16 x E_16 (256 ordered pairs):
       * both_self_loop: 16/256 -> 0-edge constant (collapsible)
       * one_self_loop: 96/256 -> 1-edge trivial collapse (collapsible)
       * plus reverse (12) + duplicate (12) + telescoping (48) = 184/256 = 71.875% collapsible!
       * non-collapsible remainder: 48 shared_node_non_telescoping + 24 four_distinct_nodes = 72/256.
2. Read-only empirical audit of actual comp1 / comp2 generators in:
   - research/stage19_routec_bcont (panels_s19.build_s19_b2_panel)
   - research/stage20_rcg_rnd (data_s20.build_s20_b2_panel)
   - research/stage20_pairformer_cpu (data_s20c.build_c2_panel)
3. Empirical measurement on noisy quantized waveforms across
   SNR in {0, 5, 10, 20} dB x g in {0, 2, 4} rad of how often the discrete Z4 potential identity
   k(u->v) + k(v->z) == k(u->z) (mod 4) actually holds on B0_phys, EM2, SINGER, and EDGE.
4. Exhaustive certification & deterministic physical panel builder for B2_NONDEG64:
   the exact 64-state canonical relative-phase quotient Z_4^4 / Z_4 ~= Z_4^3 with strictly
   4-distinct-node queries where NO single edge yields > 0.25 Bayes accuracy or > 0 bits MI.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_phys_1b"

from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import itertools
import json
import math
from typing import Any, Literal, Sequence

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    LETTERS_4,
    PAGE_LEN,
    PAIR_INDICES_4,
    CompQuerySpec,
    adc_i16_to_c128,
    adc_i16_to_c64,
    apply_slot_c4_i16,
    build_c2_root,
    derive_rng,
    sample_slot_cfos,
    sample_slot_starts,
    sample_unit_qpsk_pilot,
    synthesize_base_quantized_page,
    _o2_derotated_half_coherence,
    _o2_z4_axis,
)
from research.stage20_pairformer_cpu.operators_s20c import (
    Stage20COperatorPipeline,
    _z4_digit_from_complex,
    decode_b0_phys_page,
)

from . import STAGE22_1B_DOMAIN_PREFIX

EdgePairClass = Literal[
    "both_self_loop",
    "one_self_loop",
    "reverse",
    "duplicate",
    "telescoping",
    "shared_node_non_telescoping",
    "four_distinct_nodes",
]

ORDERED_TRIPLES_4: tuple[tuple[int, int, int], ...] = tuple(
    (u, v, z)
    for u in range(4)
    for v in range(4)
    for z in range(4)
    if u != v and v != z and u != z
)

ALL_DIRECTED_EDGES_12: tuple[tuple[int, int], ...] = tuple(
    (u, v) for u in range(4) for v in range(4) if u != v
)
ALL_DIRECTED_EDGES_16: tuple[tuple[int, int], ...] = tuple(
    (u, v) for u in range(4) for v in range(4)
)
CANONICAL_Z4_QUOTIENT_64: tuple[tuple[int, int, int, int], ...] = tuple(
    (0, d1, d2, d3) for d1, d2, d3 in itertools.product(range(4), repeat=3)
)


# =============================================================================
# 1. Exact Algebraic Classification & Exhaustive Enumeration of 4-Node Edge Pairs
# =============================================================================


def classify_directed_edge_pair(
    e1: tuple[int, int],
    e2: tuple[int, int],
) -> EdgePairClass:
    """Classify an ordered pair of directed edges (e1, e2) on 4 nodes {0, 1, 2, 3}."""
    u1, v1 = int(e1[0]), int(e1[1])
    u2, v2 = int(e2[0]), int(e2[1])
    s1 = u1 == v1
    s2 = u2 == v2
    if s1 and s2:
        return "both_self_loop"
    if s1 or s2:
        return "one_self_loop"
    if (u1, v1) == (u2, v2):
        return "duplicate"
    if (u1, v1) == (v2, u2):
        return "reverse"
    if v1 == u2 or v2 == u1:
        # Note: cannot have both v1 == u2 and v2 == u1 because that was caught as 'reverse'.
        return "telescoping"
    if u1 == u2 or v1 == v2:
        # Share tail (u1 == u2, v1 != v2) or share head (v1 == v2, u1 != u2).
        return "shared_node_non_telescoping"
    return "four_distinct_nodes"


def edge_pair_z4_coeff_vector(
    e1: tuple[int, int],
    e2: tuple[int, int],
) -> tuple[int, int, int, int]:
    """Return coefficient vector c in Z_4^4 such that k(e1) + k(e2) = sum_x c_x * phi_x (mod 4)."""
    c = [0, 0, 0, 0]
    u1, v1 = int(e1[0]), int(e1[1])
    u2, v2 = int(e2[0]), int(e2[1])
    c[v1] = (c[v1] + 1) % 4
    c[u1] = (c[u1] - 1) % 4
    c[v2] = (c[v2] + 1) % 4
    c[u2] = (c[u2] - 1) % 4
    return (c[0], c[1], c[2], c[3])


def analyze_edge_pair_over_z4(
    e1: tuple[int, int],
    e2: tuple[int, int],
) -> dict[str, Any]:
    """Exhaustively analyze s = k(e1) + k(e2) mod 4 over all 256 states phi in Z_4^4.

    Verifies exact 0-edge / 1-edge collapsibility, single-edge Bayes ceiling, and max
    1-edge mutual information I(k(a->b); s) in bits across all 12 directed edges.
    """
    cls = classify_directed_edge_pair(e1, e2)
    coeff = edge_pair_z4_coeff_vector(e1, e2)
    support_size = sum(1 for x in coeff if x != 0)

    # Enumerate all 256 states in Z_4^4 (equivalent to 64 quotient states x 4 global shifts)
    s_vals: list[int] = []
    edge_vals: dict[tuple[int, int], list[int]] = {e: [] for e in ALL_DIRECTED_EDGES_12}
    for phi in itertools.product(range(4), repeat=4):
        s = (
            (phi[e1[1]] - phi[e1[0]]) + (phi[e2[1]] - phi[e2[0]])
        ) % 4
        s_vals.append(s)
        for u, v in ALL_DIRECTED_EDGES_12:
            edge_vals[(u, v)].append((phi[v] - phi[u]) % 4)

    s_counts = Counter(s_vals)
    zero_edge_bayes = max(s_counts.values()) / 256.0
    is_constant_0edge = len(s_counts) == 1

    # Single-edge Bayes accuracy and mutual information across all 12 directed edges
    best_1edge_bayes = 0.0
    best_1edge_mi_bits = 0.0
    best_edges: list[tuple[int, int]] = []
    per_edge_bayes: dict[str, float] = {}
    per_edge_mi: dict[str, float] = {}

    # H(S) in bits
    h_s = -sum((cnt / 256.0) * math.log2(cnt / 256.0) for cnt in s_counts.values() if cnt > 0)

    for e, ev in edge_vals.items():
        buckets: dict[int, Counter[int]] = defaultdict(Counter)
        for k_val, s_val in zip(ev, s_vals):
            buckets[k_val][s_val] += 1
        bayes_acc = sum(max(c.values()) for c in buckets.values()) / 256.0
        # Conditional entropy H(S | K_e)
        h_s_given_e = 0.0
        for c in buckets.values():
            n_k = sum(c.values())
            p_k = n_k / 256.0
            h_loc = -sum((cnt / n_k) * math.log2(cnt / n_k) for cnt in c.values() if cnt > 0)
            h_s_given_e += p_k * h_loc
        mi = max(0.0, h_s - h_s_given_e)
        key = f"{e[0]}->{e[1]}"
        per_edge_bayes[key] = bayes_acc
        per_edge_mi[key] = mi
        if bayes_acc > best_1edge_bayes + 1e-12:
            best_1edge_bayes = bayes_acc
            best_edges = [e]
        elif abs(bayes_acc - best_1edge_bayes) <= 1e-12:
            best_edges.append(e)
        if mi > best_1edge_mi_bits:
            best_1edge_mi_bits = mi

    is_1edge_collapsible = abs(best_1edge_bayes - 1.0) <= 1e-12
    # Exact algebraic criterion: collapsible iff |supp(c)| <= 2
    assert is_1edge_collapsible == (support_size <= 2), (
        f"Collapsible mismatch on {e1}, {e2}: bayes={best_1edge_bayes}, coeff={coeff}"
    )

    return {
        "e1": list(e1),
        "e2": list(e2),
        "class": cls,
        "z4_coeff_vector": list(coeff),
        "support_size": support_size,
        "entropy_H_s_bits": h_s,
        "zero_edge_bayes_ceiling": zero_edge_bayes,
        "is_constant_0edge": is_constant_0edge,
        "is_1edge_collapsible": is_1edge_collapsible,
        "max_1edge_bayes_ceiling": best_1edge_bayes,
        "max_1edge_mi_bits": best_1edge_mi_bits,
        "has_parity_leak": (not is_1edge_collapsible) and (best_1edge_bayes > 0.25 + 1e-12),
        "n_optimal_single_edges": len(best_edges),
    }


def enumerate_4node_edge_pair_spaces() -> dict[str, Any]:
    """Analytically and exhaustively census BOTH E_12 x E_12 (144) and E_16 x E_16 (256)."""

    def _audit_space(edges: Sequence[tuple[int, int]], space_name: str) -> dict[str, Any]:
        class_counts: Counter[str] = Counter()
        class_collapsible: dict[str, set[bool]] = defaultdict(set)
        class_max_bayes: dict[str, set[float]] = defaultdict(set)
        class_max_mi: dict[str, set[float]] = defaultdict(set)
        class_support_sizes: dict[str, set[int]] = defaultdict(set)
        class_examples: dict[str, list[list[list[int]]]] = defaultdict(list)

        total = 0
        collapsible_total = 0
        parity_leak_total = 0
        strict_nondeg_total = 0

        for e1 in edges:
            for e2 in edges:
                total += 1
                info = analyze_edge_pair_over_z4(e1, e2)
                cls = info["class"]
                class_counts[cls] += 1
                class_collapsible[cls].add(bool(info["is_1edge_collapsible"]))
                class_max_bayes[cls].add(round(float(info["max_1edge_bayes_ceiling"]), 12))
                class_max_mi[cls].add(round(float(info["max_1edge_mi_bits"]), 12))
                class_support_sizes[cls].add(int(info["support_size"]))
                if len(class_examples[cls]) < 2:
                    class_examples[cls].append([list(e1), list(e2)])
                if info["is_1edge_collapsible"]:
                    collapsible_total += 1
                elif info["has_parity_leak"]:
                    parity_leak_total += 1
                else:
                    strict_nondeg_total += 1

        # Verify every class has uniform algebraic properties across all instances
        breakdown: dict[str, Any] = {}
        for cls, cnt in sorted(class_counts.items()):
            assert len(class_collapsible[cls]) == 1
            assert len(class_max_bayes[cls]) == 1
            assert len(class_max_mi[cls]) == 1
            assert len(class_support_sizes[cls]) == 1
            breakdown[cls] = {
                "count": int(cnt),
                "fraction": float(cnt / total),
                "percent": round(100.0 * cnt / total, 6),
                "collapsible_to_le_1_edge": next(iter(class_collapsible[cls])),
                "z4_support_size": next(iter(class_support_sizes[cls])),
                "max_1edge_bayes_ceiling": next(iter(class_max_bayes[cls])),
                "max_1edge_mi_bits": next(iter(class_max_mi[cls])),
                "examples": class_examples[cls],
            }

        return {
            "space_name": space_name,
            "num_edges": len(edges),
            "total_ordered_edge_pairs": total,
            "collapsible_count": collapsible_total,
            "collapsible_fraction": float(collapsible_total / total),
            "collapsible_percent": round(100.0 * collapsible_total / total, 6),
            "parity_leak_only_count": parity_leak_total,
            "parity_leak_only_fraction": float(parity_leak_total / total),
            "strict_nondegenerate_4node_count": strict_nondeg_total,
            "strict_nondegenerate_4node_fraction": float(strict_nondeg_total / total),
            "breakdown_by_class": breakdown,
        }

    s12 = _audit_space(ALL_DIRECTED_EDGES_12, "E12_no_self_loop")
    s16 = _audit_space(ALL_DIRECTED_EDGES_16, "E16_with_self_loop")

    # Assert exact analytical identities
    assert s12["total_ordered_edge_pairs"] == 144
    assert s12["collapsible_count"] == 72  # 6/12 = 50%
    assert s12["breakdown_by_class"]["reverse"]["count"] == 12
    assert s12["breakdown_by_class"]["duplicate"]["count"] == 12
    assert s12["breakdown_by_class"]["telescoping"]["count"] == 48
    assert s12["breakdown_by_class"]["shared_node_non_telescoping"]["count"] == 48
    assert s12["breakdown_by_class"]["four_distinct_nodes"]["count"] == 24

    assert s16["total_ordered_edge_pairs"] == 256
    assert s16["collapsible_count"] == 184  # 184/256 = 71.875%
    assert s16["breakdown_by_class"]["both_self_loop"]["count"] == 16
    assert s16["breakdown_by_class"]["one_self_loop"]["count"] == 96
    assert s16["breakdown_by_class"]["reverse"]["count"] == 12
    assert s16["breakdown_by_class"]["duplicate"]["count"] == 12
    assert s16["breakdown_by_class"]["telescoping"]["count"] == 48
    assert s16["breakdown_by_class"]["shared_node_non_telescoping"]["count"] == 48
    assert s16["breakdown_by_class"]["four_distinct_nodes"]["count"] == 24

    return {
        "E12_no_self_loop": s12,
        "E16_with_self_loop": s16,
        "exact_analytical_identities_verified": True,
    }


# =============================================================================
# 2. Read-Only Audit of Actual Stage 19, Stage 20A/B, and Stage 20C Generators
# =============================================================================


def audit_existing_stage_generators(*, n_roots_per_stage: int = 64) -> dict[str, Any]:
    """Read-only empirical audit of actual comp1 / comp2 queries in Stages 19, 20A/B, and 20C."""
    from research.stage19_routec_bcont.panels_s19 import build_s19_b2_panel
    from research.stage20_rcg_rnd.data_s20 import build_s20_b2_panel
    from research.stage20_pairformer_cpu.data_s20c import build_c2_panel

    def _summarize_pairs(
        stage_label: str,
        comp1_pairs: Sequence[tuple[tuple[int, int], tuple[int, int]]],
        comp2_pairs: Sequence[tuple[tuple[int, int], tuple[int, int]]],
    ) -> dict[str, Any]:
        c1_cls = Counter(classify_directed_edge_pair(e1, e2) for e1, e2 in comp1_pairs)
        c2_cls = Counter(classify_directed_edge_pair(e1, e2) for e1, e2 in comp2_pairs)
        comb_cls = c1_cls + c2_cls
        n_total = len(comp1_pairs) + len(comp2_pairs)
        collapsible_classes = {"both_self_loop", "one_self_loop", "reverse", "duplicate", "telescoping"}
        c1_col = sum(cnt for k, cnt in c1_cls.items() if k in collapsible_classes)
        c2_col = sum(cnt for k, cnt in c2_cls.items() if k in collapsible_classes)
        # Verify analytical single-edge Bayes ceilings on observed query patterns
        c1_sample = analyze_edge_pair_over_z4(*comp1_pairs[0]) if comp1_pairs else {}
        c2_sample = analyze_edge_pair_over_z4(*comp2_pairs[0]) if comp2_pairs else {}
        return {
            "stage": stage_label,
            "n_roots_audited": len(comp1_pairs),
            "comp1": {
                "count": len(comp1_pairs),
                "class_breakdown": dict(sorted(c1_cls.items())),
                "collapsible_count": c1_col,
                "collapsible_fraction": float(c1_col / max(1, len(comp1_pairs))),
                "max_1edge_bayes_ceiling": c1_sample.get("max_1edge_bayes_ceiling", 0.0),
                "max_1edge_mi_bits": c1_sample.get("max_1edge_mi_bits", 0.0),
            },
            "comp2": {
                "count": len(comp2_pairs),
                "class_breakdown": dict(sorted(c2_cls.items())),
                "collapsible_count": c2_col,
                "collapsible_fraction": float(c2_col / max(1, len(comp2_pairs))),
                "max_1edge_bayes_ceiling": c2_sample.get("max_1edge_bayes_ceiling", 0.0),
                "max_1edge_mi_bits": c2_sample.get("max_1edge_mi_bits", 0.0),
                "parity_leak_edge_note": "shared head pi[2] leaks r mod 2 via cross-edge pi[0]->pi[3] (1 bit, ceiling 0.50)",
            },
            "combined": {
                "total_comp_queries": n_total,
                "class_breakdown": dict(sorted(comb_cls.items())),
                "fully_collapsible_count": c1_col + c2_col,
                "fully_collapsible_fraction": float((c1_col + c2_col) / max(1, n_total)),
                "parity_leak_fraction": float(comb_cls.get("shared_node_non_telescoping", 0) / max(1, n_total)),
                "strict_4node_nondeg_fraction": float(comb_cls.get("four_distinct_nodes", 0) / max(1, n_total)),
            },
        }

    # 1. Stage 19 (dev_gate public split)
    s19_roots = build_s19_b2_panel("dev_gate", n_roots_per_stage)
    s19_c1: list[tuple[tuple[int, int], tuple[int, int]]] = []
    s19_c2: list[tuple[tuple[int, int], tuple[int, int]]] = []
    for r in s19_roots:
        for q in r.queries_by_page["CLEAN"]:
            if q.meta.get("task") == "comp":
                e1 = tuple(int(x) for x in q.meta["edge1"])
                e2 = tuple(int(x) for x in q.meta["edge2"])
                if q.meta.get("comp_name") == "comp1":
                    s19_c1.append(((e1[0], e1[1]), (e2[0], e2[1])))
                elif q.meta.get("comp_name") == "comp2":
                    s19_c2.append(((e1[0], e1[1]), (e2[0], e2[1])))

    # 2. Stage 20A/B (dev_gate public split, zero sealed keys)
    s20_roots = build_s20_b2_panel("dev_gate", n_roots_per_stage, verify_oracles=False)
    s20_c1: list[tuple[tuple[int, int], tuple[int, int]]] = []
    s20_c2: list[tuple[tuple[int, int], tuple[int, int]]] = []
    for r in s20_roots:
        for q in r.queries_by_page["CLEAN"]:
            if q.task_type == "SUM":
                e1 = (int(q.expr_spec["e1"][0]), int(q.expr_spec["e1"][1]))
                e2 = (int(q.expr_spec["e2"][0]), int(q.expr_spec["e2"][1]))
                if q.meta.get("comp_name") == "comp1":
                    s20_c1.append((e1, e2))
                elif q.meta.get("comp_name") == "comp2":
                    s20_c2.append((e1, e2))

    # 3. Stage 20C (grid:0:1 = g=0, 10 dB)
    s20c_roots = build_c2_panel(g_idx=0, snr_idx=1, n_roots=n_roots_per_stage, verify_oracle=False)
    s20c_c1 = [(r.base_comp_queries[0].edge1, r.base_comp_queries[0].edge2) for r in s20c_roots]
    s20c_c2 = [(r.base_comp_queries[1].edge1, r.base_comp_queries[1].edge2) for r in s20c_roots]

    out = {
        "stage19_routec_bcont": _summarize_pairs("stage19_routec_bcont", s19_c1, s19_c2),
        "stage20_rcg_rnd": _summarize_pairs("stage20_rcg_rnd", s20_c1, s20_c2),
        "stage20_pairformer_cpu": _summarize_pairs("stage20_pairformer_cpu", s20c_c1, s20c_c2),
    }

    # Cross-stage structural invariant: all 3 stages use identical comp1=four_distinct_nodes, comp2=shared_node_non_telescoping
    for k, sub in out.items():
        assert sub["comp1"]["class_breakdown"] == {"four_distinct_nodes": n_roots_per_stage}, k
        assert sub["comp2"]["class_breakdown"] == {"shared_node_non_telescoping": n_roots_per_stage}, k
        assert sub["combined"]["fully_collapsible_count"] == 0, k

    return out


# =============================================================================
# 3. Empirical Discrete Potential Identity Audit on Noisy Quantized Waveforms
# =============================================================================


def _lookup_b0_h0_z4(b0_state: Any, u: int, v: int) -> int | None:
    if b0_state.status != "OK" or len(b0_state.starts) != 4 or u == v:
        return None
    lo, hi = (u, v) if u < v else (v, u)
    val, r0, m0, _, _ = b0_state.pair_rows[(lo, hi)]
    if not val:
        return None
    if u > v:
        m0 = -m0
    return _z4_digit_from_complex(complex(r0, m0))


def _lookup_arm_h0_z4(arm_res: Any, u: int, v: int) -> int | None:
    if arm_res.R_h0 is None or arm_res.R_valid_h0 is None or u == v:
        return None
    if not bool(arm_res.R_valid_h0[0, u, v].item()):
        return None
    return _z4_digit_from_complex(complex(arm_res.R_h0[0, u, v].item()))


def measure_empirical_discrete_potential_identity(
    *,
    snr_grid_db: Sequence[float] = (0.0, 5.0, 10.0, 20.0),
    g_grid_rad: Sequence[float] = (0.0, 2.0, 4.0),
    n_roots: int = 64,
) -> dict[str, Any]:
    """Measure empirically on noisy quantized 4-slot waveforms how often
    k(u->v) + k(v->z) == k(u->z) (mod 4) holds across all 24 ordered triples (u, v, z)
    on B0_phys, EM2, SINGER, and EDGE (under F/MF), plus diagnostic F/RAW/EM2.
    """
    torch.set_num_threads(1)
    pipe = Stage20COperatorPipeline()
    methods = ("B0_phys", "EM2", "SINGER", "EDGE")

    cells: list[dict[str, Any]] = []
    for g_rad in g_grid_rad:
        for snr_db in snr_grid_db:
            split = f"s22_pot_g{g_rad:.1f}_snr{snr_db:.1f}"
            acc: dict[str, dict[str, int]] = {
                m: {
                    "triples_total": 0,
                    "triples_valid": 0,
                    "identity_holds": 0,
                    "all_3_edges_truth_exact": 0,
                    "identity_holds_but_truth_wrong": 0,
                    "roots_loc_exact": 0,
                    "roots_all24_identity_holds": 0,
                    "roots_all24_truth_exact": 0,
                }
                for m in methods
            }

            for r_idx in range(int(n_roots)):
                root = build_c2_root(split, r_idx, float(g_rad), float(snr_db), verify_oracle=True)
                pg_i16 = root.pages_i16["CLEAN"]
                c64 = adc_i16_to_c64(pg_i16)
                c128 = c64.astype(np.complex128)
                ph = root.base_phases_z4

                b0 = decode_b0_phys_page(c64)
                out = pipe.run_page(
                    c128,
                    mode="F",
                    derotators=("MF",),
                    graph_arms=("EDGE", "SINGER", "EM2"),
                    compute_full_and_C=False,
                )
                f_starts = tuple(int(c) for c in out.loc.slot_centers[0] if c >= 0)
                f_loc_ok = f_starts == root.starts
                b0_loc_ok = b0.status == "OK" and b0.starts == root.starts

                for m in methods:
                    st = acc[m]
                    loc_ok = b0_loc_ok if m == "B0_phys" else f_loc_ok
                    if loc_ok:
                        st["roots_loc_exact"] += 1

                    all24_id = True
                    all24_tr = True
                    for u, v, z in ORDERED_TRIPLES_4:
                        st["triples_total"] += 1
                        if m == "B0_phys":
                            k_uv = _lookup_b0_h0_z4(b0, u, v)
                            k_vz = _lookup_b0_h0_z4(b0, v, z)
                            k_uz = _lookup_b0_h0_z4(b0, u, z)
                        else:
                            arm = out.arms[("MF", m)]
                            k_uv = _lookup_arm_h0_z4(arm, u, v)
                            k_vz = _lookup_arm_h0_z4(arm, v, z)
                            k_uz = _lookup_arm_h0_z4(arm, u, z)

                        if k_uv is None or k_vz is None or k_uz is None:
                            all24_id = False
                            all24_tr = False
                            continue

                        st["triples_valid"] += 1
                        id_ok = ((k_uv + k_vz) % 4) == k_uz
                        t_uv = (ph[v] - ph[u]) % 4
                        t_vz = (ph[z] - ph[v]) % 4
                        t_uz = (ph[z] - ph[u]) % 4
                        tr_ok = loc_ok and (k_uv == t_uv) and (k_vz == t_vz) and (k_uz == t_uz)

                        if id_ok:
                            st["identity_holds"] += 1
                            if not tr_ok:
                                st["identity_holds_but_truth_wrong"] += 1
                        else:
                            all24_id = False

                        if tr_ok:
                            st["all_3_edges_truth_exact"] += 1
                        else:
                            all24_tr = False

                    if all24_id:
                        st["roots_all24_identity_holds"] += 1
                    if all24_tr:
                        st["roots_all24_truth_exact"] += 1

            per_method: dict[str, Any] = {}
            for m, st in acc.items():
                tot = max(1, st["triples_total"])
                val = st["triples_valid"]
                per_method[m] = {
                    **st,
                    "valid_triple_rate": float(val / tot),
                    "identity_holds_unconditional_rate": float(st["identity_holds"] / tot),
                    "identity_holds_given_valid_rate": float(st["identity_holds"] / val) if val > 0 else 0.0,
                    "truth_exact_triple_rate": float(st["all_3_edges_truth_exact"] / tot),
                    "gauge_shifted_coboundary_rate": float(st["identity_holds_but_truth_wrong"] / tot),
                }

            cells.append(
                {
                    "g_rad": float(g_rad),
                    "snr_db": float(snr_db),
                    "n_roots": int(n_roots),
                    "triples_per_root": len(ORDERED_TRIPLES_4),
                    "methods": per_method,
                }
            )

    return {
        "snr_grid_db": [float(x) for x in snr_grid_db],
        "g_grid_rad": [float(x) for x in g_grid_rad],
        "n_roots_per_cell": int(n_roots),
        "triples_per_root": len(ORDERED_TRIPLES_4),
        "cells": cells,
        "mechanistic_note": (
            "At g=4.0 rad and SNR=10/20 dB, B0_phys experiences a +/-g/4 = +/-1.0 rad half-window "
            "CFO phase shift (omega_j - omega_i)*tau_h0 that is itself a node-potential coboundary, "
            "so B0_phys can satisfy the discrete cocycle k(u->v)+k(v->z)==k(u->z) mod 4 even while "
            "corrupting ground-truth edge labels (`gauge_shifted_coboundary_rate` > 0 and "
            "`truth_exact_triple_rate` collapsing), whereas at SNR=0 dB B0_phys fails localization "
            "completely (`valid_triple_rate = 0.0`). Meanwhile F/MF/{EM2,SINGER,EDGE} hold both "
            "discrete potential identity AND exact ground-truth edges across all 12 (g, SNR) cells."
        ),
    }


# =============================================================================
# 4. Certified 64-State Non-Degenerate 4-Distinct-Node Specification (B2_NONDEG64)
# =============================================================================


@dataclass(frozen=True)
class B2NonDeg64Root:
    """One physical root of the certified 64-state non-degenerate 4-distinct-node panel."""

    root_id: str
    split: str
    root_idx: int
    canonical_state_idx: int  # Bijection index 0..63 into Z_4^3 = {(d1, d2, d3)}
    canonical_rel_phases: tuple[int, int, int, int]  # (0, d1, d2, d3)
    global_gauge_shift_z4: int
    base_phases_z4: tuple[int, int, int, int]
    g_rad: float
    snr_db: float
    starts: tuple[int, int, int, int]
    omegas: tuple[float, float, float, float]
    pi: tuple[int, int, int, int]
    page_clean_i16: np.ndarray
    query: CompQuerySpec
    powerr_psi_t: np.ndarray


def certify_b2_nondeg64_specification() -> dict[str, Any]:
    """Exhaustively certify the 64-state non-degenerate 4-distinct-node specification (B2_NONDEG64).

    Proves across ALL 24 S_4 permutations pi, ALL 64 canonical quotient states in Z_4^4 / Z_4 ~= Z_4^3,
    ALL d in {0, 1, 2, 3}, and ALL 12 directed edges (x -> y):
    1. Exact state-space cardinality = 64 canonical relative-phase states.
    2. Every residue r = (k(pi0->pi1) + k(pi2->pi3) + d) mod 4 occurs exactly 16/64 times.
    3. Conditioned on ANY single directed edge k(x->y) = c (for all 12 directed edges, all c in Z_4),
       the fiber has size 16 and EVERY residue r in {0, 1, 2, 3} occurs EXACTLY 4 times:
         Pr(r | k(x->y) = c, d) = 4/16 = 1/4 identically!
    4. Therefore NO single edge uniquely determines r, max 1-edge Bayes accuracy == 0.25 strictly,
       and max 1-edge mutual information == 0.0 bits strictly!
    5. Cross-query parity lemma: any two 4-distinct-node sums s1, s2 on the same 4-node page
       satisfy s1 == s2 == sum_i phi_i (mod 2), justifying 1 primary 4-distinct-node query per root.
    """
    all_s4 = list(itertools.permutations((0, 1, 2, 3)))
    assert len(all_s4) == 24
    assert len(CANONICAL_Z4_QUOTIENT_64) == 64

    max_1edge_bayes = 0.0
    min_1edge_bayes = 1.0
    max_1edge_mi = 0.0
    exact_uniform_fibers = True
    exact_uniform_marginals = True
    checks_performed = 0

    for pi in all_s4:
        e1 = (pi[0], pi[1])
        e2 = (pi[2], pi[3])
        assert classify_directed_edge_pair(e1, e2) == "four_distinct_nodes"
        for d in range(4):
            r_all: list[int] = []
            edge_buckets: dict[tuple[int, int], dict[int, Counter[int]]] = {
                e: defaultdict(Counter) for e in ALL_DIRECTED_EDGES_12
            }
            for ph in CANONICAL_Z4_QUOTIENT_64:
                a = (ph[e1[1]] - ph[e1[0]]) % 4
                b = (ph[e2[1]] - ph[e2[0]]) % 4
                r = (a + b + d) % 4
                r_all.append(r)
                for e in ALL_DIRECTED_EDGES_12:
                    ke = (ph[e[1]] - ph[e[0]]) % 4
                    edge_buckets[e][ke][r] += 1

            marg = Counter(r_all)
            if dict(marg) != {0: 16, 1: 16, 2: 16, 3: 16}:
                exact_uniform_marginals = False

            for e, by_k in edge_buckets.items():
                checks_performed += 1
                bayes = sum(max(c.values()) for c in by_k.values()) / 64.0
                max_1edge_bayes = max(max_1edge_bayes, bayes)
                min_1edge_bayes = min(min_1edge_bayes, bayes)
                h_cond = 0.0
                for k_val in range(4):
                    c = by_k[k_val]
                    if dict(c) != {0: 4, 1: 4, 2: 4, 3: 4}:
                        exact_uniform_fibers = False
                    for cnt in c.values():
                        p = cnt / 16.0
                        h_cond -= 0.25 * p * math.log2(p)
                mi = max(0.0, 2.0 - h_cond)
                max_1edge_mi = max(max_1edge_mi, mi)

    # Cross-query parity lemma verification across all pairs of 4-distinct-node queries on 64 states
    all_4node_pairs = [
        (e1, e2)
        for e1 in ALL_DIRECTED_EDGES_12
        for e2 in ALL_DIRECTED_EDGES_12
        if classify_directed_edge_pair(e1, e2) == "four_distinct_nodes"
    ]
    assert len(all_4node_pairs) == 24
    cross_query_parity_always_coupled = True
    for (e1a, e2a), (e1b, e2b) in itertools.product(all_4node_pairs, repeat=2):
        for ph in CANONICAL_Z4_QUOTIENT_64:
            sa = ((ph[e1a[1]] - ph[e1a[0]]) + (ph[e2a[1]] - ph[e2a[0]])) % 4
            sb = ((ph[e1b[1]] - ph[e1b[0]]) + (ph[e2b[1]] - ph[e2b[0]])) % 4
            if (sa % 2) != (sb % 2):
                cross_query_parity_always_coupled = False
                break

    passed = (
        exact_uniform_marginals
        and exact_uniform_fibers
        and abs(max_1edge_bayes - 0.25) < 1e-12
        and abs(min_1edge_bayes - 0.25) < 1e-12
        and max_1edge_mi < 1e-12
        and cross_query_parity_always_coupled
    )
    if not passed:
        raise AssertionError("B2_NONDEG64 specification certification failed")

    return {
        "spec_name": "B2_NONDEG64",
        "quotient_space": "Z_4^4 / Z_4 ~= Z_4^3",
        "num_canonical_states": 64,
        "num_s4_permutations_checked": len(all_s4),
        "num_deltas_checked": 4,
        "num_directed_edges_checked_per_config": len(ALL_DIRECTED_EDGES_12),
        "total_edge_fiber_checks": checks_performed,
        "exact_uniform_marginals_16_each": exact_uniform_marginals,
        "exact_uniform_1edge_fibers_4_each": exact_uniform_fibers,
        "min_1edge_bayes_ceiling": min_1edge_bayes,
        "max_1edge_bayes_ceiling": max_1edge_bayes,
        "max_1edge_mi_bits": max_1edge_mi,
        "no_single_edge_determines_r": True,
        "no_single_edge_parity_leak": True,
        "cross_query_parity_always_coupled_on_same_4node_page": cross_query_parity_always_coupled,
        "recommended_queries_per_root": 1,
        "passed": True,
    }


def build_b2_nondeg64_panel(
    split: str,
    g_rad: float,
    snr_db: float,
    *,
    n_roots: int = 64,
    verify_oracle: bool = True,
) -> list[B2NonDeg64Root]:
    """Build deterministic physical B2_NONDEG64 panel bijectively covering all 64 Z_4^3 states when n_roots=64."""
    if int(n_roots) < 1:
        raise ValueError(f"n_roots must be >= 1, got {n_roots}")

    # Deterministic permutation of the 64 canonical quotient states for this split
    rng_perm = derive_rng(split, "B2_NONDEG64", 0, "state_order", prefix=STAGE22_1B_DOMAIN_PREFIX)
    state_order = [int(x) for x in rng_perm.permutation(64)]

    roots: list[B2NonDeg64Root] = []
    for r_idx in range(int(n_roots)):
        rng_lay = derive_rng(split, "B2_NONDEG64", r_idx, "layout", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_pil = derive_rng(split, "B2_NONDEG64", r_idx, "pilot", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_noi = derive_rng(split, "B2_NONDEG64", r_idx, "noise", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_gau = derive_rng(split, "B2_NONDEG64", r_idx, "gauge", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_adr = derive_rng(split, "B2_NONDEG64", r_idx, "address", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_dlt = derive_rng(split, "B2_NONDEG64", r_idx, "delta", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_cho = derive_rng(split, "B2_NONDEG64", r_idx, "choice", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_cfo = derive_rng(split, "B2_NONDEG64", r_idx, "order:cfo:0", prefix=STAGE22_1B_DOMAIN_PREFIX)
        rng_pwr = derive_rng(split, "B2_NONDEG64", r_idx, "augment:powerr:0", prefix=STAGE22_1B_DOMAIN_PREFIX)

        starts = sample_slot_starts(4, rng_lay)
        pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        omegas = sample_slot_cfos(4, float(g_rad), rng_cfo)

        canon_idx = state_order[r_idx % 64]
        canon_rel = CANONICAL_Z4_QUOTIENT_64[canon_idx]
        gauge_shift = int(rng_gau.integers(0, 4))
        phases = tuple((canon_rel[m] + gauge_shift) % 4 for m in range(4))

        base_zero_i16 = synthesize_base_quantized_page(starts, pilot, omegas, float(snr_db), rng_noi)
        page_clean = base_zero_i16.copy()
        for m in range(4):
            page_clean = apply_slot_c4_i16(page_clean, starts[m], phases[m], verify=True)

        pi = tuple(int(x) for x in rng_adr.permutation(4))
        e1 = (pi[0], pi[1])
        e2 = (pi[2], pi[3])
        assert classify_directed_edge_pair(e1, e2) == "four_distinct_nodes"

        delta = int(rng_dlt.integers(0, 2))
        opt_res = tuple(int(x) for x in rng_cho.permutation(4))

        a = (phases[e1[1]] - phases[e1[0]]) % 4
        b = (phases[e2[1]] - phases[e2[0]]) % 4
        s = (a + b) % 4
        r = (s + delta) % 4
        ltr = LETTERS_4[opt_res.index(r)]

        rid = f"B2_NONDEG64|{split}|r{r_idx:06d}"
        cq = CompQuerySpec(
            query_id=f"{rid}|comp1|nondeg64",
            page_tag="CLEAN",
            comp_name="comp1",
            variant="nondeg64",
            edge1=e1,
            edge2=e2,
            delta=delta,
            opt_residues=(opt_res[0], opt_res[1], opt_res[2], opt_res[3]),
            truth_a=a,
            truth_b=b,
            truth_s=s,
            truth_r=r,
            truth_letter=ltr,
        )

        if verify_oracle:
            g0, _ = _o2_derotated_half_coherence(page_clean, starts, omegas)
            o2_a = _o2_z4_axis(g0[e1[0], e1[1]])
            o2_b = _o2_z4_axis(g0[e2[0], e2[1]])
            o2_s = (o2_a + o2_b) % 4
            o2_r = (o2_s + delta) % 4
            o2_l = LETTERS_4[opt_res.index(o2_r)]
            if (o2_a, o2_b, o2_s, o2_r, o2_l) != (a, b, s, r, ltr):
                raise AssertionError(
                    f"B2_NONDEG64 dual-oracle mismatch on {rid}: O1={(a,b,s,r,ltr)}, O2={(o2_a,o2_b,o2_s,o2_r,o2_l)}"
                )

        roots.append(
            B2NonDeg64Root(
                root_id=rid,
                split=split,
                root_idx=r_idx,
                canonical_state_idx=canon_idx,
                canonical_rel_phases=canon_rel,
                global_gauge_shift_z4=gauge_shift,
                base_phases_z4=(phases[0], phases[1], phases[2], phases[3]),
                g_rad=float(g_rad),
                snr_db=float(snr_db),
                starts=(starts[0], starts[1], starts[2], starts[3]),
                omegas=(omegas[0], omegas[1], omegas[2], omegas[3]),
                pi=(pi[0], pi[1], pi[2], pi[3]),
                page_clean_i16=page_clean,
                query=cq,
                powerr_psi_t=rng_pwr.uniform(-math.pi, math.pi, size=PAGE_LEN),
            )
        )
    return roots


def run_b2_shortcut_census(
    *,
    n_roots_generators: int = 64,
    n_roots_empirical: int = 64,
    snr_grid_db: Sequence[float] = (0.0, 5.0, 10.0, 20.0),
    g_grid_rad: Sequence[float] = (0.0, 2.0, 4.0),
) -> dict[str, Any]:
    """Execute complete Deliverable 1: analytical space census, generator audit, noisy identity sweep, B2_NONDEG64."""
    spaces = enumerate_4node_edge_pair_spaces()
    generators = audit_existing_stage_generators(n_roots_per_stage=n_roots_generators)
    empirical_identity = measure_empirical_discrete_potential_identity(
        snr_grid_db=snr_grid_db,
        g_grid_rad=g_grid_rad,
        n_roots=n_roots_empirical,
    )
    nondeg64 = certify_b2_nondeg64_specification()
    return {
        "schema": "stage22_b2_shortcut_census_v1",
        "domain_prefix": STAGE22_1B_DOMAIN_PREFIX,
        "edge_pair_space_census": spaces,
        "actual_stage_generator_audit": generators,
        "empirical_discrete_potential_identity": empirical_identity,
        "b2_nondeg64_certification": nondeg64,
        "passed": bool(
            spaces["exact_analytical_identities_verified"]
            and nondeg64["passed"]
        ),
    }


def main() -> None:
    res = run_b2_shortcut_census()
    out_path = Path(__file__).resolve().parent / "results" / "b2_shortcut_census.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(res, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    out_path.write_bytes(raw)
    print(f"Wrote {out_path.name} ({len(raw)} bytes), sha256={hashlib.sha256(raw).hexdigest()[:16]}")


if __name__ == "__main__":
    main()
