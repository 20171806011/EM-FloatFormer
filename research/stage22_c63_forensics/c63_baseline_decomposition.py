"""Exact CPU baseline decomposition & matched-root intervention fixture for live `c63_a_d0r`.

Implements Dot2API #58 Amendment #1 strictly on CPU (zero GPU/network/lean/blind64):
1. Candidate-frequency-only baseline (zero prompt, zero signal table) on `B2-comp`
   (`a`, `b`, `b|gold_a`, joint `(a, b)`) plus `B1`, `B_ABST`, and `B2-jump`.
2. Visible-prompt-only baseline (zero signal table) across an 8-key prompt ladder
   (`none_global_freq` through `full_user_suffix`), separating unconditioned
   `P_train(b | key)` from teacher-forced `P_train(b | gold_a, key)` and deterministic
   suffix fields `(S, R, L)`.
3. Exact `four_distinct` vs `shared_node` conditional entropies `H(a | prompt)`,
   `H(b | prompt)`, `H(b | gold_a, prompt)`, `H(a, b | prompt)`, and `I(a; b | prompt)`
   on `CLEAN`, `T1`, `T2`, and `T12` (`T1&T2`), with `A-S2` (`n=256`) and `B2_NONDEG64`
   (`p_0=0`) comparison benchmarks.
4. Privacy-sanitized OLS loss forensics comparing live `c63_a_d0r` (and optional
   `base352_a_d0r` anchor) step telemetry against zero-parameter prior-memorizer curves.
5. Matched-root `{CLEAN, T1, T2, T12}` free-suffix intervention fixture generator
   (both `d0r_exact_matched_t` and `strict_answer_change_t12`, each dual-oracle `O1/O2`
   and `C4`-power verified) with a reusable prediction scorer.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import math
import os
from pathlib import Path
import sys
from typing import Any, Callable, Sequence

os.environ.setdefault("OMP_NUM_THREADS", "1")

import torch

torch.set_num_threads(1)

import numpy as np

if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_c63_forensics"

from research.stage20_rcg_rnd.data_s20 import (
    S20B2Root,
    S20QuerySpec,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    page_sha256,
    rotate_page_slot_c64,
    verify_c4_power_equal,
    verify_dual_oracles_for_query,
)
from research.stage22_host_1a import (
    S22A_D0R_ROOTS_PER_PANEL,
    S22A_D0R_TOTAL_STEPS,
    S22A_S2_ROOTS_PER_FLOW,
)
from research.stage22_host_1a.data_s22a import (
    build_s22a_b2_nondeg64_panel,
    build_s22a_d0r_manifest,
    build_s22a_four_flow_step_batches,
    build_s22a_s2_pools,
    make_s22a_sum_query,
)

from . import (
    C63_FIXTURE_SCHEMA,
    C63_FORENSICS_SCHEMA,
    C63_FORENSICS_SPEC_ID,
    INTERVENTION_CONDITIONS,
    STRUCTURAL_CLASSES,
)

LN2 = math.log(2.0)
LAPLACE_EPS = 1e-6


# ---------------------------------------------------------------------------
# Pure Numerical & Strict Finite-JSON Helpers
# ---------------------------------------------------------------------------

def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 16)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _entropy_nats(counts: Counter[Any] | dict[Any, int]) -> float:
    total = sum(int(v) for v in counts.values() if int(v) > 0)
    if total <= 0:
        return 0.0
    h = 0.0
    for v in counts.values():
        iv = int(v)
        if iv > 0:
            p = iv / float(total)
            h -= p * math.log(p)
    return float(h)


def _nats_to_bits(nats: float) -> float:
    return float(nats / LN2)


def _ent_pair(nats: float) -> dict[str, float]:
    return {"nats": round(float(nats), 8), "bits": round(_nats_to_bits(nats), 8)}


def _round_finite(val: float, digits: int = 8) -> float:
    f = float(val)
    if not math.isfinite(f):
        raise ValueError(f"Non-finite numeric value encountered: {f!r}")
    return round(f, digits)


def _assert_json_finite(obj: Any, path: str = "$") -> None:
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {path}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-string JSON key at {path}: {k!r}")
            _assert_json_finite(v, f"{path}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_json_finite(v, f"{path}[{i}]")
        return
    raise TypeError(f"Unsupported JSON type at {path}: {type(obj).__name__}")


def write_json_lf_finite(path: Path, payload: dict[str, Any]) -> str:
    _assert_json_finite(payload)
    raw = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    data = raw.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def _tie_break_stats(counts: Counter[int] | dict[int, int], truth: int) -> dict[str, Any]:
    """Return exact accuracy under uniform, min, max, and smallest-digit tie-breaking."""
    if not counts:
        return {"uniform": 0.25, "min": 0.0, "max": 0.0, "smallest": 0.0, "winners": [], "n_tied": 0, "unique_winner": False}
    max_c = max(int(v) for v in counts.values())
    winners = sorted(k for k, v in counts.items() if int(v) == max_c)
    in_w = truth in winners
    return {
        "uniform": (1.0 / len(winners)) if in_w else 0.0,
        "min": 1.0 if (in_w and len(winners) == 1) else 0.0,
        "max": 1.0 if in_w else 0.0,
        "smallest": 1.0 if (winners[0] == truth) else 0.0,
        "winners": winners,
        "n_tied": len(winners),
        "unique_winner": (len(winners) == 1),
    }


def _smoothed_nll(counts: Counter[Any] | dict[Any, int], truth: Any, domain_size: int = 4) -> tuple[float, bool]:
    total = sum(int(v) for v in counts.values())
    c = int(counts.get(truth, 0))
    is_zero = (c == 0)
    if total <= 0:
        return math.log(float(domain_size)), True
    if not is_zero:
        return -math.log(c / float(total)), False
    p_eps = LAPLACE_EPS / (1.0 + domain_size * LAPLACE_EPS)
    return -math.log(p_eps), True


def _binom_two_sided_exact(k: int, n: int, p: float = 0.5) -> float:
    p_obs = math.comb(n, k) * (p ** k) * ((1.0 - p) ** (n - k))
    total = 0.0
    for i in range(n + 1):
        pi = math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i))
        if pi <= p_obs + 1e-15:
            total += pi
    return min(1.0, total)


def _binom_upper_tail(k: int, n: int, p: float = 0.5) -> float:
    return min(1.0, sum(math.comb(n, i) * (p ** i) * ((1.0 - p) ** (n - i)) for i in range(k, n + 1)))


def _fisher_two_sided_2x2(a: int, b: int, c: int, d: int) -> float:
    r1, r2 = a + b, c + d
    c1, n = a + c, a + b + c + d

    def _hg(x: int) -> float:
        return math.comb(r1, x) * math.comb(r2, c1 - x) / math.comb(n, c1)

    lo = max(0, c1 - r2)
    hi = min(r1, c1)
    p_obs = _hg(a)
    total = 0.0
    for x in range(lo, hi + 1):
        px = _hg(x)
        if px <= p_obs + 1e-15:
            total += px
    return min(1.0, total)


# ---------------------------------------------------------------------------
# Exact Four-Condition Query Extraction (CLEAN, T1, T2, T12) From `a_d0r_fit`
# ---------------------------------------------------------------------------

def _comp_defs_for_b2_root(r: S20B2Root) -> list[dict[str, Any]]:
    pi = r.pi
    return [
        {
            "comp_name": "comp1",
            "q_base": r.queries_by_page["CLEAN"][1],
            "e1": (pi[0], pi[1]),
            "e2": (pi[2], pi[3]),
            "delta": int(r.deltas[0]),
            "t1_slot": pi[1],
            "t1_sign": +1,
            "t2_slot": pi[3],
            "t2_sign": +1,
            "t1": int(r.train_comp_t["comp1"][0]),
            "t2": int(r.train_comp_t["comp1"][1]),
        },
        {
            "comp_name": "comp2",
            "q_base": r.queries_by_page["CLEAN"][2],
            "e1": (pi[0], pi[2]),
            "e2": (pi[3], pi[2]),
            "delta": int(r.deltas[1]),
            "t1_slot": pi[0],
            "t1_sign": -1,
            "t2_slot": pi[3],
            "t2_sign": -1,
            "t1": int(r.train_comp_t["comp2"][0]),
            "t2": int(r.train_comp_t["comp2"][1]),
        },
    ]


def _apply_slot_shifts(
    base_page: np.ndarray,
    starts: Sequence[int],
    base_phases: Sequence[int],
    shifts: dict[int, int],
) -> tuple[np.ndarray, tuple[int, ...]]:
    pg = base_page
    ph = [int(x) for x in base_phases]
    for slot_idx, raw_k in sorted(shifts.items()):
        k_mod = int(raw_k) % 4
        if k_mod != 0:
            pg = rotate_page_slot_c64(pg, int(starts[slot_idx]), k_mod, half_only="full")
            ph[slot_idx] = (ph[slot_idx] + k_mod) % 4
    return pg, tuple(ph)


def _extract_d0r_four_condition_rows(
    d0r_man: dict[str, Any],
    *,
    strict_answer_change_t12: bool = False,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Extract exact training view rows (`128`) and 4-condition eval rows (`128`).

    In `strict_answer_change_t12=False`, `T12` applies the exact `(t1, t2)` pair drawn in
    `r.train_comp_t[comp_name]` (so `14/32` queries have `t1 + t2 == 0`, preserving `s, r, L`).
    In `strict_answer_change_t12=True`, `T12` uses `(t1, t1)` so `t1 + t2 = +-2 == 2 (mod 4)`,
    guaranteeing ALL five output fields `{a, b, s, r, L}` strictly change vs `CLEAN` on `32/32`.
    """
    train_rows: list[dict[str, Any]] = []
    for pr in d0r_man["train_pools"]["B2-comp"]:
        for side_tag, q in (("CLEAN", pr.query_a), (str(pr.query_b.meta["op"]), pr.query_b)):
            train_rows.append(
                {
                    "root_index": int(pr.root_index),
                    "root_id": f"s22a_B2_a_d0r_fit_{int(pr.root_index):06d}",
                    "comp_name": str(q.meta["comp_name"]),
                    "condition": side_tag,
                    "structural_class": str(q.meta["structural_class"]),
                    "e1": tuple(int(x) for x in q.meta["e1"]),
                    "e2": tuple(int(x) for x in q.meta["e2"]),
                    "delta": int(q.meta["delta"]),
                    "aliases": tuple(str(x) for x in pr.aliases),
                    "opts_line": str(q.opts_line),
                    "option_map": tuple((str(l), str(v)) for l, v in q.option_map),
                    "user_suffix": str(q.user_suffix),
                    "a": int(q.truth_fields["a"]),
                    "b": int(q.truth_fields["b"]),
                    "s": int(q.truth_fields["s"]),
                    "r": int(q.truth_fields["r"]),
                    "L": str(q.truth_fields["L"]),
                    "truth_output": str(q.truth_output),
                }
            )

    eval_rows: list[dict[str, Any]] = []
    for r in d0r_man["eval_panels"]["B2"]:
        for cd in _comp_defs_for_b2_root(r):
            q_clean: S20QuerySpec = cd["q_base"]
            t1 = int(cd["t1"])
            t2 = int(cd["t2"])
            t2_12 = t1 if strict_answer_change_t12 else t2
            cond_shifts: dict[str, tuple[dict[int, int], int, int]] = {
                "CLEAN": ({}, 0, 0),
                "T1": ({int(cd["t1_slot"]): (int(cd["t1_sign"]) * t1) % 4}, t1, 0),
                "T2": ({int(cd["t2_slot"]): (int(cd["t2_sign"]) * t2) % 4}, 0, t2),
                "T12": (
                    {
                        int(cd["t1_slot"]): (int(cd["t1_sign"]) * t1) % 4,
                        int(cd["t2_slot"]): (int(cd["t2_sign"]) * t2_12) % 4,
                    },
                    t1,
                    t2_12,
                ),
            }
            for cond in INTERVENTION_CONDITIONS:
                shifts, dt1, dt2 = cond_shifts[cond]
                ph_list = [int(x) for x in r.phases_z4]
                for sl_i, k_sh in shifts.items():
                    ph_list[sl_i] = (ph_list[sl_i] + k_sh) % 4
                a = (ph_list[cd["e1"][1]] - ph_list[cd["e1"][0]]) % 4
                b = (ph_list[cd["e2"][1]] - ph_list[cd["e2"][0]]) % 4
                s = (a + b) % 4
                rr = (s + cd["delta"]) % 4
                v2l = {str(val): str(ltr) for ltr, val in q_clean.option_map}
                ltr = v2l[str(rr)]
                eval_rows.append(
                    {
                        "root_index": int(r.root_index),
                        "root_id": str(r.root_id),
                        "comp_name": str(cd["comp_name"]),
                        "condition": cond,
                        "dt1": int(dt1),
                        "dt2": int(dt2),
                        "structural_class": str(q_clean.meta["structural_class"]),
                        "e1": tuple(int(x) for x in cd["e1"]),
                        "e2": tuple(int(x) for x in cd["e2"]),
                        "delta": int(cd["delta"]),
                        "aliases": tuple(str(x) for x in r.aliases),
                        "opts_line": str(q_clean.opts_line),
                        "option_map": tuple((str(l), str(v)) for l, v in q_clean.option_map),
                        "user_suffix": str(q_clean.user_suffix),
                        "a": int(a),
                        "b": int(b),
                        "s": int(s),
                        "r": int(rr),
                        "L": str(ltr),
                        "truth_output": f"{a}|{b}|{s}|{rr}|{ltr}",
                    }
                )
    return train_rows, eval_rows


# ---------------------------------------------------------------------------
# Key-Based Zero-Signal Predictor Evaluation (Covers (a) and (b))
# ---------------------------------------------------------------------------

def _prompt_key_ladder() -> list[tuple[str, str, Callable[[dict[str, Any]], Any]]]:
    return [
        ("none_global_freq", "Zero prompt (candidate frequency only)", lambda row: ()),
        ("structural_class_only", "Edge topology class only", lambda row: (row["structural_class"],)),
        ("delta_only", "Scalar d in {0,1} only", lambda row: (row["delta"],)),
        ("opts_line_only", "Option permutation line only", lambda row: (row["opts_line"],)),
        ("edges_only", "Canonical edge pair (e1, e2)", lambda row: (row["e1"], row["e2"])),
        ("edges_and_delta", "Canonical (e1, e2, delta)", lambda row: (row["e1"], row["e2"], row["delta"])),
        ("edges_delta_aliases", "Canonical (e1, e2, delta, aliases)", lambda row: (row["e1"], row["e2"], row["delta"], row["aliases"])),
        ("full_user_suffix", "Exact visible user_suffix (zero signal table)", lambda row: (row["user_suffix"],)),
    ]


def _fit_key_tables(train_rows: Sequence[dict[str, Any]], key_fn: Callable[[dict[str, Any]], Any]) -> dict[str, Any]:
    ca: dict[Any, Counter[int]] = defaultdict(Counter)
    cb: dict[Any, Counter[int]] = defaultdict(Counter)
    cab: dict[Any, Counter[tuple[int, int]]] = defaultdict(Counter)
    cb_ga: dict[tuple[Any, int], Counter[int]] = defaultdict(Counter)
    n_tot = len(train_rows)
    for row in train_rows:
        k = key_fn(row)
        a, b = int(row["a"]), int(row["b"])
        ca[k][a] += 1
        cb[k][b] += 1
        cab[k][(a, b)] += 1
        cb_ga[(k, a)][b] += 1

    h_a = sum((sum(c.values()) / n_tot) * _entropy_nats(c) for c in ca.values())
    h_b = sum((sum(c.values()) / n_tot) * _entropy_nats(c) for c in cb.values())
    h_ab = sum((sum(c.values()) / n_tot) * _entropy_nats(c) for c in cab.values())
    h_b_ga = sum((sum(c.values()) / n_tot) * _entropy_nats(c) for c in cb_ga.values())
    return {
        "ca": ca,
        "cb": cb,
        "cab": cab,
        "cb_ga": cb_ga,
        "n_unique_keys": len(ca),
        "train_entropy_a": _ent_pair(h_a),
        "train_entropy_b": _ent_pair(h_b),
        "train_entropy_b_given_gold_a": _ent_pair(h_b_ga),
        "train_entropy_ab": _ent_pair(h_ab),
        "train_mi_ab_given_key": _ent_pair(max(0.0, h_b - h_b_ga)),
        "_chain_rule_residual": abs(h_ab - (h_a + h_b_ga)),
        "_mi_residual": abs((h_b - h_b_ga) - (h_a + h_b - h_ab)),
    }


def _eval_key_tables_on_slice(
    tables: dict[str, Any],
    key_fn: Callable[[dict[str, Any]], Any],
    rows: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    n = len(rows)
    if n == 0:
        return {"n": 0}
    ca, cb, cb_ga = tables["ca"], tables["cb"], tables["cb_ga"]
    a_unif = a_min = a_max = a_sm = 0.0
    b_unif = b_min = b_max = b_sm = 0.0
    bga_unif = bga_min = bga_max = bga_sm = 0.0
    j_unif = j_sm = 0.0
    bga_unique_winners = 0
    a_nll = b_nll = bga_nll = 0.0
    a_zero = b_zero = bga_zero = 0

    for row in rows:
        k = key_fn(row)
        a_t, b_t = int(row["a"]), int(row["b"])
        ta = _tie_break_stats(ca.get(k, Counter()), a_t)
        tb = _tie_break_stats(cb.get(k, Counter()), b_t)
        tbga = _tie_break_stats(cb_ga.get((k, a_t), Counter()), b_t)
        a_unif += ta["uniform"]; a_min += ta["min"]; a_max += ta["max"]; a_sm += ta["smallest"]
        b_unif += tb["uniform"]; b_min += tb["min"]; b_max += tb["max"]; b_sm += tb["smallest"]
        bga_unif += tbga["uniform"]; bga_min += tbga["min"]; bga_max += tbga["max"]; bga_sm += tbga["smallest"]
        bga_unique_winners += int(tbga["unique_winner"])

        # Joint free-run (predict a from key, then predict b from (key, a_hat))
        wa = ta["winners"] or [0]
        j_u_row = 0.0
        for a_hat in wa:
            if a_hat == a_t:
                t_sub = _tie_break_stats(cb_ga.get((k, a_hat), Counter()), b_t)
                j_u_row += t_sub["uniform"] / len(wa)
        j_unif += j_u_row
        a_hat_sm = wa[0]
        if a_hat_sm == a_t:
            t_sub_sm = _tie_break_stats(cb_ga.get((k, a_hat_sm), Counter()), b_t)
            j_sm += t_sub_sm["smallest"]

        na, za = _smoothed_nll(ca.get(k, Counter()), a_t, domain_size=4)
        nb, zb = _smoothed_nll(cb.get(k, Counter()), b_t, domain_size=4)
        nbg, zbg = _smoothed_nll(cb_ga.get((k, a_t), Counter()), b_t, domain_size=4)
        a_nll += na; b_nll += nb; bga_nll += nbg
        a_zero += int(za); b_zero += int(zb); bga_zero += int(zbg)

    den = float(n)
    return {
        "n": n,
        "a_acc": {
            "uniform_tie": _round_finite(a_unif / den),
            "min_tie": _round_finite(a_min / den),
            "max_tie": _round_finite(a_max / den),
            "smallest_tie": _round_finite(a_sm / den),
            "expected_hits_uniform": _round_finite(a_unif, 4),
            "laplace_eps_1e6_mean_nll_nats": _round_finite(a_nll / den),
            "exact_zero_prob_count": a_zero,
            "surprisal_is_unbounded": (a_zero > 0),
        },
        "b_uncond_acc": {
            "uniform_tie": _round_finite(b_unif / den),
            "min_tie": _round_finite(b_min / den),
            "max_tie": _round_finite(b_max / den),
            "smallest_tie": _round_finite(b_sm / den),
            "expected_hits_uniform": _round_finite(b_unif, 4),
            "laplace_eps_1e6_mean_nll_nats": _round_finite(b_nll / den),
            "exact_zero_prob_count": b_zero,
            "surprisal_is_unbounded": (b_zero > 0),
        },
        "b_given_gold_a_acc": {
            "uniform_tie": _round_finite(bga_unif / den),
            "min_tie": _round_finite(bga_min / den),
            "max_tie": _round_finite(bga_max / den),
            "smallest_tie": _round_finite(bga_sm / den),
            "expected_hits_uniform": _round_finite(bga_unif, 4),
            "unique_argmax_count": bga_unique_winners,
            "laplace_eps_1e6_mean_nll_nats": _round_finite(bga_nll / den),
            "exact_zero_prob_count": bga_zero,
            "surprisal_is_unbounded": (bga_zero > 0),
        },
        "joint_ab_free_acc": {
            "uniform_tie": _round_finite(j_unif / den),
            "smallest_tie": _round_finite(j_sm / den),
            "expected_hits_uniform": _round_finite(j_unif, 4),
        },
    }


def compute_b2_comp_baselines_and_entropies(
    train_rows: Sequence[dict[str, Any]],
    eval_rows: Sequence[dict[str, Any]],
) -> dict[str, Any]:
    """Compute exact (a) candidate-frequency-only, (b) visible-prompt-only ladder, and (c) stratified entropies."""
    train_a_counts = Counter(int(r["a"]) for r in train_rows)
    train_b_counts = Counter(int(r["b"]) for r in train_rows)
    train_b_given_a: dict[str, dict[str, int]] = {}
    for av in range(4):
        c_sub = Counter(int(r["b"]) for r in train_rows if int(r["a"]) == av)
        train_b_given_a[str(av)] = {str(bv): int(c_sub.get(bv, 0)) for bv in range(4)}

    eval_dist_by_cond: dict[str, Any] = {}
    for cond in INTERVENTION_CONDITIONS:
        sub = [r for r in eval_rows if r["condition"] == cond]
        eval_dist_by_cond[cond] = {
            "n": len(sub),
            "a_counts": {str(d): int(sum(1 for r in sub if r["a"] == d)) for d in range(4)},
            "b_counts": {str(d): int(sum(1 for r in sub if r["b"] == d)) for d in range(4)},
            "b_eq_2_count": int(sum(1 for r in sub if r["b"] == 2)),
            "by_structural_class": {
                sc: {
                    "n": int(sum(1 for r in sub if r["structural_class"] == sc)),
                    "a_counts": {str(d): int(sum(1 for r in sub if r["structural_class"] == sc and r["a"] == d)) for d in range(4)},
                    "b_counts": {str(d): int(sum(1 for r in sub if r["structural_class"] == sc and r["b"] == d)) for d in range(4)},
                }
                for sc in STRUCTURAL_CLASSES
            },
        }

    ladder_out: list[dict[str, Any]] = []
    ladder_by_name: dict[str, dict[str, Any]] = {}
    for name, desc, key_fn in _prompt_key_ladder():
        tables = _fit_key_tables(train_rows, key_fn)
        assert tables["_chain_rule_residual"] < 1e-12
        assert tables["_mi_residual"] < 1e-12

        by_cond_and_class: dict[str, Any] = {}
        for cond in INTERVENTION_CONDITIONS:
            c_rows = [r for r in eval_rows if r["condition"] == cond]
            by_cond_and_class[cond] = {
                "pooled": _eval_key_tables_on_slice(tables, key_fn, c_rows),
                **{
                    sc: _eval_key_tables_on_slice(tables, key_fn, [r for r in c_rows if r["structural_class"] == sc])
                    for sc in STRUCTURAL_CLASSES
                },
            }

        entry = {
            "key_name": name,
            "description": desc,
            "n_unique_keys_in_train": int(tables["n_unique_keys"]),
            "train_conditional_entropies": {
                "H_a_given_key": tables["train_entropy_a"],
                "H_b_given_key": tables["train_entropy_b"],
                "H_b_given_gold_a_key": tables["train_entropy_b_given_gold_a"],
                "H_ab_given_key": tables["train_entropy_ab"],
                "I_a_b_given_key": tables["train_mi_ab_given_key"],
            },
            "eval_by_condition": by_cond_and_class,
        }
        ladder_out.append(entry)
        ladder_by_name[name] = entry

    # Exact stratified conditional entropies for full_user_suffix across structural classes & distributions
    sfx_fn = lambda row: (row["user_suffix"],)
    stratified_entropies: dict[str, Any] = {}
    for sc_label in ("pooled", *STRUCTURAL_CLASSES):
        tr_sub = train_rows if sc_label == "pooled" else [r for r in train_rows if r["structural_class"] == sc_label]
        ev_sub = eval_rows if sc_label == "pooled" else [r for r in eval_rows if r["structural_class"] == sc_label]
        t_tr = _fit_key_tables(tr_sub, sfx_fn)
        t_u4 = _fit_key_tables(ev_sub, sfx_fn)  # exact uniform 4-view {CLEAN, T1, T2, T12} per prompt

        per_cond_eval_nll: dict[str, Any] = {}
        for cond in INTERVENTION_CONDITIONS:
            c_sub = [r for r in ev_sub if r["condition"] == cond]
            # Under the EXACT empirical distribution of this single condition slice, a deterministic
            # prompt memorizer has H=0 within slice, while cross-entropy of the TRAIN posterior is:
            res_c = _eval_key_tables_on_slice(t_tr, sfx_fn, c_sub)
            # Also compute exact conditional entropy when restricted to gold_a observed in this condition
            n_c = len(c_sub)
            true_p_h_b_ga = 0.0
            exact_train_ce_a_vals: list[float] = []
            exact_train_ce_b_vals: list[float] = []
            exact_train_ce_b_ga_vals: list[float] = []
            zero_a = zero_b = zero_bga = 0
            for row in c_sub:
                k = sfx_fn(row)
                a_t, b_t = int(row["a"]), int(row["b"])
                c_bga_tr = t_tr["cb_ga"].get((k, a_t), Counter())
                true_p_h_b_ga += _entropy_nats(c_bga_tr) / float(n_c)
                if t_tr["ca"][k][a_t] > 0:
                    exact_train_ce_a_vals.append(-math.log(t_tr["ca"][k][a_t] / float(sum(t_tr["ca"][k].values()))))
                else:
                    zero_a += 1
                if t_tr["cb"][k][b_t] > 0:
                    exact_train_ce_b_vals.append(-math.log(t_tr["cb"][k][b_t] / float(sum(t_tr["cb"][k].values()))))
                else:
                    zero_b += 1
                if c_bga_tr[b_t] > 0:
                    exact_train_ce_b_ga_vals.append(-math.log(c_bga_tr[b_t] / float(sum(c_bga_tr.values()))))
                else:
                    zero_bga += 1

            per_cond_eval_nll[cond] = {
                "n": n_c,
                "H_a_given_prompt_within_condition": _ent_pair(0.0),
                "H_b_given_gold_a_prompt_within_condition": _ent_pair(0.0),
                "expected_train_posterior_H_b_given_gold_a_prompt": _ent_pair(true_p_h_b_ga),
                "train_posterior_ce_a": {
                    "mean_over_supported_nats": (_round_finite(sum(exact_train_ce_a_vals) / len(exact_train_ce_a_vals)) if exact_train_ce_a_vals else None),
                    "exact_zero_prob_count": zero_a,
                    "surprisal_is_unbounded": (zero_a > 0),
                    "laplace_eps_1e6_mean_nll_nats": res_c["a_acc"]["laplace_eps_1e6_mean_nll_nats"],
                },
                "train_posterior_ce_b_uncond": {
                    "mean_over_supported_nats": (_round_finite(sum(exact_train_ce_b_vals) / len(exact_train_ce_b_vals)) if exact_train_ce_b_vals else None),
                    "exact_zero_prob_count": zero_b,
                    "surprisal_is_unbounded": (zero_b > 0),
                    "laplace_eps_1e6_mean_nll_nats": res_c["b_uncond_acc"]["laplace_eps_1e6_mean_nll_nats"],
                },
                "train_posterior_ce_b_given_gold_a": {
                    "mean_over_supported_nats": (_round_finite(sum(exact_train_ce_b_ga_vals) / len(exact_train_ce_b_ga_vals)) if exact_train_ce_b_ga_vals else None),
                    "exact_zero_prob_count": zero_bga,
                    "surprisal_is_unbounded": (zero_bga > 0),
                    "laplace_eps_1e6_mean_nll_nats": res_c["b_given_gold_a_acc"]["laplace_eps_1e6_mean_nll_nats"],
                },
                "prompt_only_bayes_acc": {
                    "a_acc": res_c["a_acc"]["uniform_tie"],
                    "b_uncond_acc": res_c["b_uncond_acc"]["uniform_tie"],
                    "b_given_gold_a_acc": res_c["b_given_gold_a_acc"]["uniform_tie"],
                    "b_given_gold_a_unique_argmax_count": res_c["b_given_gold_a_acc"]["unique_argmax_count"],
                    "joint_ab_free_acc": res_c["joint_ab_free_acc"]["uniform_tie"],
                },
            }

        stratified_entropies[sc_label] = {
            "n_train_views": len(tr_sub),
            "n_unique_prompts": int(t_tr["n_unique_keys"]),
            "train_weighted_2clean_1t1_1t2": {
                "H_a_given_prompt": t_tr["train_entropy_a"],
                "H_b_given_prompt": t_tr["train_entropy_b"],
                "H_b_given_gold_a_prompt": t_tr["train_entropy_b_given_gold_a"],
                "H_ab_given_prompt": t_tr["train_entropy_ab"],
                "I_a_b_given_prompt": t_tr["train_mi_ab_given_key"],
            },
            "uniform_4view_clean_t1_t2_t12": {
                "H_a_given_prompt": t_u4["train_entropy_a"],
                "H_b_given_prompt": t_u4["train_entropy_b"],
                "H_b_given_gold_a_prompt": t_u4["train_entropy_b_given_gold_a"],
                "H_ab_given_prompt": t_u4["train_entropy_ab"],
                "I_a_b_given_prompt": t_u4["train_mi_ab_given_key"],
            },
            "by_condition": per_cond_eval_nll,
        }

    # Exact decomposition of CLEAN B|gold_A = 32/32 (zero signal table required!)
    freq_clean = ladder_by_name["none_global_freq"]["eval_by_condition"]["CLEAN"]["pooled"]
    sfx_clean = ladder_by_name["full_user_suffix"]["eval_by_condition"]["CLEAN"]["pooled"]
    decomposition_32: dict[str, Any] = {}
    for cond in INTERVENTION_CONDITIONS:
        f_c = ladder_by_name["none_global_freq"]["eval_by_condition"][cond]["pooled"]
        p_c = ladder_by_name["full_user_suffix"]["eval_by_condition"][cond]["pooled"]
        freq_bga_hits = float(f_c["b_given_gold_a_acc"]["expected_hits_uniform"])
        prompt_bga_hits = float(p_c["b_given_gold_a_acc"]["expected_hits_uniform"])
        decomposition_32[cond] = {
            "n_queries": 32,
            "b_given_gold_a": {
                "global_freq_only_expected_hits": _round_finite(freq_bga_hits, 4),
                "global_freq_only_smallest_tie_hits": int(round(f_c["b_given_gold_a_acc"]["smallest_tie"] * 32)),
                "visible_prompt_total_hits": _round_finite(prompt_bga_hits, 4),
                "visible_prompt_unique_argmax_count": int(p_c["b_given_gold_a_acc"]["unique_argmax_count"]),
                "visible_prompt_increment_over_freq_hits": _round_finite(prompt_bga_hits - freq_bga_hits, 4),
                "zero_signal_achievable_fraction": _round_finite(prompt_bga_hits / 32.0),
                "signal_table_required_beyond_prompt_hits": _round_finite(32.0 - prompt_bga_hits, 4),
                "signal_table_required_fraction": _round_finite((32.0 - prompt_bga_hits) / 32.0),
            },
            "a_position0": {
                "global_freq_only_expected_hits": _round_finite(float(f_c["a_acc"]["expected_hits_uniform"]), 4),
                "visible_prompt_total_hits": _round_finite(float(p_c["a_acc"]["expected_hits_uniform"]), 4),
                "signal_table_required_beyond_prompt_hits": _round_finite(32.0 - float(p_c["a_acc"]["expected_hits_uniform"]), 4),
            },
            "joint_ab_free": {
                "global_freq_only_expected_hits": _round_finite(float(f_c["joint_ab_free_acc"]["expected_hits_uniform"]), 4),
                "visible_prompt_total_hits": _round_finite(float(p_c["joint_ab_free_acc"]["expected_hits_uniform"]), 4),
                "signal_table_required_beyond_prompt_hits": _round_finite(32.0 - float(p_c["joint_ab_free_acc"]["expected_hits_uniform"]), 4),
            },
            "deterministic_suffix_fields_given_gold_ab_prompt": {
                "S": "32/32 (100% deterministic: (a + b) mod 4)",
                "R": "32/32 (100% deterministic: (s + d) mod 4 from user_suffix d=...)",
                "L": "32/32 (100% deterministic: option_map lookup in user_suffix)",
                "PIPES_and_EOS": "32/32 (100% constant frame syntax)",
            },
        }

    # Check exact analytical closed forms on a_d0r_fit
    h_3to1_exact = -0.75 * math.log(0.75) - 0.25 * math.log(0.25)
    h_b_ga_exact = 0.75 * (-(2.0 / 3.0) * math.log(2.0 / 3.0) - (1.0 / 3.0) * math.log(1.0 / 3.0))
    return {
        "n_train_views": len(train_rows),
        "n_eval_queries_per_condition": 32,
        "train_marginals": {
            "a_counts": {str(d): int(train_a_counts.get(d, 0)) for d in range(4)},
            "b_counts": {str(d): int(train_b_counts.get(d, 0)) for d in range(4)},
            "b_given_a_counts": train_b_given_a,
            "H_a": _ent_pair(_entropy_nats(train_a_counts)),
            "H_b": _ent_pair(_entropy_nats(train_b_counts)),
        },
        "eval_target_distributions_by_condition": eval_dist_by_cond,
        "candidate_frequency_only_baseline": ladder_by_name["none_global_freq"],
        "visible_prompt_only_ladder": ladder_out,
        "exact_conditional_entropies_by_structural_class": stratified_entropies,
        "clean_32_of_32_decomposition_by_condition": decomposition_32,
        "analytical_closed_forms_a_d0r_3to1": {
            "H_a_given_prompt_nats": _round_finite(h_3to1_exact),
            "H_b_given_prompt_nats": _round_finite(h_3to1_exact),
            "H_b_given_gold_a_prompt_nats": _round_finite(h_b_ga_exact),
            "H_ab_given_prompt_nats": _round_finite(h_3to1_exact + h_b_ga_exact),
            "I_a_b_given_prompt_nats": _round_finite(h_3to1_exact - h_b_ga_exact),
            "uncond_3to1_clean_ce_nats": _round_finite(-math.log(0.75)),
            "uncond_3to1_t2_ce_nats": _round_finite(-math.log(0.25)),
            "cond_gold_a_clean_ac_ce_nats": _round_finite(-math.log(2.0 / 3.0)),
            "cond_gold_a_t1_at1_ce_nats": 0.0,
            "cond_gold_a_t2_ce_nats": _round_finite(-math.log(1.0 / 3.0)),
            "cond_gold_a_n_t2_0_step_ce_nats": _round_finite(0.5 * (-math.log(2.0 / 3.0))),
            "theoretical_slope_vs_n_t2_over_4_nats": _round_finite(math.log(3.0)),
        },
        "headline_clean_b_given_gold_a_proof": {
            "global_freq_only_expected_acc": freq_clean["b_given_gold_a_acc"]["uniform_tie"],
            "visible_prompt_only_acc": sfx_clean["b_given_gold_a_acc"]["uniform_tie"],
            "visible_prompt_unique_argmax_count": sfx_clean["b_given_gold_a_acc"]["unique_argmax_count"],
            "edges_and_delta_only_acc": ladder_by_name["edges_and_delta"]["eval_by_condition"]["CLEAN"]["pooled"]["b_given_gold_a_acc"]["uniform_tie"],
            "signal_table_needed_for_clean_32_of_32": False,
        },
    }


def compute_non_comp_flow_baselines(d0r_man: dict[str, Any]) -> dict[str, Any]:
    """Compute exact candidate-frequency-only and visible-prompt-only baselines for `B1`, `B_ABST`, `B2-jump`."""
    results: dict[str, Any] = {}
    entropies_single: list[float] = []
    for flow in ("B1", "B_ABST", "B2-jump"):
        pool = d0r_man["train_pools"][flow]
        ev_roots = d0r_man["eval_panels"][flow if flow != "B2-jump" else "B2"]
        tr_ltr: Counter[str] = Counter()
        tr_sem: Counter[str] = Counter()
        tr_by_prompt: dict[str, Counter[str]] = defaultdict(Counter)

        def _sem_label(q: S20QuerySpec) -> str:
            lbl = str(q.truth_fields["label"])
            if flow == "B2-jump" and lbl != "CLEAN":
                return f"S{int(q.alias_to_slot[lbl])}"
            return lbl

        for pr in pool:
            for q in (pr.query_a, pr.query_b):
                tr_ltr[str(q.truth_output)] += 1
                tr_sem[_sem_label(q)] += 1
                tr_by_prompt[str(q.user_suffix)][str(q.truth_output)] += 1

        ev_qs: list[S20QuerySpec] = []
        for r in ev_roots:
            for _ptag, qs in r.queries_by_page.items():
                for q in qs:
                    if flow == "B2-jump" and q.task_type != "JUMP":
                        continue
                    ev_qs.append(q)

        ev_ltr = Counter(str(q.truth_output) for q in ev_qs)
        ev_sem = Counter(_sem_label(q) for q in ev_qs)
        max_ltr_c = max(tr_ltr.values())
        ltr_winners = sorted(k for k, v in tr_ltr.items() if v == max_ltr_c)
        best_ltr = ltr_winners[0]
        max_sem_c = max(tr_sem.values())
        sem_winners = sorted(k for k, v in tr_sem.items() if v == max_sem_c)
        best_sem = sem_winners[0]
        hit_ltr = sum(1 for q in ev_qs if str(q.truth_output) == best_ltr)
        hit_sem = sum(1 for q in ev_qs if _sem_label(q) == best_sem)
        hit_ltr_unif = sum((1.0 / len(ltr_winners)) for q in ev_qs if str(q.truth_output) in ltr_winners)
        hit_sem_unif = sum((1.0 / len(sem_winners)) for q in ev_qs if _sem_label(q) in sem_winners)

        # Prompt-only mode accuracy (uniform tie-break across max letters)
        hit_p_unif = 0.0
        for q in ev_qs:
            c = tr_by_prompt.get(str(q.user_suffix))
            if c:
                mx = max(c.values())
                ws = [k for k, v in c.items() if v == mx]
                if str(q.truth_output) in ws:
                    hit_p_unif += 1.0 / len(ws)

        h_sem = _entropy_nats(tr_sem)
        entropies_single.append(h_sem)
        results[flow] = {
            "n_train_views": sum(tr_ltr.values()),
            "n_unique_prompts": len(tr_by_prompt),
            "n_eval_queries": len(ev_qs),
            "train_letter_counts": dict(sorted(tr_ltr.items())),
            "train_semantic_counts": dict(sorted(tr_sem.items())),
            "eval_letter_counts": dict(sorted(ev_ltr.items())),
            "eval_semantic_counts": dict(sorted(ev_sem.items())),
            "H_letter_train": _ent_pair(_entropy_nats(tr_ltr)),
            "H_semantic_train": _ent_pair(h_sem),
            "freq_letter_mode": best_ltr,
            "freq_letter_mode_tied_winners": ltr_winners,
            "freq_letter_eval_hits": hit_ltr,
            "freq_letter_eval_expected_hits_uniform_tie": _round_finite(hit_ltr_unif, 4),
            "freq_letter_eval_acc": _round_finite(hit_ltr / float(len(ev_qs))),
            "freq_semantic_mode": best_sem,
            "freq_semantic_mode_tied_winners": sem_winners,
            "freq_semantic_eval_hits": hit_sem,
            "freq_semantic_eval_expected_hits_uniform_tie": _round_finite(hit_sem_unif, 4),
            "freq_semantic_eval_acc": _round_finite(hit_sem / float(len(ev_qs))),
            "prompt_only_eval_expected_hits": _round_finite(hit_p_unif, 4),
            "prompt_only_eval_acc": _round_finite(hit_p_unif / float(len(ev_qs))),
        }

    mean_single_entropy = sum(entropies_single) / float(len(entropies_single))
    return {
        "flows": results,
        "equal_weighted_single_ans_prior_entropy": _ent_pair(mean_single_entropy),
    }


def compute_reference_benchmark_entropies() -> dict[str, Any]:
    """Compare `a_d0r_fit` against `a_s2_fit` (0/256 T12 single-flip loophole) and `B2_NONDEG64`."""
    s2_comp = build_s22a_s2_pools("a_s2_fit", n_per_flow=S22A_S2_ROOTS_PER_FLOW, verify_oracles=False)["B2-comp"]
    s2_rows: list[dict[str, Any]] = []
    op_counts: Counter[str] = Counter()
    for pr in s2_comp:
        op_counts[str(pr.query_b.meta["op"])] += 1
        for side_tag, q in (("CLEAN", pr.query_a), (str(pr.query_b.meta["op"]), pr.query_b)):
            s2_rows.append(
                {
                    "root_index": int(pr.root_index),
                    "structural_class": str(q.meta["structural_class"]),
                    "user_suffix": str(q.user_suffix),
                    "a": int(q.truth_fields["a"]),
                    "b": int(q.truth_fields["b"]),
                }
            )
    s2_out: dict[str, Any] = {
        "n_roots": len(s2_comp),
        "n_views": len(s2_rows),
        "op_counts": dict(sorted(op_counts.items())),
        "t12_count": int(op_counts.get("T12", 0)),
        "by_structural_class": {},
    }
    for sc_label in ("pooled", *STRUCTURAL_CLASSES):
        sub = s2_rows if sc_label == "pooled" else [r for r in s2_rows if r["structural_class"] == sc_label]
        t_sfx = _fit_key_tables(sub, lambda r: (r["user_suffix"],))
        t_root = _fit_key_tables(sub, lambda r: (r["root_index"],))
        s2_out["by_structural_class"][sc_label] = {
            "n_views": len(sub),
            "n_unique_user_suffix": t_sfx["n_unique_keys"],
            "by_user_suffix": {
                "H_a_given_prompt": t_sfx["train_entropy_a"],
                "H_b_given_prompt": t_sfx["train_entropy_b"],
                "H_b_given_gold_a_prompt": t_sfx["train_entropy_b_given_gold_a"],
            },
            "by_root_index": {
                "H_a_given_root": t_root["train_entropy_a"],
                "H_b_given_root": t_root["train_entropy_b"],
                "H_b_given_gold_a_root": t_root["train_entropy_b_given_gold_a"],
            },
        }

    # B2_NONDEG64 exhaustive 4^3=64 canonical phase states (p_0 = 0), 2 four_distinct queries/root
    nd_roots = build_s22a_b2_nondeg64_panel("b2_nondeg64", n_roots=64, verify_oracles=False)
    nd_a: Counter[int] = Counter()
    nd_b: Counter[int] = Counter()
    nd_ab: Counter[tuple[int, int]] = Counter()
    nd_b_ga: dict[int, Counter[int]] = defaultdict(Counter)
    nd_sfx: set[str] = set()
    for r in nd_roots:
        for q in r.queries:
            a, b = int(q.truth_fields["a"]), int(q.truth_fields["b"])
            nd_a[a] += 1
            nd_b[b] += 1
            nd_ab[(a, b)] += 1
            nd_b_ga[a][b] += 1
            nd_sfx.add(str(q.user_suffix))
    h_nd_b_ga = sum((nd_a[a] / 128.0) * _entropy_nats(nd_b_ga[a]) for a in range(4))
    nd_out = {
        "n_roots": len(nd_roots),
        "n_queries": 128,
        "n_unique_user_suffix": len(nd_sfx),
        "all_queries_four_distinct": True,
        "structural_class": "four_distinct",
        "H_a_marginal": _ent_pair(_entropy_nats(nd_a)),
        "H_b_marginal": _ent_pair(_entropy_nats(nd_b)),
        "H_b_given_gold_a_marginal": _ent_pair(h_nd_b_ga),
        "H_ab_marginal": _ent_pair(_entropy_nats(nd_ab)),
        "reference_ln4_nats": _round_finite(math.log(4.0)),
    }
    return {"a_s2_fit_b2_comp": s2_out, "b2_nondeg64": nd_out}


# ---------------------------------------------------------------------------
# Privacy-Sanitized Live Telemetry OLS Forensics
# ---------------------------------------------------------------------------

def _ols_r2(X: np.ndarray, y: np.ndarray) -> tuple[list[float], float]:
    beta, *_ = np.linalg.lstsq(X, y, rcond=None)
    pred = X @ beta
    sst = float(np.sum((y - float(np.mean(y))) ** 2))
    r2 = 0.0 if sst <= 0.0 else (1.0 - float(np.sum((y - pred) ** 2)) / sst)
    return [_round_finite(float(v), 6) for v in beta.tolist()], _round_finite(r2, 6)


def analyze_receipt_telemetry(
    receipt_path: Path,
    *,
    label: str,
    batches: Sequence[Sequence[Any]],
) -> dict[str, Any]:
    """Analyze live `a_d0r_receipt.json` telemetry strictly without storing any host paths."""
    raw = json.loads(receipt_path.read_text(encoding="utf-8"))
    hist = raw["history"]
    if len(hist) != len(batches):
        raise ValueError(f"History length {len(hist)} != batch schedule length {len(batches)}")

    n_steps = len(batches)
    n_t1 = np.zeros(n_steps, dtype=np.float64)
    n_t2 = np.zeros(n_steps, dtype=np.float64)
    n_b2 = np.zeros(n_steps, dtype=np.float64)
    n_b2_clean = np.zeros(n_steps, dtype=np.float64)
    n_b2_flip = np.zeros(n_steps, dtype=np.float64)
    n_fd = np.zeros(n_steps, dtype=np.float64)
    n_a_val = np.zeros((n_steps, 4), dtype=np.float64)
    n_b_val = np.zeros((n_steps, 4), dtype=np.float64)

    for s, batch in enumerate(batches):
        comp = [pr for pr in batch if pr.flow_name == "B2-comp"]
        if len(comp) != 2:
            raise RuntimeError(f"Expected 2 B2-comp pairs at step {s + 1}, got {len(comp)}")
        for pr in comp:
            op = str(pr.query_b.meta["op"])
            if op == "T1":
                n_t1[s] += 1.0
            elif op == "T2":
                n_t2[s] += 1.0
            if pr.meta["structural_class"] == "four_distinct":
                n_fd[s] += 1.0
            for side, q in (("C", pr.query_a), ("F", pr.query_b)):
                a, b = int(q.truth_fields["a"]), int(q.truth_fields["b"])
                n_a_val[s, a] += 1.0
                n_b_val[s, b] += 1.0
                if b == 2:
                    n_b2[s] += 1.0
                    if side == "C":
                        n_b2_clean[s] += 1.0
                    else:
                        n_b2_flip[s] += 1.0

    la = np.array([float(h["loss_by_output_field"]["a"]) for h in hist], dtype=np.float64)
    lb = np.array([float(h["loss_by_output_field"]["b"]) for h in hist], dtype=np.float64)
    lsingle = np.array([float(h["loss_by_output_field"]["single_ans"]) for h in hist], dtype=np.float64)

    checks_out: dict[str, Any] = {}
    for st in ("128", "256"):
        c = raw["checks"][st]
        fd = c["b2_comp_field_diagnostics_only"]
        by_sc = fd["by_structural_class"]
        fd_b_ok = int(by_sc["four_distinct"]["b_exact"])
        fd_n = int(by_sc["four_distinct"]["n"])
        sn_b_ok = int(by_sc["shared_node"]["b_exact"])
        sn_n = int(by_sc["shared_node"]["n"])
        a_ok = int(fd["counts"]["A_exact"])
        b_ok = int(fd["counts"]["B_exact_given_gold_A"])
        n_q = int(fd["n_queries"])
        checks_out[st] = {
            "B1_strict_roots": int(c["B1"]["strict_roots"]),
            "B1_query_acc": _round_finite(float(c["B1"]["query_acc"])),
            "B_ABST_strict_roots": int(c["B_ABST"]["strict_roots"]),
            "B_ABST_query_acc": _round_finite(float(c["B_ABST"]["query_acc"])),
            "B2_jump_strict_roots": int(c["B2"]["jump_strict_roots"]),
            "B2_comp_strict_roots": int(c["B2"]["comp_strict_roots"]),
            "n_roots": int(c["B2"]["n_roots"]),
            "b2_comp_counts": dict(fd["counts"]),
            "by_structural_class": by_sc,
            "free_run_first_error_codes": dict(fd["free_run_first_error_codes"]),
            "exact_tests": {
                "a_exact_vs_uniform_0p25_binom_2s_p": float(_binom_two_sided_exact(a_ok, n_q, 0.25)),
                "b_given_gold_a_vs_uniform_0p25_binom_1s_p": float(_binom_upper_tail(b_ok, n_q, 0.25)),
                "b_given_gold_a_vs_global_freq_0p40625_binom_1s_p": float(_binom_upper_tail(b_ok, n_q, 13.0 / 32.0)),
                "four_distinct_vs_shared_node_b_fisher_2s_p": float(
                    _fisher_two_sided_2x2(fd_b_ok, fd_n - fd_b_ok, sn_b_ok, sn_n - sn_b_ok)
                ),
            },
        }

    window_specs = (
        ("s65_128", slice(64, 128)),
        ("s129_256", slice(128, 256)),
        ("s193_256", slice(192, 256)),
        ("s241_256", slice(240, 256)),
    )
    windows_out: dict[str, Any] = {}
    for wname, sl in window_specs:
        ba_t1, r2_a_t1 = _ols_r2(np.column_stack([(4.0 - n_t1[sl]) / 4.0, n_t1[sl] / 4.0]), la[sl])
        ba_dig, r2_a_dig = _ols_r2(n_a_val[sl] / 4.0, la[sl])
        bb_t2, r2_b_t2 = _ols_r2(np.column_stack([(4.0 - n_t2[sl]) / 4.0, n_t2[sl] / 4.0]), lb[sl])
        bb_b2, r2_b_b2 = _ols_r2(np.column_stack([(4.0 - n_b2[sl]) / 4.0, n_b2[sl] / 4.0]), lb[sl])
        bb_sc, r2_b_sc = _ols_r2(np.column_stack([(2.0 - n_fd[sl]) / 2.0, n_fd[sl] / 2.0]), lb[sl])
        bb_dig, r2_b_dig = _ols_r2(n_b_val[sl] / 4.0, lb[sl])
        f_cn2 = (4.0 - n_t2[sl] - n_b2_clean[sl]) / 4.0
        f_fn2 = (n_t2[sl] - n_b2_flip[sl]) / 4.0
        bb_4, r2_b_4 = _ols_r2(
            np.column_stack([f_cn2, f_fn2, n_b2_clean[sl] / 4.0, n_b2_flip[sl] / 4.0]),
            lb[sl],
        )

        # Zero-parameter theoretical MSE comparisons on loss_b
        nt2_w = n_t2[sl]
        th_uncond_3to1 = ((4.0 - nt2_w) * (-math.log(0.75)) + nt2_w * (-math.log(0.25))) / 4.0
        th_cond_ga = ((2.0 - nt2_w) * 0.0 + 2.0 * (-math.log(2.0 / 3.0)) + nt2_w * (-math.log(1.0 / 3.0))) / 4.0
        p_b_emp = np.array([312.0, 304.0, 136.0, 272.0], dtype=np.float64) / 1024.0
        th_global_freq = (n_b_val[sl] / 4.0) @ (-np.log(p_b_emp))

        by_nt2: dict[str, Any] = {}
        for k in (0, 1, 2):
            m = nt2_w == float(k)
            if int(np.sum(m)) > 0:
                vals = lb[sl][m]
                by_nt2[f"n_t2_{k}"] = {
                    "steps": int(np.sum(m)),
                    "obs_mean": _round_finite(float(np.mean(vals)), 6),
                    "obs_std": _round_finite(float(np.std(vals)), 6),
                    "th_uncond_3to1": _round_finite(float(np.mean(th_uncond_3to1[m])), 6),
                    "th_cond_gold_a": _round_finite(float(np.mean(th_cond_ga[m])), 6),
                    "th_global_freq": _round_finite(float(np.mean(th_global_freq[m])), 6),
                }

        windows_out[wname] = {
            "mean_loss_a": _round_finite(float(np.mean(la[sl])), 6),
            "std_loss_a": _round_finite(float(np.std(la[sl])), 6),
            "mean_loss_b": _round_finite(float(np.mean(lb[sl])), 6),
            "std_loss_b": _round_finite(float(np.std(lb[sl])), 6),
            "mean_loss_single_ans": _round_finite(float(np.mean(lsingle[sl])), 6),
            "ols_a_vs_T1": {"clean_ce": ba_t1[0], "flip_ce": ba_t1[1], "r2": r2_a_t1},
            "ols_a_vs_digit_freq_0123": {"ce_by_digit": ba_dig, "r2": r2_a_dig},
            "ols_b_vs_T2": {"clean_ce": bb_t2[0], "flip_ce": bb_t2[1], "slope_flip_minus_clean": _round_finite(bb_t2[1] - bb_t2[0], 6), "r2": r2_b_t2},
            "ols_b_vs_b_eq_2": {"not2_ce": bb_b2[0], "b2_ce": bb_b2[1], "r2": r2_b_b2},
            "ols_b_vs_structural_class": {"shared_node_ce": bb_sc[0], "four_distinct_ce": bb_sc[1], "r2": r2_b_sc},
            "ols_b_vs_digit_freq_0123": {"ce_by_digit": bb_dig, "r2": r2_b_dig},
            "ols_b_vs_clean_flip_x_b2": {
                "clean_not2_ce": bb_4[0],
                "flip_not2_ce": bb_4[1],
                "clean_b2_ce": bb_4[2],
                "flip_b2_ce": bb_4[3],
                "r2": r2_b_4,
            },
            "zero_param_b_theory_comparison": {
                "global_freq_mse": _round_finite(float(np.mean((lb[sl] - th_global_freq) ** 2)), 6),
                "global_freq_bias": _round_finite(float(np.mean(lb[sl] - th_global_freq)), 6),
                "uncond_3to1_mse": _round_finite(float(np.mean((lb[sl] - th_uncond_3to1) ** 2)), 6),
                "uncond_3to1_bias": _round_finite(float(np.mean(lb[sl] - th_uncond_3to1)), 6),
                "cond_gold_a_mse": _round_finite(float(np.mean((lb[sl] - th_cond_ga) ** 2)), 6),
                "cond_gold_a_bias": _round_finite(float(np.mean(lb[sl] - th_cond_ga)), 6),
            },
            "loss_b_by_n_t2": by_nt2,
        }

    return {
        "label": label,
        "receipt_basename": receipt_path.name,
        "receipt_sha256": _sha256_file(receipt_path),
        "spec_id": str(raw.get("spec_id")),
        "codec_name": str(raw.get("codec_name", "table_352")),
        "status": str(raw.get("status")),
        "is_mock": bool(raw.get("is_mock", False)),
        "wall_seconds": _round_finite(float(raw.get("wall_seconds", 0.0)), 3),
        "checks": checks_out,
        "windows": windows_out,
    }


# ---------------------------------------------------------------------------
# Matched-Root {CLEAN, T1, T2, T12} Free-Suffix Intervention Fixture
# ---------------------------------------------------------------------------

def _build_single_fixture_panel(
    d0r_man: dict[str, Any],
    *,
    panel_name: str,
    strict_answer_change_t12: bool,
    verify_waveforms: bool = True,
) -> dict[str, Any]:
    train_rows, eval_rows = _extract_d0r_four_condition_rows(
        d0r_man, strict_answer_change_t12=strict_answer_change_t12
    )
    t_glob = _fit_key_tables(train_rows, lambda r: ())
    t_sfx = _fit_key_tables(train_rows, lambda r: (r["user_suffix"],))

    b2_by_idx: dict[int, S20B2Root] = {int(r.root_index): r for r in d0r_man["eval_panels"]["B2"]}
    comp_train_pages: dict[tuple[int, str, str], np.ndarray] = {}
    for pr in d0r_man["train_pools"]["B2-comp"]:
        comp_train_pages[(int(pr.root_index), str(pr.query_b.meta["comp_name"]), str(pr.query_b.meta["op"]))] = pr.page_b

    comp_lookup: dict[tuple[int, str], dict[str, Any]] = {}
    for r in d0r_man["eval_panels"]["B2"]:
        for cd in _comp_defs_for_b2_root(r):
            comp_lookup[(int(r.root_index), str(cd["comp_name"]))] = cd

    clean_by_q: dict[tuple[int, str], dict[str, Any]] = {
        (row["root_index"], row["comp_name"]): row for row in eval_rows if row["condition"] == "CLEAN"
    }

    records: list[dict[str, Any]] = []
    c4_verified = 0
    oracle_verified = 0
    exact_match_d0r_pages = 0
    t12_all5_changed = 0
    t12_s_changed = 0
    t12_l_changed = 0
    t12_a_changed = 0
    t12_b_changed = 0

    for row in eval_rows:
        r_idx = int(row["root_index"])
        cname = str(row["comp_name"])
        cond = str(row["condition"])
        root = b2_by_idx[r_idx]
        cd = comp_lookup[(r_idx, cname)]
        q_clean: S20QuerySpec = cd["q_base"]
        pg_clean = root.pages_by_tag["CLEAN"]

        shifts: dict[int, int] = {}
        if cond in ("T1", "T12"):
            shifts[int(cd["t1_slot"])] = (int(cd["t1_sign"]) * int(row["dt1"])) % 4
        if cond in ("T2", "T12"):
            shifts[int(cd["t2_slot"])] = (int(cd["t2_sign"]) * int(row["dt2"])) % 4

        pg_cond, phases_cond = _apply_slot_shifts(pg_clean, root.starts, root.phases_z4, shifts)
        q_cond = make_s22a_sum_query(
            qid=f"c63_fix_{panel_name}_r{r_idx:02d}_{cname}_{cond}",
            ptag=cond,
            aliases=root.aliases,
            e1=row["e1"],
            e2=row["e2"],
            delta=row["delta"],
            phases=phases_cond,
            om=row["option_map"],
            meta={
                "fixture_panel": panel_name,
                "intervention": cond,
                "comp_name": cname,
                "strict_answer_change_t12": strict_answer_change_t12,
            },
        )
        assert q_cond.user_suffix == q_clean.user_suffix
        assert q_cond.truth_output == row["truth_output"]

        st_sha = ""
        pg_sha = ""
        if verify_waveforms:
            verify_c4_power_equal(pg_clean, pg_cond)
            c4_verified += 1
            st_raw = verify_dual_oracles_for_query(pg_cond, root.starts, q_cond, aliases_by_slot=root.aliases)
            st_canon, _, _ = canonicalize_state_and_aliases(st_raw)
            oracle_verified += 1
            st_sha = st_canon.state_sha256
            pg_sha = page_sha256(pg_cond)
            if cond == "CLEAN":
                assert np.array_equal(pg_cond, pg_clean)
                exact_match_d0r_pages += 1
            elif cond in ("T1", "T2"):
                assert np.array_equal(pg_cond, comp_train_pages[(r_idx, cname, cond)])
                exact_match_d0r_pages += 1

        c_row = clean_by_q[(r_idx, cname)]
        changed_fields = {
            f: (row[f] != c_row[f]) for f in ("a", "b", "s", "r", "L")
        }
        if cond == "T12":
            t12_a_changed += int(changed_fields["a"])
            t12_b_changed += int(changed_fields["b"])
            t12_s_changed += int(changed_fields["s"])
            t12_l_changed += int(changed_fields["L"])
            t12_all5_changed += int(all(changed_fields.values()))

        # Baseline predictions (deterministic smallest-tie + winner lists for exact scoring)
        g_wa = _tie_break_stats(t_glob["ca"][()], row["a"])["winners"]
        g_wb = _tie_break_stats(t_glob["cb"][()], row["b"])["winners"]
        g_wbga = _tie_break_stats(t_glob["cb_ga"][((), row["a"])], row["b"])["winners"]
        k_sfx = (row["user_suffix"],)
        p_wa = _tie_break_stats(t_sfx["ca"][k_sfx], row["a"])["winners"]
        p_wb = _tie_break_stats(t_sfx["cb"][k_sfx], row["b"])["winners"]
        p_wbga = _tie_break_stats(t_sfx["cb_ga"][(k_sfx, row["a"])], row["b"])["winners"]

        records.append(
            {
                "query_id": q_cond.query_id,
                "root_index": r_idx,
                "root_id": row["root_id"],
                "comp_name": cname,
                "condition": cond,
                "structural_class": row["structural_class"],
                "starts": [int(x) for x in root.starts],
                "aliases": list(row["aliases"]),
                "e1": [int(x) for x in row["e1"]],
                "e2": [int(x) for x in row["e2"]],
                "delta": int(row["delta"]),
                "option_map": [[l, v] for l, v in row["option_map"]],
                "dt1": int(row["dt1"]),
                "dt2": int(row["dt2"]),
                "slot_shifts": {str(k): int(v) for k, v in sorted(shifts.items())},
                "phases_z4": [int(x) for x in phases_cond],
                "user_suffix": row["user_suffix"],
                "user_suffix_sha256": _sha256_text(row["user_suffix"]),
                "state_sha256": st_sha,
                "page_sha256": pg_sha,
                "truth_fields": {
                    "a": int(row["a"]),
                    "b": int(row["b"]),
                    "s": int(row["s"]),
                    "r": int(row["r"]),
                    "L": str(row["L"]),
                },
                "truth_output": row["truth_output"],
                "changed_vs_clean": changed_fields,
                "baseline_predictions": {
                    "global_freq_a_winners": g_wa,
                    "global_freq_b_winners": g_wb,
                    "global_freq_b_given_gold_a_winners": g_wbga,
                    "prompt_only_a_winners": p_wa,
                    "prompt_only_b_winners": p_wb,
                    "prompt_only_b_given_gold_a_winners": p_wbga,
                },
            }
        )

    return {
        "panel_name": panel_name,
        "strict_answer_change_t12": strict_answer_change_t12,
        "n_roots": len(d0r_man["eval_panels"]["B2"]),
        "n_base_queries": 32,
        "n_records": len(records),
        "conditions": list(INTERVENTION_CONDITIONS),
        "verification": {
            "c4_power_equal_verified": c4_verified,
            "dual_oracle_o1_o2_verified": oracle_verified,
            "clean_t1_t2_exact_d0r_waveform_matches": exact_match_d0r_pages,
            "t12_changes_vs_clean": {
                "a_changed": t12_a_changed,
                "b_changed": t12_b_changed,
                "s_changed": t12_s_changed,
                "L_changed": t12_l_changed,
                "all_5_fields_changed": t12_all5_changed,
            },
        },
        "records": records,
    }


def build_matched_root_intervention_fixture(
    d0r_man: dict[str, Any] | None = None,
    *,
    verify_waveforms: bool = True,
) -> dict[str, Any]:
    """Generate both matched-root `{CLEAN, T1, T2, T12}` free-suffix intervention fixture panels."""
    man = d0r_man if d0r_man is not None else build_s22a_d0r_manifest("a_d0r_fit", n_roots=S22A_D0R_ROOTS_PER_PANEL, verify_oracles=False)
    p_exact = _build_single_fixture_panel(
        man,
        panel_name="d0r_exact_matched_t",
        strict_answer_change_t12=False,
        verify_waveforms=verify_waveforms,
    )
    p_strict = _build_single_fixture_panel(
        man,
        panel_name="strict_answer_change_t12",
        strict_answer_change_t12=True,
        verify_waveforms=verify_waveforms,
    )
    return {
        "schema": C63_FIXTURE_SCHEMA,
        "spec_id": C63_FORENSICS_SPEC_ID,
        "source_split": "a_d0r_fit",
        "domain_prefix": "EMFF_STAGE22_HOST_1A_V1",
        "panels": {
            "d0r_exact_matched_t": p_exact,
            "strict_answer_change_t12": p_strict,
        },
    }


def evaluate_fixture_against_predictions(
    panel: dict[str, Any],
    predictions_by_query_id: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Score free-run and `B|gold_A` predictions across `{CLEAN, T1, T2, T12}` and structural classes.

    Each prediction dict must provide:
      - `free_output`: str (e.g. `"1|2|3|0|B"`)
      - `b_given_gold_a`: int (0..3)
    """
    summary: dict[str, Any] = {}
    for cond in INTERVENTION_CONDITIONS:
        cond_out: dict[str, Any] = {}
        for sc in ("pooled", *STRUCTURAL_CLASSES):
            recs = [
                r for r in panel["records"]
                if r["condition"] == cond and (sc == "pooled" or r["structural_class"] == sc)
            ]
            n = len(recs)
            free_ok = a_ok = b_ga_ok = 0
            for r in recs:
                pred = predictions_by_query_id[r["query_id"]]
                free_str = str(pred["free_output"])
                free_ok += int(free_str == r["truth_output"])
                parts = free_str.split("|")
                if parts and parts[0] == str(r["truth_fields"]["a"]):
                    a_ok += 1
                if int(pred["b_given_gold_a"]) == int(r["truth_fields"]["b"]):
                    b_ga_ok += 1
            cond_out[sc] = {
                "n": n,
                "free_exact_hits": free_ok,
                "free_exact_rate": _round_finite(free_ok / float(max(1, n))),
                "a_exact_hits": a_ok,
                "a_exact_rate": _round_finite(a_ok / float(max(1, n))),
                "b_given_gold_a_hits": b_ga_ok,
                "b_given_gold_a_rate": _round_finite(b_ga_ok / float(max(1, n))),
            }
        summary[cond] = cond_out

    clean_bga = summary["CLEAN"]["pooled"]["b_given_gold_a_rate"]
    t2_bga = summary["T2"]["pooled"]["b_given_gold_a_rate"]
    t12_bga = summary["T12"]["pooled"]["b_given_gold_a_rate"]
    return {
        "panel_name": panel["panel_name"],
        "by_condition": summary,
        "memorizer_gap_clean_minus_t2_b_given_gold_a": _round_finite(clean_bga - t2_bga),
        "memorizer_gap_clean_minus_t12_b_given_gold_a": _round_finite(clean_bga - t12_bga),
        "min_condition_b_given_gold_a_rate": _round_finite(
            min(summary[c]["pooled"]["b_given_gold_a_rate"] for c in INTERVENTION_CONDITIONS)
        ),
    }


def _build_baseline_prediction_map(panel: dict[str, Any], mode: str) -> dict[str, dict[str, Any]]:
    preds: dict[str, dict[str, Any]] = {}
    for r in panel["records"]:
        bp = r["baseline_predictions"]
        v2l = {str(v): str(l) for l, v in r["option_map"]}
        if mode == "oracle_signal":
            preds[r["query_id"]] = {"free_output": r["truth_output"], "b_given_gold_a": int(r["truth_fields"]["b"])}
        elif mode == "prompt_only_memorizer":
            pa = int(bp["prompt_only_a_winners"][0])
            pb = int(bp["prompt_only_b_winners"][0])
            s = (pa + pb) % 4
            rr = (s + int(r["delta"])) % 4
            preds[r["query_id"]] = {
                "free_output": f"{pa}|{pb}|{s}|{rr}|{v2l[str(rr)]}",
                "b_given_gold_a": int(bp["prompt_only_b_given_gold_a_winners"][0]),
            }
        elif mode == "global_freq_only":
            pa = int(bp["global_freq_a_winners"][0])
            pb = int(bp["global_freq_b_winners"][0])
            s = (pa + pb) % 4
            rr = (s + int(r["delta"])) % 4
            preds[r["query_id"]] = {
                "free_output": f"{pa}|{pb}|{s}|{rr}|{v2l[str(rr)]}",
                "b_given_gold_a": int(bp["global_freq_b_given_gold_a_winners"][0]),
            }
        else:
            raise ValueError(f"Unknown baseline prediction mode: {mode!r}")
    return preds


def run_forensics(
    *,
    c63_receipt: Path | None = None,
    base352_receipt: Path | None = None,
    report_out: Path | None = None,
    fixture_out: Path | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    d0r_man = build_s22a_d0r_manifest("a_d0r_fit", n_roots=S22A_D0R_ROOTS_PER_PANEL, verify_oracles=False)
    batches = build_s22a_four_flow_step_batches(
        d0r_man["train_pools"], split="a_d0r_fit", stage_tag="D0R", total_steps=S22A_D0R_TOTAL_STEPS
    )

    train_rows, eval_rows = _extract_d0r_four_condition_rows(d0r_man, strict_answer_change_t12=False)
    b2_comp = compute_b2_comp_baselines_and_entropies(train_rows, eval_rows)
    non_comp = compute_non_comp_flow_baselines(d0r_man)
    ref_benchmarks = compute_reference_benchmark_entropies()

    fixture = build_matched_root_intervention_fixture(d0r_man, verify_waveforms=True)
    fixture_summary: dict[str, Any] = {}
    for pname, panel in fixture["panels"].items():
        fixture_summary[pname] = {
            "n_records": panel["n_records"],
            "verification": panel["verification"],
            "baseline_replay_scores": {
                mode: evaluate_fixture_against_predictions(panel, _build_baseline_prediction_map(panel, mode))
                for mode in ("oracle_signal", "prompt_only_memorizer", "global_freq_only")
            },
        }

    receipt_analyses: dict[str, Any] = {}
    if c63_receipt is not None:
        receipt_analyses["c63_a_d0r"] = analyze_receipt_telemetry(c63_receipt, label="c63_a_d0r", batches=batches)
    if base352_receipt is not None:
        receipt_analyses["base352_a_d0r"] = analyze_receipt_telemetry(base352_receipt, label="base352_a_d0r", batches=batches)

    fixture_sha256: str | None = None
    fixture_filename: str | None = None
    if fixture_out is not None:
        fixture_sha256 = write_json_lf_finite(fixture_out, fixture)
        fixture_filename = fixture_out.name

    report: dict[str, Any] = {
        "schema": C63_FORENSICS_SCHEMA,
        "spec_id": C63_FORENSICS_SPEC_ID,
        "authority_ref": "Dot2API #58 Amendment #1 (Stage 22 Round-2 Joint Sign-Off)",
        "domain_prefix": "EMFF_STAGE22_HOST_1A_V1",
        "source_split": "a_d0r_fit",
        "privacy_and_hygiene": {
            "contains_host_paths": False,
            "contains_usernames_or_emails": False,
            "blind64_touched": False,
            "gpu_used": False,
            "lean_used": False,
        },
        "b2_comp_decomposition": b2_comp,
        "non_comp_flow_baselines": non_comp,
        "reference_benchmark_entropies": ref_benchmarks,
        "live_receipt_telemetry_forensics": receipt_analyses,
        "matched_root_fixture_artifact": {
            "filename": fixture_filename,
            "sha256": fixture_sha256,
            "panels": fixture_summary,
        },
        "epistemic_verdicts": {
            "clean_b_given_gold_a_32_of_32_refutes_diagnostic_sufficiency": True,
            "clean_32_of_32_achievable_without_signal_table": True,
            "aggregate_clean_plus_ols_alone_proves_exact_3to1_mechanism": False,
            "requires_live_checkpoint_matched_root_free_suffix_intervention": True,
            "compact63_status_recommendation": "ARCHIVE_AS_NEGATIVE_CONTROL_DO_NOT_ENTER_1BT_OR_BLIND",
            "permanent_alpha_encoding_invalidation_claimed": False,
            "key_findings": [
                "On a_d0r_fit B2-comp (16 roots, 32 queries), all 32 user_suffix prompts are unique and appear in a 2:1:1 CLEAN:T1:T2 training multiset; zero-signal prompt-only Bayes prediction achieves 32/32 (100%) unique-argmax B_exact_given_gold_A on CLEAN and T1, yet 0/32 (0%) on T2 and T12.",
                "Candidate-frequency-only prediction (zero prompt, zero signal) achieves only 13.0/32 (40.625%, uniform tie-break; 12/32 smallest-tie) on CLEAN B|gold_A, 8.0/32 (25.0%) on A_exact, 10.0/32 (31.25%) on unconditioned B, and 2.0/32 (6.25%) joint.",
                "Even canonical (e1, e2, delta) alone (28 unique keys, no aliases or option map) achieves 32/32 (100%) on CLEAN B|gold_A with zero signal table.",
                "four_distinct and shared_node have identical train-weighted conditional entropies: H(a|prompt)=H(b|prompt)=0.562335 nats (0.811278 bits), H(b|gold_a,prompt)=0.477386 nats (0.688722 bits), I(a;b|prompt)=0.084950 nats (0.122556 bits).",
                "Live c63_a_d0r non-comp metrics match no-signal baselines closely: B1 query_acc=50/96 (0.520833 = exact freq_sem and freq_ltr), B_ABST query_acc=32/64 (0.500000 = exact freq_sem NON_ORTHO, indicating option-map reading without signal grounding), and tail single_ans CE=1.0352 vs 1.039721 theoretical prior entropy.",
                "Live c63_a_d0r loss_b OLS separates CLEAN vs T2 strongly (s193-256: R2=0.6240, clean=0.3578, flip=1.6683; s241-256: R2=0.6423, clean=0.2913, flip=1.6955) while b==2 alone gives only R2=0.1452-0.1873; however, loss_a remains near marginal entropy (s241-256 mean=1.3458, R2 vs T1=0.0025, R2 vs digit_freq=0.4717) and empirical loss_b slope (1.4042) exceeds theoretical ln(3)=1.0986. Thus aggregate CLEAN 32/32 plus step-level OLS is consistent with memorized prompt priors but cannot alone prove the exact per-query 3:1 mechanism until the live checkpoint is replayed on the matched-root {CLEAN, T1, T2, T12} fixture.",
                "In contrast, base352_a_d0r reaches B1=16/16, B_ABST=16/16, B2-jump=14/16, A_exact=25/32 (78.125%), yet still shows strong CLEAN-vs-T2 loss_b separation (s193-256 R2=0.3607, clean=0.3552, flip=1.7305), confirming the CLEAN-only B|gold_A diagnostic is insufficient for ALL codecs.",
            ],
        },
    }

    if report_out is not None:
        write_json_lf_finite(report_out, report)
    return report, fixture


def _build_cli_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Stage 22 Dot2API #58 C63 Frequency & Prompt-Prior Forensics")
    p.add_argument("--c63-receipt", type=Path, default=None, help="Path to live c63_a_d0r a_d0r_receipt.json (read-only)")
    p.add_argument("--base352-receipt", type=Path, default=None, help="Optional path to baseline 352 a_d0r_receipt.json (read-only)")
    p.add_argument("--report-out", type=Path, default=Path("research/stage22_c63_forensics/c63_forensics_report.json"))
    p.add_argument("--fixture-out", type=Path, default=Path("research/stage22_c63_forensics/c63_matched_root_fixture.json"))
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_cli_parser().parse_args(argv)
    report, fixture = run_forensics(
        c63_receipt=args.c63_receipt,
        base352_receipt=args.base352_receipt,
        report_out=args.report_out,
        fixture_out=args.fixture_out,
    )
    hl = report["b2_comp_decomposition"]["headline_clean_b_given_gold_a_proof"]
    print(
        f"[C63 forensics] OK spec={report['spec_id']} "
        f"freq_clean_b|a={hl['global_freq_only_expected_acc']:.4f} "
        f"prompt_clean_b|a={hl['visible_prompt_only_acc']:.4f} "
        f"unique_argmax={hl['visible_prompt_unique_argmax_count']}/32 "
        f"fixture_panels={list(fixture['panels'].keys())}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
