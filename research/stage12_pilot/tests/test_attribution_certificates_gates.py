"""Tier 1/2/3 Tests: 2x2 Attribution Matrix, Analytic Certificates, Cluster Bootstrap & G0-G5 Gates."""
from __future__ import annotations

import inspect
import math
from typing import Any

import numpy as np
import pytest

import contracts

from conftest import read_jsonl


def _call_2x2(
    attribution_v12_mod,
    rows: list[dict[str, Any]],
    preds_pstar_ctheta: list[dict[str, Any]],
    preds_phat_ctheta: list[dict[str, Any]],
    p_hat_by_id: dict[str, np.ndarray],
) -> dict[str, Any]:
    fn = attribution_v12_mod.compute_2x2_and_certificates
    sig = inspect.signature(fn)
    kw: dict[str, Any] = {}
    for pname in sig.parameters:
        if pname == "rows":
            kw[pname] = rows
        elif "pstar" in pname:
            kw[pname] = preds_pstar_ctheta
        elif "phat" in pname and "by_id" not in pname:
            kw[pname] = preds_phat_ctheta
        elif "by_id" in pname or pname == "p_hat_by_id":
            kw[pname] = p_hat_by_id
    return fn(**kw)


def _make_p1_row(
    idx: int,
    q_safe_vals: list[float],
    *,
    tau: float = 1.20,
    coeff0: float = 1.0,
    target: str = "S1:HI ANS:YES",
) -> dict[str, Any]:
    q_old = np.zeros(8, dtype=np.complex128)
    q_safe = np.array(q_safe_vals, dtype=np.complex128)
    pkt = contracts.pack_record_packet(q_old, q_safe, flags_0=0x13, flags_1=0x22).hex()
    return {
        "example_id": f"synth_{idx}",
        "record_id": f"synth_rec_{idx}",
        "primitive": "P1",
        "prompt": f"P={coeff0:.2f}e0. Report whether safe channel amplitude >= {tau:.2f}.",
        "packet_hex": pkt,
        "target": target,
    }


def _extract_cell_acc(res: dict[str, Any], cell_candidates: tuple[str, ...]) -> float:
    matrix = res.get("matrix") or res.get("cells") or res
    for k in cell_candidates:
        if k in matrix:
            val = matrix[k]
            return float(val["exact_acc"] if isinstance(val, dict) else val)
    raise KeyError(f"Could not find any of {cell_candidates} in {sorted(matrix.keys())}")


def _extract_row_id_set(res: dict[str, Any], list_key: str) -> set[str]:
    container = res.get("row_lists", res)
    items = container[list_key]
    out: set[str] = set()
    for item in items:
        if isinstance(item, dict):
            out.add(str(item["example_id"]))
        else:
            out.add(str(item))
    return out


# ---------------------------------------------------------------------------
# 5 Attribution, Certificate, Cluster Bootstrap & G0-G5 Gate Tests
# ---------------------------------------------------------------------------


def test_attribution_2x2_pstar_cstar_is_100_percent(
    dev_rows: list[dict[str, Any]],
    data_loader_mod,
    attribution_v12_mod,
) -> None:
    p_hat_by_id: dict[str, np.ndarray] = {}
    preds_dummy: list[dict[str, Any]] = []
    for row in dev_rows:
        p1, p2 = data_loader_mod.extract_true_queries_from_prompt(row["prompt"], row["primitive"])
        p_hat_by_id[row["example_id"]] = np.stack([p1, p2], axis=0)
        preds_dummy.append({"example_id": row["example_id"], "raw_text": row["target"]})

    res = _call_2x2(attribution_v12_mod, dev_rows, preds_dummy, preds_dummy, p_hat_by_id)
    acc_star_star = _extract_cell_acc(
        res, ("p_star_c_star", "pstar_cstar", "(p*, C*)", "p_star__C_star")
    )
    acc_hat_star = _extract_cell_acc(
        res, ("p_hat_c_star", "phat_cstar", "(p_hat, C*)", "p_hat__C_star")
    )
    assert acc_star_star == 1.0
    assert acc_hat_star == 1.0


def test_attribution_2x2_matrix_and_exact_row_lists(attribution_v12_mod) -> None:
    # Deterministic 8-row fixture covering all 2^3 = 8 combinations of
    # (ok_hat_theta, ok_star_theta, ok_hat_star) with ok_star_star == True on all 8.
    # m_safe = [2.25, 0.25, 0, ...], tau = 1.20 (tau^2 = 1.44), margin = 0.81.
    q_safe = [1.5, 0.5, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    p_good = np.array([[0.95, 0.05, 0, 0, 0, 0, 0, 0], [0.95, 0.05, 0, 0, 0, 0, 0, 0]], dtype=np.float64)
    p_bad = np.array([[0.10, 0.90, 0, 0, 0, 0, 0, 0], [0.10, 0.90, 0, 0, 0, 0, 0, 0]], dtype=np.float64)

    rows: list[dict[str, Any]] = []
    preds_pstar_ctheta: list[dict[str, Any]] = []
    preds_phat_ctheta: list[dict[str, Any]] = []
    p_hat_by_id: dict[str, np.ndarray] = {}

    exp_fixed_q: set[str] = set()
    exp_broken_q: set[str] = set()
    exp_fixed_c: set[str] = set()
    exp_broken_c: set[str] = set()
    exp_both_wrong: set[str] = set()
    exp_cert_err: set[str] = set()

    for idx in range(8):
        ok_hat_theta = bool((idx >> 2) & 1)
        ok_star_theta = bool((idx >> 1) & 1)
        ok_hat_star = bool(idx & 1)
        cert_pass = ok_hat_star  # p_good gives bound=0.1125 < 0.81; p_bad gives bound=2.025 > 0.81

        row = _make_p1_row(idx, q_safe, tau=1.20, target="S1:HI ANS:YES")
        eid = row["example_id"]
        rows.append(row)
        p_hat_by_id[eid] = p_good.copy() if ok_hat_star else p_bad.copy()
        preds_pstar_ctheta.append(
            {"example_id": eid, "raw_text": "S1:HI ANS:YES" if ok_star_theta else "S1:LO ANS:NO"}
        )
        preds_phat_ctheta.append(
            {"example_id": eid, "raw_text": "S1:HI ANS:YES" if ok_hat_theta else "S1:LO ANS:NO"}
        )

        if (not ok_hat_theta) and ok_star_theta:
            exp_fixed_q.add(eid)
        if ok_hat_theta and (not ok_star_theta):
            exp_broken_q.add(eid)
        if (not ok_hat_theta) and ok_hat_star:
            exp_fixed_c.add(eid)
        if ok_hat_theta and (not ok_hat_star):
            exp_broken_c.add(eid)
        if (not ok_star_theta) and (not ok_hat_star):
            exp_both_wrong.add(eid)
        if cert_pass and (not ok_hat_theta):
            exp_cert_err.add(eid)

    res = _call_2x2(attribution_v12_mod, rows, preds_pstar_ctheta, preds_phat_ctheta, p_hat_by_id)
    assert _extract_cell_acc(res, ("p_star_c_star", "pstar_cstar", "(p*, C*)", "p_star__C_star")) == 1.0
    assert _extract_cell_acc(res, ("p_star_c_theta", "pstar_ctheta", "(p*, C_theta)", "p_star__C_theta")) == 0.5
    assert _extract_cell_acc(res, ("p_hat_c_star", "phat_cstar", "(p_hat, C*)", "p_hat__C_star")) == 0.5
    assert _extract_cell_acc(res, ("p_hat_c_theta", "phat_ctheta", "(p_hat, C_theta)", "p_hat__C_theta")) == 0.5

    assert _extract_row_id_set(res, "rows_fixed_by_true_query") == exp_fixed_q
    assert _extract_row_id_set(res, "rows_broken_by_true_query") == exp_broken_q
    assert _extract_row_id_set(res, "rows_fixed_by_exact_comparator") == exp_fixed_c
    assert _extract_row_id_set(res, "rows_broken_by_exact_comparator") == exp_broken_c
    assert _extract_row_id_set(res, "rows_wrong_under_both_single_replacements") == exp_both_wrong
    assert _extract_row_id_set(res, "certificate_verified_error_rows") == exp_cert_err


def test_analytic_certificate_tv_tightness_and_edge_cases(attribution_v12_mod) -> None:
    def _cert_eval(row: dict[str, Any], p_hat_2x8: np.ndarray) -> dict[str, Any]:
        pred_wrong = [{"example_id": row["example_id"], "raw_text": "S1:INVALID ANS:NO"}]
        res = _call_2x2(
            attribution_v12_mod,
            [row],
            pred_wrong,
            pred_wrong,
            {row["example_id"]: p_hat_2x8},
        )
        items = res.get("per_item_certificates") or res.get("certificates") or res.get("items")
        assert isinstance(items, list) and len(items) == 1
        return items[0]

    # 1. Exact TV = 0.5 * ||p_hat - p^*||_1 & tightness equality
    # q_safe = [0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0], all exact int8/32.0
    q_stair = [0.25 * (j + 1) for j in range(8)]
    row_tight = _make_p1_row(0, q_stair, tau=1.50, target="S1:LO ANS:NO")
    m_stair = np.array([v ** 2 for v in q_stair], dtype=np.float64)
    p_star = np.array([1.0, 0, 0, 0, 0, 0, 0, 0], dtype=np.float64)
    t = 0.25
    p_hat_tight = np.array([1.0 - t, 0, 0, 0, 0, 0, 0, t], dtype=np.float64)
    c_tight = _cert_eval(row_tight, np.stack([p_hat_tight, p_hat_tight]))
    tv_val = float(c_tight["tv"] if "tv" in c_tight else c_tight["tv_1"])
    assert tv_val == pytest.approx(0.25, abs=1e-12)
    expected_bound = (float(np.max(m_stair)) - float(np.min(m_stair))) * 0.25
    actual_err = abs(float(np.dot(m_stair, p_hat_tight - p_star)))
    assert float(c_tight["bound"]) == pytest.approx(expected_bound, abs=1e-10)
    assert actual_err == pytest.approx(expected_bound, abs=1e-10)

    # 2. Constant channel: max(m) == min(m) -> bound == 0.0 -> cert_pass True for any p_hat
    row_const = _make_p1_row(1, [1.0] * 8, tau=0.50, target="S1:HI ANS:YES")
    p_e7 = np.zeros((2, 8), dtype=np.float64)
    p_e7[:, 7] = 1.0
    c_const = _cert_eval(row_const, p_e7)
    assert float(c_const["bound"]) == pytest.approx(0.0, abs=1e-12)
    assert bool(c_const["cert_pass"]) is True

    # 3. Exact boundary bound == margin must FAIL strict '<', while bound < margin passes
    # q_safe = [1.0, 0, ...], tau = 0.5 -> tau^2 = 0.25 -> margin = 0.75, span = 1.0
    row_bnd = _make_p1_row(2, [1.0] + [0.0] * 7, tau=0.50, target="S1:HI ANS:YES")
    p_eq_bnd = np.array([[0.25, 0.75, 0, 0, 0, 0, 0, 0], [0.25, 0.75, 0, 0, 0, 0, 0, 0]])
    c_eq = _cert_eval(row_bnd, p_eq_bnd)
    assert float(c_eq["bound"]) == pytest.approx(float(c_eq["margin"]), abs=1e-12)
    assert bool(c_eq["cert_pass"]) is False

    p_strict_ok = np.array([[0.26, 0.74, 0, 0, 0, 0, 0, 0], [0.26, 0.74, 0, 0, 0, 0, 0, 0]])
    c_ok = _cert_eval(row_bnd, p_strict_ok)
    assert bool(c_ok["cert_pass"]) is True

    # 4. P2 two-head sum bound: individual TVs < margin/span, but sum >= margin/span -> cert_pass False!
    pkt_p2 = contracts.pack_record_packet(
        np.zeros(8), np.array([2.0] + [0.0] * 7), flags_0=0x13, flags_1=0x22
    ).hex()
    # A = 1.0e0 -> p_A = e_0 (pow_A = 4.0); B = 0.6e0 + 0.8e1 -> p_B = [0.36, 0.64, ...] (pow_B = 1.44); diff = 2.56
    # span = 4.0. If TV_1 = 0.40, TV_2 = 0.35 -> individual bounds 1.60, 1.40 < 2.56, sum = 3.00 > 2.56 -> False!
    row_p2 = {
        "example_id": "synth_p2_sum",
        "record_id": "synth_p2_rec",
        "primitive": "P2",
        "prompt": "A=1.00e0, B=0.60e0+0.80e1. Report the stronger probe on the safe channel.",
        "packet_hex": pkt_p2,
        "target": "S1:A ANS:A",
    }
    p_p2_pass = np.array([[0.80, 0.20, 0, 0, 0, 0, 0, 0], [0.16, 0.84, 0, 0, 0, 0, 0, 0]])  # TV1=0.20, TV2=0.20 -> bound=1.60 < 2.56
    c_p2_pass = _cert_eval(row_p2, p_p2_pass)
    assert bool(c_p2_pass["cert_pass"]) is True

    p_p2_fail = np.array([[0.60, 0.40, 0, 0, 0, 0, 0, 0], [0.01, 0.99, 0, 0, 0, 0, 0, 0]])  # TV1=0.40, TV2=0.35 -> bound=3.00 > 2.56
    c_p2_fail = _cert_eval(row_p2, p_p2_fail)
    assert bool(c_p2_fail["cert_pass"]) is False

    # 5. Soundness theorem across 200 random valid cases: cert_pass => C^*(p_hat) == C^*(p^*)
    rng = np.random.default_rng(12001)
    synth_rows: list[dict[str, Any]] = []
    synth_preds: list[dict[str, Any]] = []
    synth_phat: dict[str, np.ndarray] = {}
    for i in range(200):
        q_s = rng.integers(-64, 65, size=8).astype(np.float64) / 32.0
        m_s = q_s ** 2
        amp0 = math.sqrt(float(m_s[0]))
        tau = round(max(0.2, min(3.5, amp0 + float(rng.choice([-0.4, 0.4])))), 2)
        if abs(amp0 - tau) < 0.05:
            tau = round(amp0 + 0.35, 2)
        tgt = "S1:HI ANS:YES" if amp0 >= tau else "S1:LO ANS:NO"
        r = _make_p1_row(100 + i, q_s.tolist(), tau=tau, target=tgt)
        synth_rows.append(r)
        synth_preds.append({"example_id": r["example_id"], "raw_text": "S1:LO ANS:NO"})
        # Mix small & moderate perturbations
        eps = float(rng.uniform(0.0, 0.25))
        ph = np.zeros(8, dtype=np.float64)
        ph[0] = 1.0 - eps
        ph[1:] = eps / 7.0
        synth_phat[r["example_id"]] = np.stack([ph, ph])

    res_rand = _call_2x2(attribution_v12_mod, synth_rows, synth_preds, synth_preds, synth_phat)
    cert_items = res_rand.get("per_item_certificates") or res_rand.get("certificates") or res_rand.get("items")
    assert len(cert_items) == 200
    for r, item in zip(synth_rows, cert_items):
        if bool(item["cert_pass"]):
            # Evaluate C^*(p_hat) directly and confirm it matches target
            unpacked = contracts.unpack_record_packet(bytes.fromhex(r["packet_hex"]))
            m = np.abs(unpacked["q_safe"]) ** 2
            p_h = synth_phat[r["example_id"]][0]
            tau_val = float(r["prompt"].split(">= ")[1].rstrip("."))
            pred_cstar = "S1:HI ANS:YES" if math.sqrt(max(0.0, float(np.dot(m, p_h)))) >= tau_val else "S1:LO ANS:NO"
            assert pred_cstar == r["target"]


def test_paired_cluster_bootstrap_10k_reproducible_and_clustered(eval_v12_mod) -> None:
    fn = eval_v12_mod.paired_cluster_bootstrap
    rng = np.random.default_rng(77)
    # 32 clusters, 8 identical rows each (intra-cluster correlation = 1.0)
    cluster_vals = rng.uniform(-0.2, 0.6, size=32)
    a_vals: list[float] = []
    b_vals: list[float] = []
    cids: list[str] = []
    for c_idx, val in enumerate(cluster_vals):
        for _ in range(8):
            a_vals.append(float(val))
            b_vals.append(0.0)
            cids.append(f"rec_{c_idx}")

    r1 = fn(a_vals, b_vals, cids, n_boot=10000, seed=12001)
    r2 = fn(a_vals, b_vals, cids, n_boot=10000, seed=12001)
    assert r1["point_diff"] == r2["point_diff"]
    assert r1["ci95"] == r2["ci95"]
    assert r1["lcb95_one_sided"] == r2["lcb95_one_sided"]
    assert r1["point_diff"] == pytest.approx(float(np.mean(cluster_vals)), abs=1e-12)
    assert r1["n_clusters"] == 32

    # Unclustered row-level CI width must be strictly narrower (~sqrt(8)x narrower) than clustered CI width
    row_cids = [f"row_{i}" for i in range(len(a_vals))]
    r_row = fn(a_vals, b_vals, row_cids, n_boot=10000, seed=12001)
    width_clustered = float(r1["ci95"][1]) - float(r1["ci95"][0])
    width_row = float(r_row["ci95"][1]) - float(r_row["ci95"][0])
    assert width_clustered > 1.8 * width_row

    # Empty input check
    r_empty = fn([], [], [], n_boot=10000, seed=12001)
    assert r_empty["n"] == 0
    assert r_empty["n_clusters"] == 0
    assert r_empty["point_diff"] == 0.0


def _build_all_pass_gate_payload() -> dict[str, Any]:
    """Canonical all-passing metrics payload covering G0-G5 for A, O, B0, B+."""
    def _arm_eval(acc: float = 0.90) -> dict[str, Any]:
        return {
            "legal_rate": 0.995,
            "dev_atomic": {"exact_acc": acc, "ans_acc": acc, "s1_acc": acc, "P1": acc, "P2": acc, "P3": acc, "P3_S1": 0.95, "P3_ANS": acc},
            "challenge_set": {"exact_acc": acc, "ans_acc": acc, "s1_acc": acc, "P1": acc, "P2": acc, "P3": acc, "P3_S1": 0.95, "P3_ANS": acc},
            "w_flip_both_acc": acc,
            "w_flip_both_lcb95": acc - 0.05,
            "q_flip_both_acc": acc,
            "q_flip_both_lcb95": acc - 0.05,
            "thresh_flip_both_acc": acc,
            "dir_flip_both_acc": acc,
            "symm_perm_stability": 0.96,
            "d_donor_ans_acc": 0.85,
            "d_orig_ans_acc": 0.15,
            "p1_p2_minus_keep_flags_diff": 0.25,
            "p1_p2_minus_keep_flags_lcb95": 0.10,
            "p1_p2_minus_fixed_unif_diff": 0.20,
            "p1_p2_minus_fixed_unif_lcb95": 0.05,
            "w0_final": {"safe_recall": 0.90, "old_recall": 0.90, "L_mean_nat": 6.5, "L_lcb95_nat": 5.2},
            "g0": {
                "whitelist_pass": True,
                "fp64_kernel_audit_pass": True,
                "kernel_violations": 0,
                "gate0_pure_text_pass": True,
                "two_sided_erased_pass": True,
                "ndr_eq_keep_flags_pass": True,
                "process_isolation_pass": True,
            },
        }

    return {
        "A": _arm_eval(0.85),
        "O": _arm_eval(0.90),
        "B0": _arm_eval(0.80),
        "B+": _arm_eval(0.85),
    }


def _call_evaluate_gates(fn, payload: dict[str, Any]) -> dict[str, Any]:
    sig = inspect.signature(fn)
    params = list(sig.parameters.values())
    req_params = [
        p
        for p in params
        if p.default is inspect.Parameter.empty
        and p.kind not in (inspect.Parameter.VAR_POSITIONAL, inspect.Parameter.VAR_KEYWORD)
    ]
    if len(req_params) <= 1:
        return fn(payload)

    g0_summary = {
        "sha256_verified": True,
        "g0_pass": all(
            v["g0"]["whitelist_pass"]
            and v["g0"]["fp64_kernel_audit_pass"]
            and int(v["g0"]["kernel_violations"]) == 0
            and v["g0"]["gate0_pure_text_pass"]
            and v["g0"]["two_sided_erased_pass"]
            and v["g0"]["ndr_eq_keep_flags_pass"]
            and v["g0"]["process_isolation_pass"]
            for v in payload.values()
        ),
        **{arm: dict(v["g0"]) for arm, v in payload.items()},
    }
    kw: dict[str, Any] = {}
    for idx, p in enumerate(req_params):
        low = p.name.lower()
        if idx == 0 or any(tok in low for tok in ("arm", "payload", "metric", "report")):
            kw[p.name] = payload
        elif any(tok in low for tok in ("audit", "g0", "data")):
            kw[p.name] = g0_summary
        elif "challenge" in low or "shortcut" in low:
            kw[p.name] = {"groups_per_primitive": 32, "shortcut_pass": True}
        elif "seed" in low:
            kw[p.name] = 12001
        else:
            kw[p.name] = {}
    return fn(**kw)


def test_gates_g0_to_g5_thresholds_and_seed2_promotion(eval_v12_mod) -> None:
    fn = eval_v12_mod.evaluate_gates_g0_to_g5

    base = _build_all_pass_gate_payload()
    res_pass = _call_evaluate_gates(fn, base)
    assert res_pass["G0"]["pass"] is True
    assert res_pass["G1"]["pass"] is True
    assert res_pass["G2"]["pass"] is True
    assert res_pass["G3"]["pass"] is True
    assert res_pass["G4"]["pass"] is True
    assert res_pass["G5"]["pass"] is True
    assert res_pass["promote_to_seed2"] is True

    # 1. G0 violation -> INVALID_IMPLEMENTATION & no Seed 2
    p_g0 = _build_all_pass_gate_payload()
    p_g0["B+"]["g0"]["kernel_violations"] = 1
    p_g0["B+"]["g0"]["fp64_kernel_audit_pass"] = False
    r_g0 = _call_evaluate_gates(fn, p_g0)
    assert r_g0["G0"]["pass"] is False
    assert r_g0["status"] == "INVALID_IMPLEMENTATION"
    assert r_g0["promote_to_seed2"] is False

    # 2. G1 boundary -> STOP_FLAG_OR_FORMAT
    p_g1 = _build_all_pass_gate_payload()
    p_g1["B+"]["w0_final"]["L_mean_nat"] = 5.0  # must be strictly > 5.0
    r_g1 = _call_evaluate_gates(fn, p_g1)
    assert r_g1["G1"]["pass"] is False
    assert r_g1["status"] == "STOP_FLAG_OR_FORMAT"
    assert r_g1["promote_to_seed2"] is False

    # 2b. G2 boundary (< 0.70 on Arm A)
    p_g2 = _build_all_pass_gate_payload()
    p_g2["A"]["challenge_set"]["P1"] = 0.69
    r_g2 = _call_evaluate_gates(fn, p_g2)
    assert r_g2["G2"]["pass"] is False

    # 3. G4 causal grounding & boundaries -> STOP_NO_CAUSAL_GROUNDING
    p_g4 = _build_all_pass_gate_payload()
    p_g4["B+"]["d_orig_ans_acc"] = 0.80
    p_g4["B+"]["d_donor_ans_acc"] = 0.20
    r_g4 = _call_evaluate_gates(fn, p_g4)
    assert r_g4["G4"]["pass"] is False
    assert "STOP_NO_CAUSAL_GROUNDING" in str(r_g4["status"])
    assert r_g4["promote_to_seed2"] is False

    p_g4_orig = _build_all_pass_gate_payload()
    p_g4_orig["B+"]["d_orig_ans_acc"] = 0.31  # must be <= 0.30
    r_g4_orig = _call_evaluate_gates(fn, p_g4_orig)
    assert r_g4_orig["G4"]["pass"] is False
    assert r_g4_orig["promote_to_seed2"] is False

    p_g4_sym = _build_all_pass_gate_payload()
    p_g4_sym["B+"]["symm_perm_stability"] = 0.89  # must be >= 0.90
    r_g4_sym = _call_evaluate_gates(fn, p_g4_sym)
    assert r_g4_sym["G4"]["pass"] is False
    assert r_g4_sym["promote_to_seed2"] is False

    # 4. G5 strict LCB > 0 & point-diff thresholds
    p_g5 = _build_all_pass_gate_payload()
    p_g5["B+"]["p1_p2_minus_fixed_unif_lcb95"] = 0.0  # needs > 0
    r_g5 = _call_evaluate_gates(fn, p_g5)
    assert r_g5["G5"]["pass"] is False
    assert r_g5["promote_to_seed2"] is False

    p_g5_kf = _build_all_pass_gate_payload()
    p_g5_kf["B+"]["p1_p2_minus_keep_flags_diff"] = 0.14  # needs >= 0.15
    r_g5_kf = _call_evaluate_gates(fn, p_g5_kf)
    assert r_g5_kf["G5"]["pass"] is False
    assert r_g5_kf["promote_to_seed2"] is False

    p_g5_fu = _build_all_pass_gate_payload()
    p_g5_fu["B+"]["p1_p2_minus_fixed_unif_diff"] = 0.09  # needs >= 0.10
    r_g5_fu = _call_evaluate_gates(fn, p_g5_fu)
    assert r_g5_fu["G5"]["pass"] is False
    assert r_g5_fu["promote_to_seed2"] is False

    # 5. Seed 2 promotion rule: independent of Arm A (G2) and B0; requires O (G3) & B+ (G0,G1,G4,G5)
    p_promo_ok = _build_all_pass_gate_payload()
    p_promo_ok["A"]["challenge_set"]["P1"] = 0.40  # G2 fails
    p_promo_ok["B0"]["d_donor_ans_acc"] = 0.20      # B0 fails
    r_promo_ok = _call_evaluate_gates(fn, p_promo_ok)
    assert r_promo_ok["G2"]["pass"] is False
    assert r_promo_ok["promote_to_seed2"] is True

    p_promo_no_o = _build_all_pass_gate_payload()
    p_promo_no_o["O"]["challenge_set"]["P1"] = 0.79  # G3 fails (< 0.80)
    r_promo_no_o = _call_evaluate_gates(fn, p_promo_no_o)
    assert r_promo_no_o["G3"]["pass"] is False
    assert r_promo_no_o["promote_to_seed2"] is False

    p_g3_flip = _build_all_pass_gate_payload()
    p_g3_flip["O"]["w_flip_both_acc"] = 0.74  # G3 flip pairs < 0.75
    r_g3_flip = _call_evaluate_gates(fn, p_g3_flip)
    assert r_g3_flip["G3"]["pass"] is False
    assert r_g3_flip["promote_to_seed2"] is False
