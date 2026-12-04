"""EM-FloatFormer Stage 12 Pilot — 2x2 Replacement Attribution & Analytic Certificates (Feature F8).

Computes on frozen ``B0`` and ``B+`` checkpoints:
  - Exact 2x2 same-readout replacement attribution matrix across
    ``(p*, C*)``, ``(p*, C_theta)``, ``(p_hat, C*)``, and ``(p_hat, C_theta)``
  - Per-item analytic query-error certificates:
      P1/P3: ``(max_j m_j - min_j m_j) * TV(p_hat_1, p*) < |m^T p* - tau^2|``
      P2:    ``(max_j m_j - min_j m_j) * (TV(p_hat_1, p_A*) + TV(p_hat_2, p_B*)) < |m^T p_A* - m^T p_B*|``
  - All 6 exact row-level lists:
      ``rows_fixed_by_true_query``
      ``rows_broken_by_true_query``
      ``rows_fixed_by_exact_comparator``
      ``rows_broken_by_exact_comparator``
      ``rows_wrong_under_both_single_replacements``
      ``certificate_verified_error_rows``
"""
from __future__ import annotations

import math
import sys
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch

_REPO_ROOT = Path(__file__).resolve().parents[2]
_STAGE10_COMMON = _REPO_ROOT / "research" / "stage10" / "common"
_STAGE10_QWEN = _REPO_ROOT / "research" / "stage10" / "qwen"
for _p in (str(_REPO_ROOT), str(_STAGE10_COMMON), str(_STAGE10_QWEN)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import baselines  # noqa: E402
from research.stage12_pilot import bridge_v12 as b12  # noqa: E402
from research.stage12_pilot import challenge_set as cs  # noqa: E402
from research.stage12_pilot import data_loader as dl  # noqa: E402
from research.stage12_pilot import eval_v12 as ev12  # noqa: E402


def _eval_c_star_on_queries(
    ev: Mapping[str, Any],
    m_old: np.ndarray,
    m_safe: np.ndarray,
    trusted: bool,
    p1: np.ndarray,
    p2: np.ndarray,
) -> str:
    prim = str(ev["primitive"]).upper()
    active_win = str(ev["active_window"])
    m = m_safe if active_win == "safe" else m_old

    if prim in ("P1", "P3"):
        tau = float(ev["threshold"])
        e = float(np.dot(m, p1))
        amp = math.sqrt(max(0.0, e))
        if prim == "P1":
            return "S1:HI ANS:YES" if amp >= tau else "S1:LO ANS:NO"
        s1 = "SAFE" if trusted else "OLD"
        ans = "YES" if amp >= tau else "NO"
        return f"S1:{s1} ANS:{ans}"

    if prim == "P2":
        e_a = float(np.dot(m, p1))
        e_b = float(np.dot(m, p2))
        if str(ev["direction"]) == "weaker":
            pick = "A" if e_a <= e_b else "B"
        else:
            pick = "A" if e_a >= e_b else "B"
        return f"S1:{pick} ANS:{pick}"

    raise ValueError(f"Unsupported primitive {prim!r}")


def _index_predictions(
    rows: Sequence[Mapping[str, Any]],
    preds: Sequence[Mapping[str, Any]],
) -> list[str]:
    assert len(preds) == len(rows), f"Prediction length {len(preds)} != rows length {len(rows)}"
    by_id: dict[str, str] = {}
    all_have_id = all("example_id" in p for p in preds)
    if all_have_id:
        for p in preds:
            by_id[str(p["example_id"])] = str(p.get("raw_output", p.get("raw_text", "")))
        if all(str(r["example_id"]) in by_id for r in rows):
            return [by_id[str(r["example_id"])] for r in rows]
    return [str(p.get("raw_output", p.get("raw_text", ""))) for p in preds]


def _score_single(raw_output: str, target_str: str, primitive: str) -> tuple[bool, bool, bool]:
    t_kv = baselines.parse_kv_fields(target_str)
    p_info = ev12.parse_atomic_prediction(raw_output, primitive)
    exact_ok = bool(p_info["legal"] and p_info["s1"] == t_kv.get("S1") and p_info["ans"] == t_kv.get("ANS"))
    ans_ok = bool(p_info["legal"] and p_info["ans"] == t_kv.get("ANS"))
    s1_ok = bool(p_info["legal"] and p_info["s1"] == t_kv.get("S1"))
    return exact_ok, ans_ok, s1_ok


def compute_2x2_and_certificates(
    rows: Sequence[Mapping[str, Any]],
    preds_pstar_ctheta: Sequence[Mapping[str, Any]],
    preds_phat_ctheta: Sequence[Mapping[str, Any]],
    p_hat_by_id: Mapping[str, Any],
) -> dict[str, Any]:
    """Compute the 2x2 replacement attribution matrix, per-item analytic certificates, and 6 row lists."""
    n = len(rows)
    if n == 0:
        raise ValueError("rows must be non-empty")

    star_theta_raws = _index_predictions(rows, preds_pstar_ctheta)
    hat_theta_raws = _index_predictions(rows, preds_phat_ctheta)

    counts = {
        "p_star_c_star": [0, 0, 0],
        "p_star_c_theta": [0, 0, 0],
        "p_hat_c_star": [0, 0, 0],
        "p_hat_c_theta": [0, 0, 0],
    }

    per_item_certificates: list[dict[str, Any]] = []
    rows_fixed_by_true_query: list[str] = []
    rows_broken_by_true_query: list[str] = []
    rows_fixed_by_exact_comparator: list[str] = []
    rows_broken_by_exact_comparator: list[str] = []
    rows_wrong_under_both_single_replacements: list[str] = []
    certificate_verified_error_rows: list[str] = []

    for i, r in enumerate(rows):
        eid = str(r["example_id"])
        prompt = str(r["prompt"])
        pkt_hex = str(r["packet_hex"])
        ev = cs.evaluate_quantized_atomic(prompt, pkt_hex)
        prim = str(r.get("primitive", ev["primitive"])).upper()
        target_str = str(r.get("target", ev["target"]))

        unp = dl.unpack_packet_hex(pkt_hex)
        qo = unp["q_old"]
        qs = unp["q_safe"]
        m_old = (qo.real * qo.real + qo.imag * qo.imag).astype(np.float64)
        m_safe = (qs.real * qs.real + qs.imag * qs.imag).astype(np.float64)
        trusted = bool(unp["flags"]["update_accepted"])

        p1_star, p2_star = dl.extract_true_queries_from_prompt(prompt, prim)
        if eid not in p_hat_by_id:
            raise KeyError(f"p_hat_by_id missing example_id {eid!r}")
        p_hat = np.asarray(p_hat_by_id[eid], dtype=np.float64)
        if p_hat.shape != (2, 8):
            raise ValueError(f"Expected p_hat shape (2, 8) for {eid!r}, got {p_hat.shape}")

        raw_star_star = _eval_c_star_on_queries(ev, m_old, m_safe, trusted, p1_star, p2_star)
        raw_hat_star = _eval_c_star_on_queries(ev, m_old, m_safe, trusted, p_hat[0], p_hat[1])
        raw_star_theta = star_theta_raws[i]
        raw_hat_theta = hat_theta_raws[i]

        ok_ss, ans_ss, s1_ss = _score_single(raw_star_star, target_str, prim)
        ok_st, ans_st, s1_st = _score_single(raw_star_theta, target_str, prim)
        ok_hs, ans_hs, s1_hs = _score_single(raw_hat_star, target_str, prim)
        ok_ht, ans_ht, s1_ht = _score_single(raw_hat_theta, target_str, prim)

        for key, (ex_ok, an_ok, s1_ok) in (
            ("p_star_c_star", (ok_ss, ans_ss, s1_ss)),
            ("p_star_c_theta", (ok_st, ans_st, s1_st)),
            ("p_hat_c_star", (ok_hs, ans_hs, s1_hs)),
            ("p_hat_c_theta", (ok_ht, ans_ht, s1_ht)),
        ):
            counts[key][0] += int(ex_ok)
            counts[key][1] += int(an_ok)
            counts[key][2] += int(s1_ok)

        # Analytic query-error certificate
        m_act = m_safe if str(ev["active_window"]) == "safe" else m_old
        span = float(np.max(m_act) - np.min(m_act))
        tv_1 = 0.5 * float(np.sum(np.abs(p_hat[0] - p1_star)))
        tv_2 = 0.5 * float(np.sum(np.abs(p_hat[1] - p2_star)))

        if prim in ("P1", "P3"):
            tau = float(ev["threshold"])
            bound = span * tv_1
            margin = abs(float(np.dot(m_act, p1_star)) - (tau * tau))
            tv = tv_1
        else:
            bound = span * (tv_1 + tv_2)
            margin = abs(float(np.dot(m_act, p1_star)) - float(np.dot(m_act, p2_star)))
            tv = 0.5 * (tv_1 + tv_2)

        cert_pass = bool(bound < margin)

        per_item_certificates.append(
            {
                "example_id": eid,
                "primitive": prim,
                "condition": str(r.get("condition", "")),
                "tv": float(tv),
                "tv_1": float(tv_1),
                "tv_2": float(tv_2),
                "span": float(span),
                "bound": float(bound),
                "margin": float(margin),
                "cert_pass": cert_pass,
                "ok_p_star_c_star": bool(ok_ss),
                "ok_p_star_c_theta": bool(ok_st),
                "ok_p_hat_c_star": bool(ok_hs),
                "ok_p_hat_c_theta": bool(ok_ht),
            }
        )

        if (not ok_ht) and ok_st:
            rows_fixed_by_true_query.append(eid)
        if ok_ht and (not ok_st):
            rows_broken_by_true_query.append(eid)
        if (not ok_ht) and ok_hs:
            rows_fixed_by_exact_comparator.append(eid)
        if ok_ht and (not ok_hs):
            rows_broken_by_exact_comparator.append(eid)
        if (not ok_st) and (not ok_hs):
            rows_wrong_under_both_single_replacements.append(eid)
        if cert_pass and (not ok_ht):
            certificate_verified_error_rows.append(eid)

    matrix: dict[str, dict[str, Any]] = {}
    for cell_name, (ex_c, an_c, s1_c) in counts.items():
        matrix[cell_name] = {
            "n": n,
            "exact_count": int(ex_c),
            "exact_acc": float(ex_c / n),
            "ans_acc": float(an_c / n),
            "s1_acc": float(s1_c / n),
        }

    row_lists = {
        "rows_fixed_by_true_query": rows_fixed_by_true_query,
        "rows_broken_by_true_query": rows_broken_by_true_query,
        "rows_fixed_by_exact_comparator": rows_fixed_by_exact_comparator,
        "rows_broken_by_exact_comparator": rows_broken_by_exact_comparator,
        "rows_wrong_under_both_single_replacements": rows_wrong_under_both_single_replacements,
        "certificate_verified_error_rows": certificate_verified_error_rows,
    }

    return {
        "n_rows": n,
        "matrix": matrix,
        "per_item_certificates": per_item_certificates,
        "row_lists": row_lists,
        "summary_counts": {
            "cert_pass_count": sum(1 for c in per_item_certificates if c["cert_pass"]),
            **{k: len(v) for k, v in row_lists.items()},
        },
    }


@torch.inference_mode()
def evaluate_pstar_ctheta_from_checkpoint(
    backbone: torch.nn.Module,
    tokenizer: Any,
    train_stats: Mapping[str, Any],
    checkpoint_path: str | Path,
    rows: Sequence[Mapping[str, Any]],
    *,
    device: torch.device | str | None = None,
    dtype: torch.dtype | None = None,
    max_new_tokens: int = b12.MAX_NEW_TOKENS,
    use_cache: bool = True,
    max_bucket_bs: int = 32,
) -> list[dict[str, Any]]:
    """Evaluate (p*, C_theta) by copying frozen R_E, R_F, format_adapter from B0/B+ checkpoint onto Arm O."""
    first_p = next(backbone.parameters())
    dev = torch.device(device) if device is not None else first_p.device
    dt = dtype if dtype is not None else first_p.dtype

    ckpt_path = Path(checkpoint_path)
    try:
        payload = torch.load(ckpt_path, map_location=dev, weights_only=True)
    except Exception:
        payload = torch.load(ckpt_path, map_location=dev, weights_only=False)

    if payload.get("arm") not in ("B0", "B+", "O"):
        raise ValueError(f"Expected B0/B+/O checkpoint for (p*, C_theta), got {payload.get('arm')!r}")

    o_bridge = b12.Stage12Bridge(
        backbone=backbone,
        tokenizer=tokenizer,
        train_stats=train_stats,
        arm="O",
        device=dev,
        dtype=dt,
        use_grad_ckpt=False,
    )
    if int(payload.get("hidden_size", -1)) != o_bridge.hidden_size:
        raise ValueError(
            f"Checkpoint hidden_size {payload.get('hidden_size')} != bridge hidden_size {o_bridge.hidden_size}"
        )
    o_bridge.R_E.load_state_dict({k: v.to(device=dev) for k, v in payload["R_E"].items()})
    o_bridge.R_F.load_state_dict({k: v.to(device=dev) for k, v in payload["R_F"].items()})
    o_bridge.format_adapter.load_state_dict({k: v.to(device=dev) for k, v in payload["format_adapter"].items()})
    o_bridge.eval()
    for p in o_bridge.parameters():
        p.requires_grad_(False)

    prompts: list[str] = []
    pkts: list[str] = []
    ex_ids: list[str] = []
    p_stars: list[np.ndarray] = []
    for r in rows:
        prompts.append(dl.format_physical_prompt(str(r["prompt"])))
        pkts.append(str(r["packet_hex"]))
        ex_ids.append(str(r["example_id"]))
        p1, p2 = dl.extract_true_queries_from_prompt(
            str(r["prompt"]),
            str(r["primitive"]) if r.get("primitive") is not None else None,
        )
        p_stars.append(np.stack([p1, p2], axis=0))

    preds = o_bridge.greedy_generate_batch(
        prompts,
        pkts,
        mode="normal",
        oracle_p=np.asarray(p_stars, dtype=np.float32),
        use_format_adapter=True,
        max_new_tokens=int(max_new_tokens),
        use_cache=bool(use_cache),
        max_bucket_bs=int(max_bucket_bs),
        example_ids=ex_ids,
    )
    assert len(preds) == len(rows)
    return [
        {
            "example_id": ex_ids[i],
            "raw_output": str(preds[i].get("raw_output", preds[i].get("raw_text", ""))),
            "raw_text": str(preds[i].get("raw_text", preds[i].get("raw_output", ""))),
        }
        for i in range(len(rows))
    ]
