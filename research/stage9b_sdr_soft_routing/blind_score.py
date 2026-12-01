"""Independent blind scorer for Stage 9B SDR soft-evidence routing (`--out <json>`).

Reads `routing_host.json` (solely to audit zero forbidden/leak keys & registry parity),
`streams/*_emit.jsonl`, `streams/*_actions.jsonl`, and physically isolated
`routing_truth.json`. Scores Arm 1 (unmodified natural CTTC + Pluto/OFDM controls,
honestly reporting `INCONCLUSIVE` if underpowered) and Arm 2 (paired CFO-ramp
injection, pi blind spot, and tau_2 = 2*tau_1 recovery) completely separately.
"""
from __future__ import annotations

import argparse
import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Any

import numpy as np

from soft_features import (
    cluster_sign_flip_and_boot,
    holm_bonferroni,
    paired_t_ci_and_lcb,
    wilson_interval,
)

STAGE9B_DIR = Path(__file__).resolve().parent
QUESTIONS = ("q0", "q1", "q2", "q3")
FORBIDDEN_HOST_KEYS = frozenset(
    {
        "table",
        "codebooks",
        "truth",
        "correct",
        "target_positive_I",
        "label",
        "capture",
        "capture_id",
        "capture_group",
        "acquisition_id",
        "fold",
        "session",
        "corpus",
        "device",
    }
)
FORBIDDEN_EMIT_KEYS = FORBIDDEN_HOST_KEYS | frozenset(
    {"arm", "arm_label", "condition", "stratum", "donor", "donor_id"}
)


def _unique_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return obj


def _check_finite(obj: Any, ctx: str) -> None:
    if isinstance(obj, dict):
        for v in obj.values():
            _check_finite(v, ctx)
    elif isinstance(obj, list):
        for v in obj:
            _check_finite(v, ctx)
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite number in {ctx}")


def _find_forbidden(obj: Any, forbidden: frozenset[str], prefix: str = "") -> list[str]:
    hits: list[str] = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            loc = f"{prefix}.{k}" if prefix else str(k)
            if k in forbidden:
                hits.append(loc)
            hits.extend(_find_forbidden(v, forbidden, loc))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            hits.extend(_find_forbidden(item, forbidden, f"{prefix}[{idx}]"))
    return hits


def _load_json(path: Path) -> Any:
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_hook)
    _check_finite(data, str(path))
    return data


def _load_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        if not line.strip():
            continue
        obj = json.loads(line, object_pairs_hook=_unique_hook)
        _check_finite(obj, f"{path}:{idx}")
        rows.append(obj)
    return rows


def score_stage9b_directory(base_dir: Path) -> dict[str, Any]:
    host_path = base_dir / "routing_host.json"
    truth_path = base_dir / "routing_truth.json"
    host_obj = _load_json(host_path)
    truth_obj = _load_json(truth_path)

    host_hits = _find_forbidden(host_obj, FORBIDDEN_HOST_KEYS)
    if host_hits:
        raise ValueError(f"Forbidden key(s) in routing_host.json: {host_hits}")

    if truth_obj.get("window_order") != ["minus", "plus"]:
        raise ValueError("Invalid truth window_order")
    questions = tuple(truth_obj.get("questions", QUESTIONS))
    if questions != QUESTIONS:
        raise ValueError(f"Unexpected questions list: {questions}")

    truth_rows = {r["id"]: r for r in truth_obj["rows"]}
    if len(truth_rows) != len(truth_obj["rows"]):
        raise ValueError("Duplicate id in routing_truth.json")

    host_streams = {s["stream_id"]: s for s in host_obj["streams"]}
    truth_streams = {s["stream_id"]: s for s in truth_obj["streams"]}
    if set(host_streams) != set(truth_streams):
        raise ValueError("Stream registry mismatch between host and truth")

    # Verify every emit/actions file under streams/ is registered
    streams_dir = base_dir / "streams"
    disk_emits = {p.relative_to(base_dir).as_posix() for p in streams_dir.glob("*emit*.jsonl")}
    disk_actions = {p.relative_to(base_dir).as_posix() for p in streams_dir.glob("*actions*.jsonl")}
    reg_emits = {s["emit_file"] for s in truth_streams.values()}
    reg_actions = {s["actions_file"] for s in truth_streams.values()}
    if disk_emits != reg_emits or disk_actions != reg_actions:
        raise ValueError("Unregistered or missing stream files in streams/")

    stream_reports: dict[str, Any] = {}
    # Per-stream per-(id, q) correctness arrays for paired comparisons
    stream_outcomes: dict[tuple[str, str, str], dict[tuple[str, str], int]] = {}
    stream_fixed_outcomes: dict[tuple[str, str, str], dict[tuple[str, str], int]] = {}

    for sid in sorted(truth_streams):
        ts = truth_streams[sid]
        hs = host_streams[sid]
        for fld in ("arm", "policy", "condition", "emit_file", "actions_file", "row_ids"):
            if ts[fld] != hs[fld]:
                raise ValueError(f"Stream {sid} field {fld!r} differs between host and truth")

        expected_row_ids = set(ts["row_ids"])
        if len(expected_row_ids) != len(ts["row_ids"]):
            raise ValueError(f"Duplicate row_ids in stream {sid}")
        for rid in expected_row_ids:
            if rid not in truth_rows or truth_rows[rid]["arm"] != ts["arm"]:
                raise ValueError(f"Row {rid} missing or cross-arm in stream {sid}")
        expected_keys = {(rid, q) for rid in expected_row_ids for q in questions}

        emit_rows = _load_jsonl(base_dir / ts["emit_file"])
        emit_keys: set[tuple[str, str]] = set()
        soft_dim = None
        for idx, er in enumerate(emit_rows):
            if set(er) != {"id", "query_id", "soft"}:
                raise ValueError(f"Emit whitelist violation in {ts['emit_file']}:{idx + 1}")
            ehits = _find_forbidden(er, FORBIDDEN_EMIT_KEYS)
            if ehits:
                raise ValueError(f"Forbidden emit key(s) in {ts['emit_file']}:{idx + 1}: {ehits}")
            key = (str(er["id"]), str(er["query_id"]))
            if key in emit_keys:
                raise ValueError(f"Duplicate emit key {key!r} in {ts['emit_file']}")
            emit_keys.add(key)
            if soft_dim is None:
                soft_dim = len(er["soft"])
            elif len(er["soft"]) != soft_dim:
                raise ValueError(f"Inconsistent soft vector dim in {ts['emit_file']}")
        if emit_keys != expected_keys:
            raise ValueError(f"Emit key mismatch in {ts['emit_file']}")

        act_rows = _load_jsonl(base_dir / ts["actions_file"])
        act_keys: set[tuple[str, str]] = set()
        correct_cnt = 0
        fixed_cnt = 0
        total_cnt = 0
        per_key_acc: dict[tuple[str, str], int] = {}
        per_key_fix: dict[tuple[str, str], int] = {}

        for idx, ar in enumerate(act_rows):
            if set(ar) != {"id", "query", "action"}:
                raise ValueError(f"Action whitelist violation in {ts['actions_file']}:{idx + 1}")
            ahits = _find_forbidden(ar, FORBIDDEN_EMIT_KEYS)
            if ahits:
                raise ValueError(f"Forbidden action key(s) in {ts['actions_file']}:{idx + 1}: {ahits}")
            action = ar["action"]
            if type(action) is not int or action not in (0, 1):
                raise ValueError(f"Non-binary action {action!r} in {ts['actions_file']}:{idx + 1}")
            key = (str(ar["id"]), str(ar["query"]))
            if key in act_keys:
                raise ValueError(f"Duplicate action key {key!r} in {ts['actions_file']}")
            act_keys.add(key)
            tr_row = truth_rows[key[0]]
            q_idx = questions.index(key[1])
            pair = tr_row["correct"][q_idx]
            fix_act = int(tr_row["train_fixed_action"][q_idx])
            c_val = int(pair[action])
            f_val = int(pair[fix_act])
            per_key_acc[key] = c_val
            per_key_fix[key] = f_val
            correct_cnt += c_val
            fixed_cnt += f_val
            total_cnt += 1

        if act_keys != expected_keys:
            raise ValueError(f"Action completeness mismatch in {ts['actions_file']}")

        lo, hi = wilson_interval(correct_cnt, total_cnt)
        stream_reports[sid] = {
            "arm": ts["arm"],
            "policy": ts["policy"],
            "condition": ts["condition"],
            "correct": correct_cnt,
            "total": total_cnt,
            "accuracy": correct_cnt / total_cnt,
            "train_fixed_accuracy": fixed_cnt / total_cnt,
            "gain_over_train_fixed": (correct_cnt - fixed_cnt) / total_cnt,
            "wilson95_low": lo,
            "wilson95_high": hi,
        }
        stream_outcomes[(ts["arm"], ts["policy"], ts["condition"])] = per_key_acc
        stream_fixed_outcomes[(ts["arm"], ts["policy"], ts["condition"])] = per_key_fix

    # --- Arm 1: Natural CTTC + Pluto & OFDM Controls ---
    arm1_policies = sorted({k[1] for k in stream_outcomes if k[0] == "arm1_natural"})
    cttc_groups = sorted(
        {r["capture_group"] for r in truth_rows.values() if r["arm"] == "arm1_natural" and r["corpus"] == "cttc"}
    )
    arm1_summary: dict[str, Any] = {"cttc": {}, "pluto": {}, "ofdm": {}}

    p_vs0_map: dict[str, float] = {}
    p_swap_map: dict[str, float] = {}
    cttc_policy_stats: dict[str, dict[str, Any]] = {}
    for pol in arm1_policies:
        matched = stream_outcomes[("arm1_natural", pol, "matched")]
        swap = stream_outcomes[("arm1_natural", pol, "swap")]
        fixed = stream_fixed_outcomes[("arm1_natural", pol, "matched")]

        # CTTC capture-level (G=9) paired differences
        acq_acc = []
        acq_vs0 = []
        acq_swap = []
        acq_fix = []
        for cg in cttc_groups:
            keys = [k for k in matched if truth_rows[k[0]]["capture_group"] == cg]
            if not keys:
                continue
            m_mean = float(np.mean([matched[k] for k in keys]))
            s_mean = float(np.mean([swap[k] for k in keys]))
            f_mean = float(np.mean([fixed[k] for k in keys]))
            acq_acc.append(m_mean)
            acq_fix.append(f_mean)
            acq_vs0.append(m_mean - f_mean)
            acq_swap.append(m_mean - s_mean)

        t_vs0 = paired_t_ci_and_lcb(acq_vs0) if acq_vs0 else {"mean": 0.0, "se": 0.0, "ci95_lo": 0.0, "ci95_hi": 0.0, "lcb95": 0.0, "ucb95": 0.0, "p_two": 1.0}
        sf_vs0 = cluster_sign_flip_and_boot(acq_vs0) if acq_vs0 else {"G": 0, "exact": True, "n_states": 1, "p_sign_flip_gt": 1.0, "p_sign_flip_two": 1.0, "boot95_lo": 0.0, "boot95_hi": 0.0, "boot95_lcb": 0.0}
        t_sw = paired_t_ci_and_lcb(acq_swap) if acq_swap else {"mean": 0.0, "se": 0.0, "ci95_lo": 0.0, "ci95_hi": 0.0, "lcb95": 0.0, "ucb95": 0.0, "p_two": 1.0}
        sf_sw = cluster_sign_flip_and_boot(acq_swap) if acq_swap else {"G": 0, "exact": True, "n_states": 1, "p_sign_flip_gt": 1.0, "p_sign_flip_two": 1.0, "boot95_lo": 0.0, "boot95_hi": 0.0, "boot95_lcb": 0.0}

        cttc_policy_stats[pol] = {
            "G": len(acq_acc),
            "equal_capture_accuracy": float(np.mean(acq_acc)) if acq_acc else 0.0,
            "equal_capture_0bit_accuracy": float(np.mean(acq_fix)) if acq_fix else 0.0,
            "vs_0bit": {**t_vs0, **sf_vs0},
            "matched_minus_swap": {**t_sw, **sf_sw},
        }
        if pol != "0bit_fixed":
            p_vs0_map[pol] = float(sf_vs0["p_sign_flip_gt"])
            p_swap_map[pol] = float(sf_sw["p_sign_flip_gt"])

        # Pluto upper-bound control
        pl_keys = [k for k in matched if truth_rows[k[0]]["corpus"] == "pluto"]
        arm1_summary["pluto"][pol] = {
            "accuracy": float(np.mean([matched[k] for k in pl_keys])) if pl_keys else 0.0,
            "matched_minus_swap": float(np.mean([matched[k] - swap[k] for k in pl_keys])) if pl_keys else 0.0,
            "n_queries": len(pl_keys),
        }

        # OFDM frequency-domain control (full + ex 655..665)
        of_keys = [k for k in matched if truth_rows[k[0]]["corpus"] == "ofdm"]
        of_clean_keys = [
            k
            for k in of_keys
            if not (
                655 <= truth_rows[k[0]]["tti_pair"][0] <= 665
                or 655 <= truth_rows[k[0]]["tti_pair"][1] <= 665
            )
        ]
        arm1_summary["ofdm"][pol] = {
            "full": {
                "accuracy": float(np.mean([matched[k] for k in of_keys])) if of_keys else 0.0,
                "train_fixed_accuracy": float(np.mean([fixed[k] for k in of_keys])) if of_keys else 0.0,
                "matched_minus_swap": float(np.mean([matched[k] - swap[k] for k in of_keys])) if of_keys else 0.0,
                "n_queries": len(of_keys),
            },
            "ex_655_665": {
                "accuracy": float(np.mean([matched[k] for k in of_clean_keys])) if of_clean_keys else 0.0,
                "train_fixed_accuracy": float(np.mean([fixed[k] for k in of_clean_keys])) if of_clean_keys else 0.0,
                "matched_minus_swap": float(np.mean([matched[k] - swap[k] for k in of_clean_keys])) if of_clean_keys else 0.0,
                "n_queries": len(of_clean_keys),
            },
        }

    holm_vs0 = holm_bonferroni(p_vs0_map)
    holm_swap = holm_bonferroni(p_swap_map)
    for pol, st in cttc_policy_stats.items():
        if pol == "0bit_fixed":
            st["verdict"] = "BASELINE"
            continue
        lcb_v0 = min(st["vs_0bit"]["lcb95"], st["vs_0bit"]["boot95_lcb"])
        lcb_sw = min(st["matched_minus_swap"]["lcb95"], st["matched_minus_swap"]["boot95_lcb"])
        ucb_v0 = st["vs_0bit"]["ucb95"]
        p_h0 = float(holm_vs0[pol]["p_holm"])
        p_hs = float(holm_swap[pol]["p_holm"])
        st["vs_0bit"]["p_holm"] = p_h0
        st["matched_minus_swap"]["p_holm"] = p_hs
        if lcb_v0 > 0.0 and lcb_sw > 0.0 and p_h0 < 0.05 and p_hs < 0.05:
            st["verdict"] = "PASS"
        elif ucb_v0 < -0.002:
            st["verdict"] = "FAIL"
        else:
            st["verdict"] = "INCONCLUSIVE"
    arm1_summary["cttc"] = cttc_policy_stats
    arm1_overall_verdict = (
        "PASS"
        if any(v.get("verdict") == "PASS" for v in cttc_policy_stats.values())
        else ("FAIL" if any(v.get("verdict") == "FAIL" for v in cttc_policy_stats.values()) else "INCONCLUSIVE")
    )
    arm1_summary["cttc_overall_verdict"] = arm1_overall_verdict

    # --- Arm 2: Controlled CFO-Ramp Injection (Physically Separated) ---
    arm2_policies = sorted({k[1] for k in stream_outcomes if k[0] == "arm2_cfo_ramp"})
    arm2_summary: dict[str, Any] = {}
    for pol in arm2_policies:
        matched = stream_outcomes[("arm2_cfo_ramp", pol, "matched")]
        swap = stream_outcomes[("arm2_cfo_ramp", pol, "swap")]
        fixed = stream_fixed_outcomes[("arm2_cfo_ramp", pol, "matched")]
        regimes = sorted({str(truth_rows[k[0]]["cfo_regime"]["regime_tag"]) for k in matched})
        per_reg: dict[str, Any] = {}
        for rtag in regimes:
            r_keys = [k for k in matched if truth_rows[k[0]]["cfo_regime"]["regime_tag"] == rtag]
            t1_keys = [k for k in r_keys if k[1] in ("q0", "q2")]
            t2_keys = [k for k in r_keys if k[1] in ("q1", "q3")]
            per_reg[rtag] = {
                "overall_accuracy": float(np.mean([matched[k] for k in r_keys])),
                "overall_matched_minus_swap": float(np.mean([matched[k] - swap[k] for k in r_keys])),
                "target1_tau1_accuracy": float(np.mean([matched[k] for k in t1_keys])),
                "target1_tau1_matched_minus_swap": float(np.mean([matched[k] - swap[k] for k in t1_keys])),
                "target2_tau2_accuracy": float(np.mean([matched[k] for k in t2_keys])),
                "target2_tau2_matched_minus_swap": float(np.mean([matched[k] - swap[k] for k in t2_keys])),
                "target2_gain_over_0bit": float(np.mean([matched[k] - fixed[k] for k in t2_keys])),
                "n_queries": len(r_keys),
            }
        arm2_summary[pol] = per_reg

    return {
        "status": "ok",
        "isolation_checks": {
            "host_forbidden_hits": len(host_hits),
            "streams_verified": len(stream_reports),
            "all_streams_1to1_complete": True,
        },
        "streams": stream_reports,
        "arm1_natural": arm1_summary,
        "arm2_cfo_ramp": arm2_summary,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--dir", type=Path, default=STAGE9B_DIR)
    args = ap.parse_args()
    report = score_stage9b_directory(args.dir.resolve())
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(
        (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
