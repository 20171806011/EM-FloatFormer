"""Strict Astra Q6 Structured JSON v1 Parser, Unit Conversion Engine & Physical Tolerance Scorer."""
from __future__ import annotations

import json
import math
from dataclasses import dataclass
from typing import Any, Literal, Mapping, Sequence

import numpy as np
from scipy.optimize import linear_sum_assignment

FROZEN_ABSTENTION_REASONS: tuple[str, ...] = (
    "missing_coordinate",
    "uncalibrated_gain",
    "unreferenced_phase",
    "confounded_offset",
    "nonunique_channel",
    "coincident_sources",
    "below_resolution",
)

STAGE14B_PRIMARY_FAMILIES: tuple[str, ...] = (
    "amplitude_ordering",
    "signed_frequency_offset",
    "c5_relative_phase",
)

ALL_ATOMIC_FAMILIES: tuple[str, ...] = (
    "amplitude_ordering",
    "signed_frequency_offset",
    "c5_relative_phase",
    "timing_onset_offset_duration",
    "unit_conversion",
    "multisource_description",
    "unidentifiable_abstention",
)

SlotKind = Literal["scalar", "choice", "count", "events", "abstain"]
ScalarQuantity = Literal[
    "amplitude_ratio",
    "signed_freq_offset",
    "abs_freq_rf",
    "c5_relative_phase",
    "timing_samples",
    "time_s",
    "power_dbm",
]

FREQ_UNIT_SCALES_HZ: dict[str, float] = {
    "hz": 1.0,
    "khz": 1e3,
    "mhz": 1e6,
    "ghz": 1e9,
}

TIME_UNIT_SCALES_S: dict[str, float] = {
    "s": 1.0,
    "sec": 1.0,
    "ms": 1e-3,
    "us": 1e-6,
    "ns": 1e-9,
}

PHASE_UNIT_SCALES_RAD: dict[str, float] = {
    "rad": 1.0,
    "deg": math.pi / 180.0,
    "cycles": 2.0 * math.pi,
}


@dataclass(frozen=True)
class AtomicSlotTarget:
    """Sealed evaluation ground truth for one structured JSON v1 output slot."""

    slot: str
    kind: SlotKind
    value: Any = None
    unit: str | None = None
    reason: str | None = None
    quantity: ScalarQuantity | None = None
    tol_abs: float | None = None
    u_ref: float = 0.0
    require_sign: bool = False
    is_zero_reference: bool = False


def _is_strict_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _is_real_number(v: Any) -> bool:
    return isinstance(v, (int, float)) and not isinstance(v, bool)


def parse_and_validate_json_v1(
    raw_text: str,
    required_slots: Sequence[str],
    *,
    window_total_samples: int | None = None,
) -> dict[str, Any]:
    """Strict Astra Q6 one-decode, no-repair structured JSON v1 parser and schema validator.

    Matches ``gate_auditor_e2e.validate_structured_json_v1`` identically while adding optional
    ``window_total_samples`` upper-bound checks on evidence and event sample coordinates.
    """
    if not isinstance(raw_text, str):
        raise ValueError("Structured output must be a str")
    stripped = raw_text.strip()
    if not (stripped.startswith("{") and stripped.endswith("}")):
        raise ValueError("Structured output must be a single raw JSON object without wrappers or trailing prose")

    def _no_dup_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON key: {k!r}")
            obj[k] = v
        return obj

    def _reject_const(token: str) -> Any:
        raise ValueError(f"Non-finite JSON constant rejected: {token!r}")

    parsed = json.loads(
        stripped,
        object_pairs_hook=_no_dup_hook,
        parse_constant=_reject_const,
    )
    if not isinstance(parsed, dict):
        raise ValueError("Top-level JSON value must be an object")

    allowed_top = {"v", "items", "evidence", "explanation"}
    unknown_top = set(parsed.keys()) - allowed_top
    if unknown_top:
        raise ValueError(f"Unknown top-level JSON keys: {sorted(unknown_top)}")
    for req_top in ("v", "items", "evidence"):
        if req_top not in parsed:
            raise ValueError(f"Missing required top-level key: {req_top!r}")

    if not _is_strict_int(parsed["v"]) or int(parsed["v"]) != 1:
        raise ValueError(f"Expected integer schema version v=1, got {parsed['v']!r}")

    if "explanation" in parsed and parsed["explanation"] is not None and not isinstance(parsed["explanation"], str):
        raise ValueError("explanation must be a str or null")

    w_max = None if window_total_samples is None else int(window_total_samples)
    if w_max is not None and w_max < 0:
        raise ValueError(f"window_total_samples must be >= 0, got {w_max}")

    evidence = parsed["evidence"]
    if not isinstance(evidence, list):
        raise ValueError("evidence must be a list of half-open intervals")
    for idx, iv in enumerate(evidence):
        if isinstance(iv, list):
            if len(iv) != 2 or not (_is_strict_int(iv[0]) and _is_strict_int(iv[1])):
                raise ValueError(f"Invalid evidence interval at [{idx}]: {iv!r}")
            s0, s1 = int(iv[0]), int(iv[1])
        elif isinstance(iv, dict):
            if set(iv.keys()) != {"start_sample", "end_sample"}:
                raise ValueError(f"Invalid evidence object keys at [{idx}]: {sorted(iv.keys())}")
            if not (_is_strict_int(iv["start_sample"]) and _is_strict_int(iv["end_sample"])):
                raise ValueError(f"Non-integer evidence bounds at [{idx}]")
            s0, s1 = int(iv["start_sample"]), int(iv["end_sample"])
        else:
            raise ValueError(f"Unsupported evidence interval type at [{idx}]")
        if s0 < 0 or s1 <= s0:
            raise ValueError(f"Invalid half-open evidence interval [{s0}, {s1}) at [{idx}]")
        if w_max is not None and s1 > w_max:
            raise ValueError(f"Evidence interval [{s0}, {s1}) exceeds window_total_samples={w_max}")

    items = parsed["items"]
    if not isinstance(items, list):
        raise ValueError("items must be a list")

    req_list = list(required_slots)
    if len(req_list) != len(set(req_list)):
        raise ValueError("required_slots must be unique")

    seen_slots: list[str] = []
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            raise ValueError(f"items[{idx}] must be an object")
        slot = item.get("slot")
        kind = item.get("kind")
        if not isinstance(slot, str) or not slot:
            raise ValueError(f"items[{idx}] missing valid slot name")
        if not isinstance(kind, str):
            raise ValueError(f"items[{idx}] missing valid kind")
        seen_slots.append(slot)

        if kind == "scalar":
            if set(item.keys()) != {"slot", "kind", "value", "unit"}:
                raise ValueError(f"items[{idx}] invalid scalar keys: {sorted(item.keys())}")
            if not _is_real_number(item["value"]) or not math.isfinite(float(item["value"])):
                raise ValueError(f"items[{idx}] scalar value must be finite real")
            if not isinstance(item["unit"], str) or not item["unit"].strip():
                raise ValueError(f"items[{idx}] scalar unit must be non-empty str")
        elif kind == "choice":
            if set(item.keys()) != {"slot", "kind", "value"}:
                raise ValueError(f"items[{idx}] invalid choice keys: {sorted(item.keys())}")
            if not isinstance(item["value"], str) or not item["value"].strip():
                raise ValueError(f"items[{idx}] choice value must be non-empty str")
        elif kind == "count":
            if set(item.keys()) != {"slot", "kind", "value"}:
                raise ValueError(f"items[{idx}] invalid count keys: {sorted(item.keys())}")
            if not _is_strict_int(item["value"]) or int(item["value"]) < 0:
                raise ValueError(f"items[{idx}] count value must be non-negative int")
        elif kind == "events":
            if set(item.keys()) != {"slot", "kind", "value"}:
                raise ValueError(f"items[{idx}] invalid events keys: {sorted(item.keys())}")
            evs = item["value"]
            if not isinstance(evs, list):
                raise ValueError(f"items[{idx}] events value must be a list")
            for e_idx, ev in enumerate(evs):
                if not isinstance(ev, dict) or set(ev.keys()) != {"id", "on_sample", "off_sample", "offset_hz"}:
                    raise ValueError(f"items[{idx}].value[{e_idx}] invalid event schema")
                if not isinstance(ev["id"], str) or not ev["id"].strip():
                    raise ValueError(f"items[{idx}].value[{e_idx}] invalid event id")
                if not (_is_strict_int(ev["on_sample"]) and _is_strict_int(ev["off_sample"])):
                    raise ValueError(f"items[{idx}].value[{e_idx}] non-integer event bounds")
                on_s, off_s = int(ev["on_sample"]), int(ev["off_sample"])
                if on_s < 0 or off_s <= on_s:
                    raise ValueError(f"items[{idx}].value[{e_idx}] invalid half-open event span")
                if w_max is not None and off_s > w_max:
                    raise ValueError(
                        f"items[{idx}].value[{e_idx}] off_sample={off_s} exceeds window_total_samples={w_max}"
                    )
                if not _is_real_number(ev["offset_hz"]) or not math.isfinite(float(ev["offset_hz"])):
                    raise ValueError(f"items[{idx}].value[{e_idx}] non-finite offset_hz")
        elif kind == "abstain":
            if set(item.keys()) != {"slot", "kind", "reason"}:
                raise ValueError(f"items[{idx}] invalid abstain keys: {sorted(item.keys())}")
            if item["reason"] not in FROZEN_ABSTENTION_REASONS:
                raise ValueError(
                    f"items[{idx}] invalid abstention reason {item['reason']!r}; "
                    f"expected one of {FROZEN_ABSTENTION_REASONS}"
                )
        else:
            raise ValueError(f"items[{idx}] unknown kind {kind!r}")

    if seen_slots != req_list:
        raise ValueError(f"Slot order/membership mismatch: got {seen_slots}, expected {req_list}")

    return parsed


def _parse_mixture_events(events: Sequence[Mapping[str, Any]], label: str) -> list[tuple[int, int, float]]:
    parsed: list[tuple[int, int, float]] = []
    for idx, ev in enumerate(events):
        if not isinstance(ev, Mapping):
            raise ValueError(f"{label}[{idx}] must be a Mapping")
        for key in ("on_sample", "off_sample", "offset_hz"):
            if key not in ev:
                raise ValueError(f"{label}[{idx}] missing key {key!r}")
        on_val = ev["on_sample"]
        off_val = ev["off_sample"]
        hz_val = ev["offset_hz"]
        if not (_is_strict_int(on_val) and _is_strict_int(off_val)):
            raise ValueError(f"{label}[{idx}] on_sample/off_sample must be strict integers")
        s0, s1 = int(on_val), int(off_val)
        if s0 < 0 or s1 <= s0:
            raise ValueError(f"Invalid {label}[{idx}] span [{s0}, {s1})")
        if not _is_real_number(hz_val) or not math.isfinite(float(hz_val)):
            raise ValueError(f"{label}[{idx}] offset_hz must be finite real, got {hz_val!r}")
        parsed.append((s0, s1, float(hz_val)))
    return parsed


def match_mixture_events_hungarian(
    pred_events: Sequence[Mapping[str, Any]],
    ref_events: Sequence[Mapping[str, Any]],
    f_tol_hz: float,
) -> dict[str, Any]:
    """Exact Astra Q6 one-to-one Hungarian matching for multi-source mixture events."""
    if not _is_real_number(f_tol_hz) or not math.isfinite(float(f_tol_hz)) or float(f_tol_hz) <= 0.0:
        raise ValueError(f"f_tol_hz must be finite and > 0, got {f_tol_hz!r}")
    tol = float(f_tol_hz)
    parsed_pred = _parse_mixture_events(pred_events, "pred_events")
    parsed_ref = _parse_mixture_events(ref_events, "ref_events")
    n_p = len(parsed_pred)
    n_r = len(parsed_ref)

    if n_p == 0 and n_r == 0:
        return {"tp": 0, "fp": 0, "fn": 0, "precision": 1.0, "recall": 1.0, "f1": 1.0, "matches": [], "total_cost": 0.0}
    if n_p == 0 or n_r == 0:
        return {
            "tp": 0,
            "fp": n_p,
            "fn": n_r,
            "precision": 0.0,
            "recall": 0.0,
            "f1": 0.0,
            "matches": [],
            "total_cost": 0.0,
        }

    scale = float(max(1, min(n_p, n_r)))
    dummy_cost = 100.0 * scale
    infeasible_cost = 1.0e6 * scale
    cost_mat = np.full((n_p, n_r + n_p), infeasible_cost, dtype=np.float64)
    iou_mat = np.zeros((n_p, n_r), dtype=np.float64)
    df_mat = np.zeros((n_p, n_r), dtype=np.float64)
    eligible = np.zeros((n_p, n_r), dtype=bool)

    for i, (p0, p1, pf) in enumerate(parsed_pred):
        cost_mat[i, n_r + i] = dummy_cost
        for j, (r0, r1, rf) in enumerate(parsed_ref):
            inter = max(0, min(p1, r1) - max(p0, r0))
            union = (p1 - p0) + (r1 - r0) - inter
            iou = float(inter) / float(union) if union > 0 else 0.0
            df = abs(pf - rf)
            iou_mat[i, j] = iou
            df_mat[i, j] = df
            if iou >= 0.50 - 1e-12 and df <= tol + 1e-12:
                eligible[i, j] = True
                tie_eps = (i * (n_r + 1) + j) * 1e-12
                cost_mat[i, j] = (1.0 - iou) + (df / tol) + tie_eps

    row_ind, col_ind = linear_sum_assignment(cost_mat)
    matches: list[dict[str, Any]] = []
    total_cost = 0.0
    for r_i, c_j in zip(row_ind.tolist(), col_ind.tolist()):
        if c_j < n_r and eligible[r_i, c_j]:
            iou = float(iou_mat[r_i, c_j])
            df = float(df_mat[r_i, c_j])
            edge_cost = (1.0 - iou) + (df / tol)
            total_cost += edge_cost
            matches.append(
                {
                    "pred_index": r_i,
                    "ref_index": c_j,
                    "iou": iou,
                    "abs_df_hz": df,
                    "cost": edge_cost,
                }
            )

    tp = len(matches)
    fp = n_p - tp
    fn = n_r - tp
    precision = float(tp) / float(n_p) if n_p > 0 else 0.0
    recall = float(tp) / float(n_r) if n_r > 0 else 0.0
    f1 = (2.0 * float(tp)) / float(2 * tp + fp + fn) if (2 * tp + fp + fn) > 0 else 0.0
    return {
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "precision": precision,
        "recall": recall,
        "f1": f1,
        "matches": matches,
        "total_cost": total_cost,
    }


def convert_scalar_to_canonical(
    value: float,
    unit: str,
    quantity: ScalarQuantity,
    *,
    fs_hz: float | None = None,
) -> float:
    """Convert a scalar value + unit string into the frozen canonical unit for ``quantity``."""
    v = float(value)
    if not math.isfinite(v):
        raise ValueError(f"Non-finite scalar value: {value!r}")
    u = unit.strip().lower()

    if quantity in ("signed_freq_offset", "abs_freq_rf"):
        if u not in FREQ_UNIT_SCALES_HZ:
            raise ValueError(f"Invalid frequency unit {unit!r}")
        return v * FREQ_UNIT_SCALES_HZ[u]

    if quantity == "c5_relative_phase":
        if u not in PHASE_UNIT_SCALES_RAD:
            raise ValueError(f"Invalid phase unit {unit!r}")
        return v * PHASE_UNIT_SCALES_RAD[u]

    if quantity == "amplitude_ratio":
        if u == "linear":
            if v <= 0.0:
                raise ValueError(f"Linear amplitude ratio must be > 0, got {v}")
            return v
        if u in ("db", "dbc"):
            return 10.0 ** (v / 20.0)
        raise ValueError(f"Invalid amplitude ratio unit {unit!r}")

    if quantity == "power_dbm":
        if u != "dbm":
            raise ValueError(f"Invalid absolute power unit {unit!r}; expected 'dBm'")
        return v

    if quantity == "timing_samples":
        if u in ("sample", "samples"):
            return v
        if u in TIME_UNIT_SCALES_S:
            if fs_hz is None or fs_hz <= 0.0:
                raise ValueError(f"Converting time unit {unit!r} to samples requires valid fs_hz > 0")
            return v * TIME_UNIT_SCALES_S[u] * float(fs_hz)
        raise ValueError(f"Invalid timing unit {unit!r}")

    if quantity == "time_s":
        if u in TIME_UNIT_SCALES_S:
            return v * TIME_UNIT_SCALES_S[u]
        if u in ("sample", "samples"):
            if fs_hz is None or fs_hz <= 0.0:
                raise ValueError("Converting samples to seconds requires valid fs_hz > 0")
            return v / float(fs_hz)
        raise ValueError(f"Invalid time unit {unit!r}")

    raise ValueError(f"Unsupported scalar quantity {quantity!r}")


def _infer_scalar_quantity(target: AtomicSlotTarget) -> ScalarQuantity:
    if target.quantity is not None:
        return target.quantity
    u = (target.unit or "").strip().lower()
    if u in PHASE_UNIT_SCALES_RAD:
        return "c5_relative_phase"
    if u in FREQ_UNIT_SCALES_HZ:
        return "signed_freq_offset"
    if u in ("linear", "db", "dbc"):
        return "amplitude_ratio"
    if u == "dbm":
        return "power_dbm"
    if u in ("sample", "samples"):
        return "timing_samples"
    if u in TIME_UNIT_SCALES_S:
        return "time_s"
    raise ValueError(f"Cannot infer scalar quantity for target slot={target.slot!r} unit={target.unit!r}")


def score_structured_v1_example(
    raw_text: str,
    *,
    targets: Sequence[AtomicSlotTarget],
    fs_hz: float | None = None,
    window_total_samples: int | None = None,
) -> dict[str, Any]:
    """Parse and score one raw model output string against sealed ``AtomicSlotTarget`` entries."""
    req_slots = [t.slot for t in targets]
    try:
        parsed = parse_and_validate_json_v1(
            raw_text,
            req_slots,
            window_total_samples=window_total_samples,
        )
    except Exception as exc:
        return {
            "parsed_ok": False,
            "parse_error": str(exc),
            "correct": False,
            "abstained": False,
            "slot_results": {},
            "mixture_stats": None,
        }

    items = parsed["items"]
    slot_results: dict[str, dict[str, Any]] = {}
    all_ok = True
    any_abstained = False
    mixture_stats: dict[str, Any] | None = None

    for pred_item, target in zip(items, targets):
        p_kind = pred_item["kind"]
        if p_kind == "abstain":
            any_abstained = True

        if target.kind == "abstain":
            ok = (p_kind == "abstain") and (pred_item.get("reason") == target.reason)
            slot_results[target.slot] = {
                "ok": ok,
                "expected_kind": "abstain",
                "pred_kind": p_kind,
                "pred_reason": pred_item.get("reason"),
                "reason_match": ok,
            }
            if not ok:
                all_ok = False
            continue

        if p_kind == "abstain":
            slot_results[target.slot] = {
                "ok": False,
                "expected_kind": target.kind,
                "pred_kind": "abstain",
                "pred_reason": pred_item.get("reason"),
                "false_abstention_reason": pred_item.get("reason"),
            }
            all_ok = False
            continue

        if p_kind != target.kind:
            slot_results[target.slot] = {
                "ok": False,
                "expected_kind": target.kind,
                "pred_kind": p_kind,
            }
            all_ok = False
            continue

        if target.kind == "choice":
            p_choice = str(pred_item["value"]).strip()
            ok = p_choice.lower() == str(target.value).strip().lower()
            slot_results[target.slot] = {
                "ok": ok,
                "pred_kind": p_kind,
                "pred_choice": p_choice,
                "true_choice": str(target.value).strip(),
            }
        elif target.kind == "count":
            ok = int(pred_item["value"]) == int(target.value)
            slot_results[target.slot] = {
                "ok": ok,
                "pred_kind": p_kind,
                "pred_value": int(pred_item["value"]),
                "true_value": int(target.value),
            }
        elif target.kind == "events":
            f_tol = float(target.tol_abs) if target.tol_abs is not None else 1.0
            mixture_stats = match_mixture_events_hungarian(pred_item["value"], target.value, f_tol_hz=f_tol)
            ok = (mixture_stats["tp"] == len(target.value)) and (len(pred_item["value"]) == len(target.value))
            slot_results[target.slot] = {
                "ok": ok,
                "pred_kind": p_kind,
                "f1": mixture_stats["f1"],
            }
        elif target.kind == "scalar":
            qty = _infer_scalar_quantity(target)
            raw_p_val = float(pred_item["value"])
            raw_p_unit = str(pred_item["unit"])
            try:
                v_hat = convert_scalar_to_canonical(raw_p_val, raw_p_unit, qty, fs_hz=fs_hz)
                v_true = convert_scalar_to_canonical(float(target.value), str(target.unit), qty, fs_hz=fs_hz)
            except Exception as conv_exc:
                slot_results[target.slot] = {
                    "ok": False,
                    "pred_kind": p_kind,
                    "pred_value": raw_p_val,
                    "pred_unit": raw_p_unit,
                    "conversion_error": str(conv_exc),
                }
                all_ok = False
                continue

            if qty == "amplitude_ratio":
                err_db = abs(20.0 * math.log10(v_hat / v_true))
                tol_db = float(target.tol_abs) if target.tol_abs is not None else 1.0
                ok = err_db <= tol_db + 1e-12
                slot_results[target.slot] = {
                    "ok": ok,
                    "pred_kind": p_kind,
                    "pred_value": raw_p_val,
                    "pred_unit": raw_p_unit,
                    "err_db": err_db,
                    "tol_db": tol_db,
                }
            elif qty in ("signed_freq_offset", "abs_freq_rf"):
                signed_err_hz = float(v_hat - v_true)
                err_hz = abs(signed_err_hz)
                tol_hz = float(target.tol_abs) if target.tol_abs is not None else 1.0
                pred_sign = 1 if v_hat > 0.0 else (-1 if v_hat < 0.0 else 0)
                true_sign = 1 if v_true > 0.0 else (-1 if v_true < 0.0 else 0)
                sign_correct = (pred_sign == true_sign) and (pred_sign != 0)
                bin_hz = (
                    float(fs_hz) / float(window_total_samples)
                    if (fs_hz is not None and fs_hz > 0.0 and window_total_samples is not None and window_total_samples > 0)
                    else None
                )
                signed_err_bins = (signed_err_hz / bin_hz) if bin_hz is not None else None
                abs_err_bins = (err_hz / bin_hz) if bin_hz is not None else None
                ok = err_hz <= tol_hz + 1e-9
                if target.require_sign:
                    ok = ok and (v_hat != 0.0) and ((v_hat > 0.0) == (v_true > 0.0))
                slot_results[target.slot] = {
                    "ok": ok,
                    "pred_kind": p_kind,
                    "pred_value": raw_p_val,
                    "pred_unit": raw_p_unit,
                    "err_hz": err_hz,
                    "signed_err_hz": signed_err_hz,
                    "tol_hz": tol_hz,
                    "err_tol_ratio": err_hz / max(tol_hz, 1e-12),
                    "pred_sign": pred_sign,
                    "true_sign": true_sign,
                    "sign_correct": sign_correct,
                    "signed_err_bins": signed_err_bins,
                    "abs_err_bins": abs_err_bins,
                }
            elif qty == "c5_relative_phase":
                wrapped_err_rad = float(math.atan2(math.sin(v_hat - v_true), math.cos(v_hat - v_true)))
                err_rad = abs(wrapped_err_rad)
                tol_rad = float(target.tol_abs) if target.tol_abs is not None else (math.pi / 8.0)
                ok = err_rad <= tol_rad + 1e-12
                slot_results[target.slot] = {
                    "ok": ok,
                    "pred_kind": p_kind,
                    "pred_value": raw_p_val,
                    "pred_unit": raw_p_unit,
                    "wrapped_err_rad": wrapped_err_rad,
                    "err_rad": err_rad,
                    "tol_rad": tol_rad,
                }
            elif qty == "timing_samples":
                err_samp = abs(v_hat - v_true)
                tol_samp = float(target.tol_abs) if target.tol_abs is not None else max(2.0, float(target.u_ref))
                ok = err_samp <= tol_samp + 1e-9
                slot_results[target.slot] = {
                    "ok": ok,
                    "pred_kind": p_kind,
                    "pred_value": raw_p_val,
                    "pred_unit": raw_p_unit,
                    "err_samples": err_samp,
                    "tol_samples": tol_samp,
                }
            elif qty == "time_s":
                err_s = abs(v_hat - v_true)
                tol_s = float(target.tol_abs) if target.tol_abs is not None else 1e-9
                ok = err_s <= tol_s + 1e-15
                slot_results[target.slot] = {
                    "ok": ok,
                    "pred_kind": p_kind,
                    "pred_value": raw_p_val,
                    "pred_unit": raw_p_unit,
                    "err_s": err_s,
                    "tol_s": tol_s,
                }
            elif qty == "power_dbm":
                err_dbm = abs(v_hat - v_true)
                tol_dbm = float(target.tol_abs) if target.tol_abs is not None else 1.0
                ok = err_dbm <= tol_dbm + 1e-9
                slot_results[target.slot] = {
                    "ok": ok,
                    "pred_kind": p_kind,
                    "pred_value": raw_p_val,
                    "pred_unit": raw_p_unit,
                    "err_dbm": err_dbm,
                    "tol_dbm": tol_dbm,
                }
            else:
                ok = False
                slot_results[target.slot] = {"ok": False, "pred_kind": p_kind}
        else:
            ok = False
            slot_results[target.slot] = {"ok": False}

        if not ok:
            all_ok = False

    return {
        "parsed_ok": True,
        "parse_error": None,
        "correct": all_ok,
        "abstained": any_abstained,
        "slot_results": slot_results,
        "mixture_stats": mixture_stats,
    }
