"""Two-phase scheduler (`emit`) and zero-table soft-evidence host (`run-host`) for Stage 9B.

Physical isolation contract:
- `emit` reads scheduler-only `routing_host.json` (which has zero static tables,
  zero codebooks, and zero truth), applies a deterministic within-stratum
  single-cycle swap derangement independent of truth, and writes sanitized 3-key
  JSONL packets `{"id", "query_id", "soft"}` to `streams/<sid>_emit.jsonl`.
- `run-host` reads ONLY `streams/<sid>_emit.jsonl` (never `routing_host.json`
  and never `routing_truth.json`) and outputs frozen `{"id", "query", "action"}`
  rows via zero-table soft-evidence threshold decoding.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import defaultdict
from pathlib import Path
from typing import Any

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


def _rank(token: str) -> bytes:
    return hashlib.sha256(token.encode("utf-8")).digest()


def _check_finite_and_clean(obj: Any, forbidden: frozenset[str], context: str) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in forbidden:
                raise ValueError(f"Forbidden key {k!r} in {context}")
            _check_finite_and_clean(v, forbidden, context)
    elif isinstance(obj, list):
        for item in obj:
            _check_finite_and_clean(item, forbidden, context)
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite number in {context}")


def _unique_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return obj


def load_host_manifest(path: Path) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_hook)
    _check_finite_and_clean(data, FORBIDDEN_HOST_KEYS, str(path))
    return data


def schedule_stream(host_obj: dict[str, Any], stream_id: str) -> list[dict[str, Any]]:
    """Build sanitized emit packets for a single stream from scheduler-only routing_host.json."""
    streams = {s["stream_id"]: s for s in host_obj["streams"]}
    if stream_id not in streams:
        raise KeyError(f"Unknown stream_id {stream_id!r}")
    stream = streams[stream_id]
    policy = str(stream["policy"])
    condition = str(stream["condition"])
    if condition not in ("matched", "swap"):
        raise ValueError(f"Invalid condition {condition!r}")

    allowed_ids = set(stream["row_ids"])
    row_by_id = {r["id"]: r for r in host_obj["rows"] if r["id"] in allowed_ids}
    if set(row_by_id) != allowed_ids:
        raise ValueError(f"Stream {stream_id} row_ids missing from routing_host.json")

    groups: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for rid in sorted(allowed_ids):
        row = row_by_id[rid]
        if row["arm"] != stream["arm"]:
            raise ValueError(f"Row {rid} arm mismatch for stream {stream_id}")
        if policy not in row["soft_by_policy"]:
            raise ValueError(f"Policy {policy!r} missing for row {rid}")
        groups[str(row["stratum"])].append(row)

    trials: list[tuple[bytes, str, str, list[float]]] = []
    for stratum in sorted(groups):
        s_rows = groups[stratum]
        if len(s_rows) < 2:
            raise ValueError(f"Stratum {stratum} needs at least 2 rows for swap derangement")
        order = sorted(range(len(s_rows)), key=lambda i: _rank(f"stage9b-swap/{s_rows[i]['id']}"))
        donors = dict(zip(order, order[1:] + order[:1]))
        for i, row in enumerate(s_rows):
            donor = row if condition == "matched" else s_rows[donors[i]]
            soft_vec = [float(x) for x in donor["soft_by_policy"][policy]]
            for q_idx, q_name in enumerate(QUESTIONS):
                trials.append(
                    (
                        _rank(f"stage9b-order/{row['id']}/{q_idx}"),
                        row["id"],
                        q_name,
                        soft_vec,
                    )
                )

    trials.sort(key=lambda item: item[0])
    return [{"id": rid, "query_id": q_name, "soft": soft_vec} for _, rid, q_name, soft_vec in trials]


def run_host_on_emit(emit_rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Zero-table host decoder: reads ONLY sanitized emit packets and emits binary actions."""
    actions: list[dict[str, Any]] = []
    seen: set[tuple[str, str]] = set()
    for idx, pkt in enumerate(emit_rows):
        if not isinstance(pkt, dict) or set(pkt) != {"id", "query_id", "soft"}:
            raise ValueError(f"Emit row {idx} violated strict 3-key whitelist")
        _check_finite_and_clean(pkt, FORBIDDEN_EMIT_KEYS, f"emit:{idx}")
        rid = str(pkt["id"])
        q_id = str(pkt["query_id"])
        if q_id not in QUESTIONS:
            raise ValueError(f"Emit row {idx} invalid query_id {q_id!r}")
        key = (rid, q_id)
        if key in seen:
            raise ValueError(f"Duplicate emit key {key!r}")
        seen.add(key)
        soft = pkt["soft"]
        if not isinstance(soft, list) or len(soft) != len(QUESTIONS):
            raise ValueError(f"Emit row {idx} invalid soft vector length")
        q_idx = QUESTIONS.index(q_id)
        val = float(soft[q_idx])
        if not math.isfinite(val):
            raise ValueError(f"Emit row {idx} non-finite soft value")
        action = 1 if val >= 0.0 else 0
        actions.append({"id": rid, "query": q_id, "action": action})
    return actions


def write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("wb") as f:
        for row in rows:
            f.write((json.dumps(row, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8"))


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        if not line.strip():
            continue
        obj = json.loads(line, object_pairs_hook=_unique_hook)
        _check_finite_and_clean(obj, FORBIDDEN_EMIT_KEYS, f"{path}:{idx}")
        out.append(obj)
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_emit = sub.add_parser("emit")
    p_emit.add_argument("--host", type=Path, required=True)
    p_emit.add_argument("--stream", required=True)
    p_emit.add_argument("--out", type=Path, required=True)

    p_host = sub.add_parser("run-host")
    p_host.add_argument("--emit", type=Path, required=True)
    p_host.add_argument("--out", type=Path, required=True)

    args = ap.parse_args()
    if args.cmd == "emit":
        host_obj = load_host_manifest(args.host)
        packets = schedule_stream(host_obj, args.stream)
        write_jsonl(args.out, packets)
    else:
        emit_rows = read_jsonl(args.emit)
        actions = run_host_on_emit(emit_rows)
        write_jsonl(args.out, actions)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
