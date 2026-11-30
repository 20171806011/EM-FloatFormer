"""Conditional Stage 9B isolation validator and independent blind scorer."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
import sys
import tempfile
from pathlib import Path

FORBIDDEN_HOST_KEYS = frozenset({"table", "codebooks", "truth"})


def check_finite_json(obj: object, context: str) -> None:
    if isinstance(obj, dict):
        for value in obj.values():
            check_finite_json(value, context)
    elif isinstance(obj, list):
        for value in obj:
            check_finite_json(value, context)
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite JSON number in {context}")


def unique_object_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return obj


def load_json_strict(path: Path) -> object:
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object_hook)
    check_finite_json(data, str(path))
    return data


def load_jsonl_strict(path: Path) -> list[object]:
    rows: list[object] = []
    for idx, line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        if not line.strip():
            continue
        row = json.loads(line, object_pairs_hook=unique_object_hook)
        check_finite_json(row, f"{path}:{idx}")
        rows.append(row)
    return rows


def find_forbidden_keys(obj: object, forbidden: frozenset[str], prefix: str = "") -> list[str]:
    hits: list[str] = []
    if isinstance(obj, dict):
        for key, value in obj.items():
            loc = f"{prefix}.{key}" if prefix else str(key)
            if key in forbidden:
                hits.append(loc)
            hits.extend(find_forbidden_keys(value, forbidden, loc))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            hits.extend(find_forbidden_keys(item, forbidden, f"{prefix}[{idx}]"))
    return hits


def verify_sha256sums(directory: Path) -> int:
    manifest = directory / "SHA256SUMS"
    if not manifest.is_file():
        raise FileNotFoundError(f"Missing required SHA256SUMS in {directory}")
    expected: dict[str, str] = {}
    for line_no, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), start=1):
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            raise ValueError(f"Malformed SHA256SUMS line {manifest}:{line_no}")
        expected[parts[1]] = parts[0]

    actual = {
        p.relative_to(directory).as_posix()
        for p in directory.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS"
    }
    if actual != set(expected):
        raise ValueError(
            f"SHA256SUMS inventory mismatch in {directory}: "
            f"missing={sorted(set(expected) - actual)}, extra={sorted(actual - set(expected))}"
        )
    for rel, exp_sha in expected.items():
        got = hashlib.sha256((directory / rel).read_bytes()).hexdigest()
        if got != exp_sha:
            raise ValueError(f"SHA256SUMS mismatch for {directory / rel}: expected {exp_sha}, got {got}")
    return len(expected)


def wilson_interval(correct: int, total: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if total <= 0:
        raise ValueError("Total trials must be positive")
    p = correct / total
    denom = 1.0 + (z * z) / total
    center = (p + (z * z) / (2.0 * total)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * total)) / total)) / denom
    return max(0.0, center - half), min(1.0, center + half)


def score_prediction_stream(
    truth_obj: object,
    pred_rows: list[object],
) -> dict[str, object]:
    """Independently score host action JSONL rows against isolated truth JSON."""
    if not isinstance(truth_obj, dict):
        raise ValueError("Truth payload must be a JSON object")

    # Support keyed truth mapping {(id, query) -> correct_pair_or_label} or row list
    truth_map: dict[tuple[str, str], object] = {}
    if "rows" in truth_obj and isinstance(truth_obj["rows"], list):
        questions = truth_obj.get("questions", ["q0", "q1", "q2"])
        for row in truth_obj["rows"]:
            if not isinstance(row, dict) or "id" not in row:
                raise ValueError("Invalid truth row entry")
            rid = str(row["id"])
            if "correct" in row and isinstance(row["correct"], list):
                for q_idx, outcome in enumerate(row["correct"]):
                    q_name = str(questions[q_idx]) if q_idx < len(questions) else f"q{q_idx}"
                    truth_map[(rid, q_name)] = outcome
            elif "label" in row:
                q_name = str(row.get("query", "q0"))
                truth_map[(rid, q_name)] = row["label"]
    elif "answers" in truth_obj and isinstance(truth_obj["answers"], dict):
        for k, v in truth_obj["answers"].items():
            truth_map[(str(k), "default")] = v
    else:
        raise ValueError("Unrecognized truth JSON schema for independent blind scoring")

    if not pred_rows:
        raise ValueError("Prediction stream is empty")

    correct = 0
    total = 0
    for idx, pred in enumerate(pred_rows):
        if not isinstance(pred, dict) or "action" not in pred:
            raise ValueError(f"Prediction row {idx} missing `action`")
        if "truth" in pred or "correct" in pred:
            raise ValueError(f"Prediction row {idx} leaked truth fields")
        action = pred["action"]
        if type(action) is not int or action not in (0, 1):
            raise ValueError(f"Prediction row {idx} invalid binary action: {action!r}")

        rid = str(pred.get("id", pred.get("query_id", "")))
        q_name = str(pred.get("query", "default"))
        if (rid, q_name) in truth_map:
            target = truth_map[(rid, q_name)]
        elif (rid, "default") in truth_map:
            target = truth_map[(rid, "default")]
        else:
            raise ValueError(f"Prediction row {idx} key ({rid!r}, {q_name!r}) absent from truth")

        if isinstance(target, list):
            if len(target) != 2 or type(target[action]) is not int or target[action] not in (0, 1):
                raise ValueError(f"Invalid potential outcome pair for ({rid}, {q_name})")
            correct += target[action]
        elif type(target) is int and target in (0, 1):
            correct += int(action == target)
        else:
            raise ValueError(f"Invalid truth target value for ({rid}, {q_name})")
        total += 1

    lo, hi = wilson_interval(correct, total)
    return {
        "correct": correct,
        "total": total,
        "accuracy": correct / total,
        "wilson95_low": lo,
        "wilson95_high": hi,
    }


def inspect_stage9b_dir(directory: Path) -> dict[str, object]:
    manifest_count = verify_sha256sums(directory)

    host_files = sorted(
        p
        for p in directory.rglob("*host*.json")
        if p.is_file() and "host_out" not in p.name and not p.name.endswith(("_out.json", "_output.json"))
    )
    for hf in host_files:
        payload = load_json_strict(hf)
        hits = find_forbidden_keys(payload, FORBIDDEN_HOST_KEYS)
        if hits:
            raise ValueError(f"Forbidden static table/codebook/truth key(s) in {hf}: {hits}")

    emit_files = sorted(p for p in directory.rglob("*emit*.jsonl") if p.is_file())
    for ef in emit_files:
        rows = load_jsonl_strict(ef)
        for idx, row in enumerate(rows):
            hits = find_forbidden_keys(row, FORBIDDEN_HOST_KEYS)
            if hits:
                raise ValueError(f"Forbidden static table/codebook/truth key(s) in {ef}:{idx + 1}: {hits}")

    truth_files = sorted(p for p in directory.rglob("*truth*.json") if p.is_file())
    pred_files = sorted(
        p
        for pattern in ("*actions*.jsonl", "*host_out*.jsonl", "*predictions*.jsonl")
        for p in directory.rglob(pattern)
        if p.is_file()
    )

    scored: dict[str, object] = {}
    scorer_script = next(
        (p for name in ("blind_score.py", "score_blind.py") if (p := directory / name).is_file()),
        None,
    )
    if scorer_script is not None:
        with tempfile.TemporaryDirectory() as tmpdir:
            out_file = Path(tmpdir) / "scorer_out.json"
            proc = subprocess.run(
                [sys.executable, str(scorer_script), "--out", str(out_file)],
                cwd=directory,
                capture_output=True,
                encoding="utf-8",
                errors="replace",
                timeout=300,
                check=False,
            )
            if proc.returncode != 0:
                raise RuntimeError(f"{scorer_script} failed ({proc.returncode}):\n{proc.stdout}{proc.stderr}")
            if out_file.is_file():
                scored["package_scorer"] = load_json_strict(out_file)
    elif truth_files and pred_files:
        truth_obj = load_json_strict(truth_files[0])
        for pf in pred_files:
            rows = load_jsonl_strict(pf)
            scored[pf.relative_to(directory).as_posix()] = score_prediction_stream(truth_obj, rows)

    return {
        "directory": directory.as_posix(),
        "sha256sums_entries": manifest_count,
        "host_manifests_checked": len(host_files),
        "emit_streams_checked": len(emit_files),
        "truth_files": [p.relative_to(directory).as_posix() for p in truth_files],
        "prediction_files": [p.relative_to(directory).as_posix() for p in pred_files],
        "scores": scored,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    repo_root = args.repo_root.resolve()
    targets = [
        repo_root / "research/stage9b_sdr_soft_routing",
        repo_root / "research/stage9b_scaleup",
    ]
    present = [d for d in targets if d.exists()]
    if not present:
        summary = {
            "status": "skipped",
            "reason": "Stage 9B artifacts not yet present (Step 0)",
            "directories_checked": [d.relative_to(repo_root).as_posix() for d in targets],
        }
        print("Stage 9B artifacts not yet present (Step 0) — skipping blind scoring.")
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_bytes((json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8"))
        return 0

    reports = [inspect_stage9b_dir(d) for d in present]
    summary = {
        "status": "verified",
        "directories": reports,
    }
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    print(f"Verified and blind-scored {len(reports)} Stage 9B directory(ies).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
