"""Verify sharp exchange endpoints and apply them to a pinned historical OFDM table."""
import argparse
import hashlib
import itertools
import json
import math
import subprocess
from pathlib import Path


REVISION = "ec55c0e41d31148d236a37461aff4e0a0fe74fe9"
INPUT = "research/stage9a/routing_results.json"
DIGEST = "e5d609f3dee452a3f5089e836c620faeb7f1d8014931c4a56bfe06babd4d5b26"
HERE = Path(__file__).resolve().parent
DELTAS = (-1, 0, 1)


def endpoints(zero, one, radius, fixed=0):
    """Counts in each action row are ordered by delta = -1, 0, 1."""
    unm, unz, unp = zero
    sm, sz, sp = one
    reference = fixed * (unp + sp - unm - sm)
    initial = sp - sm - reference
    drop = min(radius, sp, unm + unz) + min(radius, unm, sp + sz)
    rise = min(radius, sm, unp + unz) + min(radius, unp, sm + sz)
    return [initial - drop, initial + rise]


def explicit_matchings(zero, one):
    """Enumerate labeled records, disjoint partners and all their bijections."""
    unselected = [d for d, count in zip(DELTAS, zero) for _ in range(count)]
    selected = [d for d, count in zip(DELTAS, one) for _ in range(count)]
    low = high = sum(selected)
    results = []
    matches = 0
    for size in range(min(len(unselected), len(selected)) + 1):
        for outs in itertools.combinations(range(len(selected)), size):
            for ins in itertools.permutations(range(len(unselected)), size):
                changed = selected.copy()
                for a, b in zip(outs, ins):
                    changed[a] = unselected[b]
                value = sum(changed)
                low = min(low, value)
                high = max(high, value)
                matches += 1
        results.append([low, high])
    return results, matches


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, parts - 1):
            yield (first,) + tail


def audit_small_tables():
    tables = cases = matches = 0
    for n in range(7):
        for counts in compositions(n, 6):
            zero, one = counts[:3], counts[3:]
            ranges, new_matches = explicit_matchings(zero, one)
            for radius, observed in enumerate(ranges):
                if endpoints(zero, one, radius) != observed:
                    raise ValueError((zero, one, radius, observed))
            matches += new_matches
            cases += len(ranges)
            tables += 1
    return dict(max_records=6, six_cell_tables=tables, table_radius_pairs=cases,
                enumerated_labeled_matchings=matches)


def possible_allocations(zero, one):
    """Enumerate alternative row-one histograms with both margins fixed."""
    totals = [x + y for x, y in zip(zero, one)]
    for minus in range(totals[0] + 1):
        for plus in range(totals[2] + 1):
            neutral = sum(one) - minus - plus
            if 0 <= neutral <= totals[1]:
                after = (minus, neutral, plus)
                cost = sum(max(x - y, 0) for x, y in zip(after, one))
                yield cost, plus - minus


def fixed_arm(arm_query, zero, one):
    counts = arm_query["counts"]
    if [sum(row) for row in counts] != [a + b for a, b in zip(zero, one)]:
        raise ValueError("Fixed-arm and one-bit delta margins disagree")
    totals = list(map(sum, zip(*counts)))
    occupied = [i for i, n in enumerate(totals) if n]
    if len(occupied) != 1:
        raise ValueError("Expected one fixed action")
    return occupied[0]


def build_panel(fold):
    arms = fold["arms"]
    n = fold["n_test"]
    codebook = fold["codebooks"]["0"][0]
    qdata = []
    curves = []
    for q, query in enumerate(arms["1bit"]["queries"]):
        zero, one = map(tuple, zip(*query["counts"]))
        f = fixed_arm(arms["0bit"]["queries"][q], zero, one)
        b = fixed_arm(arms["best_fixed_test_descriptive"]["queries"][q], zero, one)
        if f != codebook[q] or sum(zero) + sum(one) != n:
            raise ValueError("Frozen codebook or sample size mismatch")
        total_delta = zero[2] + one[2] - zero[0] - one[0]
        if b != int(total_delta > 0):
            raise ValueError("Test-best action mismatch")
        per_query = []
        all_allocations = list(possible_allocations(zero, one))
        for k in range(n // 2 + 1):
            valid = [score for cost, score in all_allocations if cost <= k]
            record = {}
            for name, arm in (("train", f), ("test_best", b)):
                bounds = endpoints(zero, one, k, arm)
                oracle_bounds = [min(valid) - arm * total_delta, max(valid) - arm * total_delta]
                if bounds != oracle_bounds:
                    raise ValueError((q, k, arm, bounds, oracle_bounds))
                record[name] = bounds
            per_query.append(record)
        for key, arm in (("train", "0bit"), ("test_best", "best_fixed_test_descriptive")):
            accuracy_gap = query["accuracy"] - arms[arm]["queries"][q]["accuracy"]
            if not math.isclose(per_query[0][key][0] / n, accuracy_gap, abs_tol=1e-12):
                raise ValueError("Published accuracy mismatch")
        qdata.append(dict(query=q, n=n, action_zero_counts=zero, action_one_counts=one,
                          train_fixed=f, test_best_fixed=b,
                          feasible_alternative_histograms=len(all_allocations)))
        curves.append(per_query)

    combined = []
    for k in range(n // 2 + 1):
        row = dict(k=k, by_query=[curve[k] for curve in curves])
        for key in ("train", "test_best"):
            row[key] = list(map(sum, zip(*(r[key] for r in row["by_query"]))))
        combined.append(row)
    # All larger radii have the same endpoints. Keep the first saturated row.
    last_change = max((k for k in range(1, len(combined))
                       if combined[k]["by_query"] != combined[k-1]["by_query"]), default=0)
    thresholds = {}
    for key in ("train", "test_best"):
        thresholds[key] = {
            "first_lower_nonpositive": next((r["k"] for r in combined if r[key][0] <= 0), None),
            "first_lower_negative": next((r["k"] for r in combined if r[key][0] < 0), None),
            "first_upper_positive": next((r["k"] for r in combined if r[key][1] > 0), None),
        }
    return dict(n_train=fold["n_train"], n_test=n, one_bit_codebook=fold["codebooks"]["1"],
                counts_order=list(DELTAS), query_denominator=n,
                sum_denominator=n * len(qdata), queries=qdata,
                sum_scope="Product of separate per-query exchange classes, each with radius k.",
                thresholds_for_sum=thresholds, saturation_k=last_change,
                bounds=combined[:last_change + 1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Optional byte-exact copy of the cited input")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--output", type=Path)
    group.add_argument("--check", action="store_true", help="Compare output with published panel.json")
    args = parser.parse_args()
    raw = args.source.read_bytes() if args.source else subprocess.check_output(
        ["git", "show", f"{REVISION}:{INPUT}"], cwd=HERE)
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Pinned input digest mismatch")
    result = dict(source=dict(revision=REVISION, path=INPUT, sha256=DIGEST),
                  independent_enumeration=audit_small_tables(),
                  ofdm=build_panel(json.loads(raw)["folds"]["ofdm"]))
    rendered = json.dumps(result, indent=2) + "\n"
    if args.check:
        if (HERE / "panel.json").read_text(encoding="utf-8") != rendered:
            raise ValueError("panel.json differs from the reproduced output")
        print("Verified labeled matchings, full OFDM allocations, archived accuracy gaps, and panel.json")
    elif args.output:
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
