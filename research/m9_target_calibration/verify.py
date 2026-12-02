#!/usr/bin/env python3
"""Exhaustively cross-check finite-grid claims, using only Python's standard library.

For a fixed transcript the search has no amplitude cutoff: the observation at
0 bounds d[0] by y[0]+e, and each unit grid step branches to all nonnegative
integers within one of the preceding value. The finite report alphabet used
by the outer test loop limits the transcripts tested, never the worlds in a
tested transcript. Repeated reports constrain the same latent amplitude.
"""
import argparse
import hashlib
import json
from itertools import combinations, product
from pathlib import Path


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def worlds(H, sites, reports, e):
    local = [[] for _ in range(H + 1)]
    for x, y in zip(sites, reports):
        local[x].append(y)
    if not local[0]:
        raise ValueError("This enumerator expects a reading at the left endpoint.")

    def extend(prefix):
        x = len(prefix)
        if x == H + 1:
            yield tuple(prefix)
            return
        if x == 0:
            a, b = 0, local[0][0] + e
        else:
            prev = prefix[-1]
            a, b = max(0, prev - 1), prev + 1
        for z in range(a, b + 1):
            if all(abs(z - y) <= e for y in local[x]):
                prefix.append(z)
                yield from extend(prefix)
                prefix.pop()

    yield from extend([])


def envelopes(H, sites, reports, e):
    observations = tuple(zip(sites, reports))
    low = tuple(max(0, max(y - e - abs(x-s) for s, y in observations)) for x in range(H + 1))
    high = tuple(min(y + e + abs(x-s) for s, y in observations) for x in range(H + 1))
    return low, high


def energy(d):
    return sum(z*z for z in d)


def covering_radius(H, sites):
    return max(min(abs(x - s) for s in sites) for x in range(H + 1))


def empty_counts():
    return dict(design_noise_pairs=0, transcripts=0, consistent=0, infeasible=0,
                compatible_worlds_summed_over_transcripts=0)


def design_family(H):
    if H == 0:
        yield (0,)
        yield (0, 0)
        return
    for k in range(H):
        for interior in combinations(range(1, H), k):
            sites = (0,) + interior + (H,)
            yield sites
            # Two separately recorded reports with the same allowed error at one site.
            yield tuple(sorted(sites + (sites[len(sites) // 2],)))


def exhaust_transcripts():
    digest = hashlib.sha256()
    counts = empty_counts()
    repeats = empty_counts()
    for H in range(5):
        for sites in design_family(H):
            for e in (0, 1):
                groups = [counts]
                if len(set(sites)) < len(sites):
                    groups.append(repeats)
                for g in groups:
                    g["design_noise_pairs"] += 1
                rho = covering_radius(H, sites)
                worst = -1
                for reports in product(range(4), repeat=len(sites)):
                    lo, hi = envelopes(H, sites, reports, e)
                    feasible = list(worlds(H, sites, reports, e))
                    datum = (H, sites, reports, e)
                    for g in groups:
                        g["transcripts"] += 1
                        g["consistent" if feasible else "infeasible"] += 1
                        g["compatible_worlds_summed_over_transcripts"] += len(feasible)
                    pairwise = all(abs(y - z) <= 2*e + abs(s - t)
                                   for s, y in zip(sites, reports) for t, z in zip(sites, reports))
                    require(bool(feasible) == pairwise, datum)
                    require(bool(feasible) == all(a <= b for a, b in zip(lo, hi)), datum)
                    if not feasible:
                        continue
                    require(tuple(map(min, zip(*feasible))) == lo, datum)
                    require(tuple(map(max, zip(*feasible))) == hi, datum)
                    require(lo in feasible and hi in feasible, datum)
                    peaks = [max(d) for d in feasible]
                    energies = [energy(d) for d in feasible]
                    bounds = (min(peaks), max(peaks), min(energies), max(energies))
                    require(bounds == (max(lo), max(hi), energy(lo), energy(hi)), datum)
                    worst = max(worst, bounds[1] - bounds[0])
                    digest.update((json.dumps([*datum, len(feasible), bounds],
                                              separators=(",", ":")) + "\n").encode("ascii"))
                require(worst == 2*e + rho, (H, sites, e, rho, worst))
    return {"H_values": list(range(5)), "e_values": [0, 1], "report_alphabet": [0, 1, 2, 3],
            "counts": counts, "counts_with_a_repeated_site": repeats,
            "consistent_transcript_extrema_sha256": digest.hexdigest()}


def exhaust_designs():
    designs = 0
    budget_pairs = 0
    threshold_triples = 0
    for H in range(1, 15):
        for k in range(H):  # distinct interior additions
            best = H
            for interior in combinations(range(1, H), k):
                best = min(best, covering_radius(H, (0,) + interior + (H,)))
                designs += 1
            budget_pairs += 1
            for r in range(H + 1):
                require((best <= r) == (H <= (k+1)*(2*r+1)), (H, k, r, best))
                threshold_triples += 1
    return {"H_min": 1, "H_max": 14, "designs": designs,
            "H_k_pairs": budget_pairs, "H_k_r_triples": threshold_triples}


def exhaust_refinements():
    # Exhaust all pairs of nested designs. For each initial design, retain the
    # best achievable radius at every addition count and compare the inverse.
    trials = 0
    base_designs = 0
    for H in range(1, 10):
        interior = set(range(1, H))
        for old_count in range(H):
            for old in combinations(sorted(interior), old_count):
                sites = (0,) + old + (H,)
                unused = sorted(interior.difference(old))
                best_at = []
                for n in range(len(unused) + 1):
                    radii = [covering_radius(H, sites + more) for more in combinations(unused, n)]
                    trials += len(radii)
                    best_at.append(min(radii))
                for r in range(H + 1):
                    brute = next(k for k, radius in enumerate(best_at) if radius <= r)
                    predicted = sum((b-a-1)//(2*r+1) for a, b in zip(sites, sites[1:]))
                    require(brute == predicted, (H, sites, r, brute, predicted))
                base_designs += 1
    return {"H_max": 9, "base_designs": base_designs, "nested_design_pairs": trials}


def threshold_example():
    def describe(sites, reports):
        ds = list(worlds(4, sites, reports, 0))
        qs, bs = sorted({energy(d) for d in ds}), sorted({max(d) for d in ds})
        return {"sites": list(sites), "reports": list(reports), "worlds": len(ds),
                "peak_values": bs, "energy_values": qs,
                "Q_lt_4_for_all_worlds": max(qs) < 4}
    prior = describe((0, 4), (0, 0))
    after = [describe((0, 2, 4), (0, z, 0)) for z in range(3)]
    require(prior["energy_values"] == [0, 1, 2, 3, 6], prior)
    require([d["energy_values"] for d in after] == [[0, 1, 2], [1, 2, 3], [6]], after)
    require([d["peak_values"] for d in after] == [[0, 1], [1], [2]], after)
    return {"H": 4, "e": 0, "endpoints_only": prior, "after_midpoint": after}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", type=Path, help="compare computed report with an archived JSON file")
    action.add_argument("--output", type=Path, help="write computed JSON to this file")
    args = parser.parse_args()
    report = {"transcript_check": exhaust_transcripts(), "design_check": exhaust_designs(),
              "refinement_check": exhaust_refinements(), "threshold_example": threshold_example()}
    formatted = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.check:
        require(json.loads(args.check.read_text(encoding="utf-8")) == report, "archived JSON differs")
        print("PASS: exhaustive report matches", args.check)
    elif args.output:
        args.output.write_text(formatted, encoding="utf-8")
    else:
        print(formatted, end="")


if __name__ == "__main__":
    main()
