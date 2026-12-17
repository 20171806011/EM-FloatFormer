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
import math
from fractions import Fraction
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


def adaptive_energy():
    """The second probe is chosen after the four even readings are known."""
    result = []
    successes = [True] * 7
    for old, hot in [((3, 3, 1, 1), 1), ((1, 1, 3, 3), 5)]:
        ds = list(worlds(6, (0, 2, 4, 6), old, 0))
        good = [d for d in ds if energy(d) < 40]
        widths = []
        for x in range(7):
            fibers = [[energy(d) for d in ds if d[x] == a] for a in {d[x] for d in ds}]
            decides = all(max(q) < 40 or min(q) >= 40 for q in fibers)
            successes[x] &= decides
            require(decides == (x == hot), (old, x, fibers))
            widths.append(max(max(q) - min(q) for q in fibers))
        require(all(d[hot] <= 3 for d in good) and len(good) == 6, old)
        require(widths.index(min(widths)) == hot, widths)
        result.append(dict(even_readings=list(old), selected_site=hot, legal=len(ds), safe=len(good),
                           worst_remaining_energy_width_by_site=widths))
    require(not any(successes), successes)
    return {"threshold": 40, "branches": result, "fixed_sites_deciding_both":
            [x for x, succeeds in enumerate(successes) if succeeds]}


def signed_compatibility():
    # All calculations are in half-units. The two real envelope endpoints are
    # on this lattice because distance times slope and input data are on it.
    tested = compatible = 0
    for sites in ((0, 2), (0, 1, 3), (0, 1, 1, 3)):
        for L, e in product((0, 1, 2), (0, 1)):
            for y in product(range(-2, 3), repeat=len(sites)):
                tested += 1
                def fits(d):
                    return (all(abs(a - b) <= L for a, b in zip(d, d[1:])) and
                            all(abs(d[s] - z) <= e for s, z in zip(sites, y)))
                xs = range(sites[-1] + 1)
                lo = [max(z - e - L * abs(x-s) for s, z in zip(sites, y)) for x in xs]
                hi = [min(z + e + L * abs(x-s) for s, z in zip(sites, y)) for x in xs]
                ok = all(abs(a-b) <= 2*e + L * abs(s-t)
                         for s, a in zip(sites, y) for t, b in zip(sites, y))
                require(ok == fits(lo) == fits(hi) == all(a <= b for a, b in zip(lo, hi)),
                        (sites, y, L, e))
                if ok:
                    compatible += 1
                    for a, b in zip(lo, hi):
                        require(Fraction(b-a, 2) <= max(abs(a), abs(b)), (a, b))
    return {"scale": "half units", "transcripts_with_model_parameters": tested,
            "compatible": compatible, "signed_counterexample": {"lower": -10, "upper": 1,
            "centered_radius": 5.5, "origin_radius": 10}}


def absolute_shrinkage():
    def mse(row, w):
        R, r, T, V = row
        return ((1-w)*R + w*r + T)**2 + V*w*w

    def weight(rows):
        A = sum((R-r)**2 + V for R, r, T, V in rows)
        D = sum((R+T)*(R-r) for R, r, T, V in rows)
        return 0 if D <= 0 else (1 if A <= D else Fraction(D, A))

    weights = [Fraction(k, 16) for k in range(17)]
    cases = corners = 0
    for row in product(range(4), range(4), range(2), range(3)):
        R, r, T, V = row
        w = weight([row])
        require(mse(row, w) == min(mse(row, t) for t in [*weights, w]), row)
        require((mse(row, w) < mse(row, 0)) == ((R+T)*(R-r) > 0), row)
        for t in [*weights, w]:
            observed = max(((t-1)*z + t*d - b)**2 + V*t*t
                           for z, d, b in product((-R, R), (-r, r), (-T, T)))
            require(observed == mse(row, t), (row, t))
            corners += 8
        cases += 1
    rows = [(3, 1, 0, 5), (1, 3, 0, 1)]
    pooled = weight(rows)
    separate = [weight([row]) for row in rows]
    common_mse = sum(mse(row, pooled) for row in rows)
    diagonal_mse = sum(mse(row, w) for row, w in zip(rows, separate))
    require(diagonal_mse < common_mse < sum(mse(row, 0) for row in rows), rows)
    return dict(scalar_cases=cases, signed_corner_evaluations=corners, example_rows=list(map(list, rows)),
                pooled_weight=str(pooled), pooled_mse=str(common_mse),
                diagonal_weights=list(map(str, separate)), diagonal_mse=str(diagonal_mse))


def complex_lens():
    # Translate an equal-radius two-disk intersection by a complex baseline.
    # Pythagoras gives radius 4. The antipodes +/-4i give a matching lower bound.
    feasible = [(x, y) for x, y in product(range(-5, 6), repeat=2)
                if (x-3)**2+y*y <= 25 and (x+3)**2+y*y <= 25]
    require((0, 4) in feasible and (0, -4) in feasible, feasible)
    require(max(x*x+y*y for x, y in feasible) == 16, feasible)
    return dict(probe_centers=[[7, 2], [13, 2]], probe_radii=[5, 5], center=[10, 2],
                enclosing_radius=4, integer_points=len(feasible))


def prior_shrinkage():
    count = 0
    for a, v, r, b in product(range(4), range(3), range(3), range(3)):
        A, D, C = a+v+r*r, a-r*b, a+b*b
        w = Fraction(max(D, 0), A) if A else 0
        def adversarial(t):
            return max(a*(1-t)**2 + v*t*t + (t*x-y)**2
                       for x, y in product((-r, r), (-b, b)))
        attained = adversarial(w)
        require(attained == C - (Fraction(max(D, 0)**2, A) if A else 0), (a,v,r,b))
        require((attained < adversarial(0)) == (D > 0), (a,v,r,b))
        require(all(attained <= adversarial(Fraction(k, 12)) for k in range(13)), (a,v,r,b))
        count += 1
    return dict(scalar_cases=count, retained_future_bias_bound=11,
                gain_before=12-11*11, gain_after=12-1*11)


def coupled_readout():
    # S = [[2,1],[1,2]], target correlation g=(4,7), r=(1,2), T=1.
    # The worst perturbations can align across rows in a single scalar task.
    def excess(w):
        x, y = w
        return 2*x*x + 2*x*y + 2*y*y - 2*(4*x+7*y) + (x+2*y)**2 + 2*(x+2*y)

    optimum = (Fraction(1, 3), Fraction(2, 3))
    best = excess(optimum)
    grid = [Fraction(k, 12) for k in range(13)]
    corners = 0
    for x, y in product(grid, repeat=2):
        actual = max(2*x*x + 2*x*y + 2*y*y - 2*(4*x+7*y) + (x*z+y*t-b)**2-b*b
                     for z, t, b in product((-1, 1), (-2, 2), (-1, 1)))
        require(actual == excess((x, y)) and best <= actual, (x, y))
        corners += 8
    require(best == Fraction(-13, 3), best)
    # With identity rows, v=(1,0), R=2 and r=(1,20), the high second-row
    # uncertainty is orthogonal to the useful update. Keep T=0 and V=1.
    require(1**2+20**2 >= 2**2 and (1**2+1) < 2**2, "anisotropic cone witness")
    return dict(coupled_optimum=list(map(str, optimum)), minimum_excess=str(best),
                signed_corner_evaluations=corners, absolute_example={
                    "radii": [1, 20], "enclosing_ball_squared": 401, "threshold": 4,
                    "no_feedback_mse": 4, "first_row_feedback_mse": 2})


def curvature_check():
    tested = 0
    for n in range(2, 7):
        for dd in product((-1, 0, 1), repeat=n-1):
            f = [-1, 1]
            for curvature in dd:
                f.append(2*f[-1]-f[-2]+curvature)
            for ea, eb in product((-1, 0, 1), repeat=2):
                a, b = f[0]+ea, f[n]+eb
                for t in range(n+1):
                    chord = Fraction((n-t)*a+t*b, n)
                    require(abs(f[t]-chord) <= 1 + Fraction(t*(n-t), 2), (f, a, b, t))
                    tested += 1
    return dict(max_gap=6, endpoint_error=1, second_difference_bound=1, comparisons=tested)


def probability_check():
    # Independent three-valued mean-zero probe errors. Enumerate their joint
    # law exactly, including rare errors (the confidence failure is nonzero).
    n, variance, alpha = 3, 1, Fraction(1, 10)
    probs = {-3: Fraction(1, 200), 0: Fraction(99, 100), 3: Fraction(1, 200)}
    # For comparison this finite law is 1-sub-Gaussian: E X^(2k) <= (2k-1)!!.
    # The moment ratio 9/(2k+1) is <=1 from k=4 onward.
    gaussian_moment = 1
    for k in range(1, 5):
        gaussian_moment *= 2*k-1
        require(Fraction(9**k, 100) <= gaussian_moment, k)
    e = math.sqrt(2*variance*math.log(2*n/float(alpha)))
    failure = sum(math.prod(probs[x] for x in errors)
                  for errors in product(probs, repeat=n) if any(abs(x) > e for x in errors))
    require(0 < failure <= alpha and 2 < e < 3, (e, failure))
    return dict(probes=n, variance_proxy=variance, alpha=str(alpha),
                confidence_radius=e, simultaneous_failure_exact=str(failure))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, help="compare computed report with an archived JSON file")
    parser.add_argument("--output", type=Path, help="write computed JSON to this file after any comparison")
    args = parser.parse_args()
    report = {"transcript_check": exhaust_transcripts(), "design_check": exhaust_designs(),
              "refinement_check": exhaust_refinements(), "threshold_example": threshold_example(),
              "adaptive_energy": adaptive_energy(), "signed_calibration": signed_compatibility(),
              "absolute_shrinkage": absolute_shrinkage(), "prior_shrinkage": prior_shrinkage(),
              "complex_lens": complex_lens(), "curvature": curvature_check(),
              "coupled_readout": coupled_readout(),
              "subgaussian_check": probability_check()}
    formatted = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.check:
        archived = json.loads(args.check.read_text(encoding="utf-8"))
        # The build driver independently recomputes and checks the Lean section.
        archived.pop("formal_verification", None)
        archived.pop("cloud_run", None)
        changed = sorted(k for k in archived.keys() | report.keys() if archived.get(k) != report.get(k))
        require(not changed, f"archived numerical results differ in {changed}")
        print("PASS: independently recomputed numerical results match", args.check)
    if args.output:
        args.output.write_text(formatted, encoding="utf-8")
    elif not args.check:
        print(formatted, end="")


if __name__ == "__main__":
    main()
