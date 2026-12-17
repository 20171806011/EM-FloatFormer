"""Exact finite collision LPs, a Fourier cross-check, and scale/geometry tests."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import cos, factorial, pi, sin
from pathlib import Path


OUTPUT = Path(__file__).with_name("results.json")
UNIT = 10**8
TIME_DEN = 16


def ordinate(s):
    """Round F(s) to UNIT^{-1} using certified rational Taylor bounds."""
    partial = s + sum(s**k / factorial(k) for k in range(21))
    tail = s**21 / factorial(21) / (1 - s / 22)
    lo, hi = (int(v * UNIT + Q(1, 2)) for v in (partial, partial + tail))
    assert lo == hi
    return lo


def sensor_bins(points, action, width):
    bins = {}
    for index, (s, v) in enumerate(points):
        bins.setdefault((v - action * s) // width, []).append(index)
    return list(bins.values())


def build_graph(values, partitions, times):
    # All labels are integers in units 1/(TIME_DEN*UNIT).
    arcs = []
    for t, bins in zip(times, partitions, strict=True):
        for group in bins:
            for i, j in combinations(group, 2):
                drift = t * (values[j] - values[i])
                arcs.extend([(i, j, drift, t), (j, i, -drift, t)])
    return arcs


def collision_lp(values, partitions, times, witness=False):
    arcs = build_graph(values, partitions, times)
    n = len(values)
    best = Q(0)
    best_walk = []
    # From each origin, maximize signed drift of each exact walk length.
    for start in range(n):
        scores = {start: 0}
        parents = []
        for length in range(1, n + 1):
            next_scores, previous = {}, {}
            for i, j, drift, t in arcs:
                if i in scores:
                    candidate = scores[i] + drift
                    if j not in next_scores or candidate > next_scores[j]:
                        next_scores[j] = candidate
                        previous[j] = (i, t)
            scores = next_scores
            parents.append(previous)
            if start in scores and scores[start] > best * length:
                best = Q(scores[start], length)
                if witness:
                    node, walk = start, []
                    for layer in reversed(parents):
                        i, t = layer[node]
                        walk.append([i, node, t])
                        node = i
                    best_walk = list(reversed(walk))
                    assert node == start

    # Independent primal check of the original bin LP at the dual optimum.
    # Integer potentials in units 1/(TIME_DEN*UNIT*denominator).
    den, num = best.denominator, best.numerator
    heights = [0] * n
    for _ in range(n - 1):
        prev = heights.copy()
        for i, j, drift, _ in arcs:
            heights[j] = max(heights[j], prev[i] + den * drift - num)
    for t, bins in zip(times, partitions, strict=True):
        for group in bins:
            projections = [heights[i] - den * t * values[i] for i in group]
            assert max(projections) - min(projections) <= num
    optimum = best / (2 * TIME_DEN * UNIT)
    return optimum, best_walk


def problem(points, times, actions, width, witness=False):
    bins = [sensor_bins(points, action, width) for action in actions]
    return collision_lp([ordinate(s) for s, _ in points], bins, times, witness)


def phase_energy(circulation, modulus):
    # Average |1-character(drift)|^2 over all frequencies.
    expected = 0 if circulation % modulus == 0 else 2
    total = 0.0
    for frequency in range(modulus):
        angle = 2 * pi * ((frequency * circulation) % modulus) / modulus
        total += (1 - cos(angle)) ** 2 + sin(angle) ** 2
    assert abs(total / modulus - expected) < 1e-12
    return expected


def ridge_sublevel_counts():
    # On the right of 1/4 the residuals from the tangent and quadratic
    # Taylor polynomials are increasing. Count the grid points by bisection.
    def exp_bounds(x):
        partial = sum(x**k/factorial(k) for k in range(21))
        return partial, partial+x**21/factorial(21)/(1-x/22)

    exp_lo, exp_hi = exp_bounds(Q(1, 4))
    mesh_den = 32768
    counts = []
    for power in (12, 18, 24, 30):
        eta = Q(1, 2**power)
        row = []
        for order in (1, 2):
            left, right = 0, mesh_den//4+1
            while left+1 < right:
                i = (left+right)//2
                x = Q(i, mesh_den)
                lo, hi = exp_bounds(x)
                poly = sum(x**k/factorial(k) for k in range(order+1))
                if exp_hi*(hi-poly) <= eta:
                    left = i
                else:
                    assert exp_lo*(lo-poly) > eta
                    right = i
            row.append(left+1)
        assert row[0] < row[1]
        counts.append({"tolerance": str(eta), "two_ridge": row[0], "three_ridge": row[1]})
    return {"horizontal_mesh": "1/4+i/32768, 0<=i<=8192", "counts": counts}


def all_action_partitions(points, width):
    # With fixed half-open bins, a change requires v-a*s = k*width.
    cuts = {Q(0), Q(1)}
    for s, v in points:
        if s:
            for k in range((v-s)//width, v//width + 1):
                a = (v - k * width) / s
                if 0 <= a <= 1:
                    cuts.add(a)
    cuts = sorted(cuts)
    samples = sorted(set(cuts) | {(a+b)/2 for a, b in zip(cuts, cuts[1:])})
    by_edges = {}
    for a in samples:
        bins = sensor_bins(points, a, width)
        key = frozenset(pair for group in bins for pair in combinations(group, 2))
        by_edges.setdefault(key, (a, bins))
    minimal = [entry for key, entry in by_edges.items() if not any(other < key for other in by_edges)]
    return len(samples), len(by_edges), minimal


def continuum_action_sweep():
    points = [(Q(i, 8), Q(j, 8)) for i, j in product(range(3), repeat=2)]
    values = [ordinate(s) for s, _ in points]
    samples, distinct, minimal = all_action_partitions(points, Q(1, 12))
    out = {}
    for middle in (1, 4, 8):
        times = (0, middle, 16)
        candidates = []
        for menu in product(minimal, repeat=3):
            actions, partitions = zip(*menu)
            opt, _ = collision_lp(values, partitions, times)
            candidates.append((opt, actions))
        best, actions = min(candidates)
        out[str(middle)] = {"optimum": str(best), "actions": list(map(str, actions))}
        if middle == 8:
            # Necessary Gaussian test on a nominal shared bin after moving
            # each (s,v) by at most 1/1000. Phi(-1) > 1/20 by integration.
            sigma = Q(1, 12)
            perturbation = Q(1, 1000)
            remaining = best - 3*perturbation - Q(1, 2*UNIT)
            assert sigma+4*perturbation < 2*sigma and remaining > 0
            assert Q(1, 10)*remaining**2 > sigma**4
            out[str(middle)]["gaussian_perturbation_radius"] = str(perturbation)
            out[str(middle)]["gaussian_pointwise_mse_floor"] = str(Q(1, 10)*remaining**2)
    return {"source_grid": "s=i/8, v=j/8, i,j=0..2", "sensor_bin_width": "1/12",
            "endpoint_and_midpoint_samples": samples, "distinct_graphs": distinct,
            "inclusion_minimal_graphs": len(minimal),
            "undominated_schedules_per_triple": len(minimal)**3,
            "middle_times_in_sixteenths_with_endpoints": out}


def cycle_fixture():
    points = [(Q(0), Q(1, 4)), (Q(1, 4), Q(1, 4)), (Q(1, 2), Q(1, 2))]
    times = (0, 8, 16)
    def solve(qs, actions=None):
        if actions is None:
            actions = [Q(q, TIME_DEN) for q in qs]
        return problem(points, qs, actions, Q(1, 32), True)
    pair_values = [solve(qs)[0] for qs in combinations(times, 2)]
    assert pair_values == [0, 0, 0]
    optimum, walk = solve(times)
    u = [ordinate(s) for s, _ in points]
    drift = sum(t * (u[j] - u[i]) for i, j, t in walk)
    assert len(walk) == 3 and optimum == Q(drift, 6 * TIME_DEN * UNIT) > 0
    assert optimum == Q(u[0] + u[2] - 2 * u[1], 12 * UNIT)
    escape = solve(times, [Q(1, 4)] * 3)[0]
    assert escape == 0
    return {
        "times_in_sixteenths": times, "two_query_optima": list(map(str, pair_values)),
        "three_query_optimum": str(optimum), "maximizing_walk_i_j_query": walk,
        "all_actions_one_quarter_optimum": str(escape),
        "fourier_modulus": 101, "cycle_drift_mod_101": drift % 101,
        "pair_and_triple_mean_character_energies": [phase_energy(0, 101), phase_energy(drift, 101)],
    }


def geometry_sweep():
    points = [(Q(i, 8), Q(j, 8)) for i, j in product(range(4), range(3))]
    values = [ordinate(s) for s, _ in points]
    bins = {t: sensor_bins(points, Q(t, TIME_DEN), Q(1, 16)) for t in range(17)}

    def solve(times, actions):
        return collision_lp(values, [bins[a] for a in actions], times)[0]

    families = {"uniform": (0, 4, 8, 12, 16), "dyadic": (0, 2, 4, 8, 16),
                "near_zero": (0, 1, 2, 3, 16), "uneven": (0, 3, 7, 12, 16)}
    out = {}
    for name, times in families.items():
        pair = max(solve(qs, qs) for qs in combinations(times, 2))
        multi = solve(times, times)
        # This finite action search permits arbitrary query dependence.
        menu = (0, 8, 16)
        minimum, selected = min((solve(times, acts), acts)
                                for acts in product(menu, repeat=len(times)))
        assert pair <= multi
        out[name] = {"times_in_sixteenths": times, "identity_best_pair": str(pair),
                     "identity_all": str(multi), "finite_menu_minimum": str(minimum),
                     "minimizing_actions_in_sixteenths": selected}
    # Exact maximum over every four-point subset of this nine-point mesh
    # that contains its endpoints, for the prescribed identity schedule.
    scores = {inner: solve((0, *inner, 16), (0, *inner, 16))
              for inner in combinations(range(2, 16, 2), 2)}
    largest = max(scores.values())
    return {"source_grid": "s=i/8, i=0..3; v=j/8, j=0..2", "sensor_bin_width": "1/16",
            "finite_action_menu_in_sixteenths": [0, 8, 16], "action_schedules_per_family": 243,
            "five_point_sets": out, "four_point_mesh_sets_tested": len(scores),
            "four_point_identity_max": str(largest),
            "maximizing_interior_pairs_in_sixteenths": [k for k, v in scores.items() if v == largest]}


def gap_and_residue_checks():
    # Close/far gap implication for integer coordinates and rational times.
    e, guard, span, tau = 1, 32, 128, Q(1, 8)
    assert tau * span + e < guard and e + 2 * e / tau < guard
    stages = Counter()
    for z, u in product(range(-e, e + 1), range(-span, span + 1)):
        d = abs(z - tau * u)
        if d <= e or d >= guard:
            stages["after_near"] += 1
            assert abs(u) <= 2 * e / tau
            d = abs(z - u)
            if d <= e or d >= guard:
                stages["after_far"] += 1
                assert abs(u) <= 2 * e

    # Minimax phase defect for every q<P, including the sharp P=3 obstruction.
    tested = 0
    for p in range(2, 65):
        for q in range(1, p):
            residues = [(j * q) % p for j in range(p + 1)]
            worst = Q(max(min(a, p - a) for a in residues), p)
            assert worst >= Q(1, 3)
            tested += 1
    def lifts_agree_modulo_period(z, u, j, p, k):
        # z,u are fine-grid integer indices. All lifts of the pair agree modulo k.
        base = z % k - Q(j, p) * (u % (p * k))
        actual = z - Q(j, p) * u
        return ((actual - base) / k).denominator == 1
    lifts = 0
    for p, k in product((2, 3, 5, 8), (3, 7)):
        for z, u, j in product(range(-2*k, 2*k+1), range(-p*k-1, p*k+2), range(p+1)):
            assert lifts_agree_modulo_period(z, u, j, p, k)
            lifts += 1
    return {"robust_gap_counts": dict(stages), "gap_parameters_e_B_D_tau": [1, 32, 128, "1/8"],
            "smaller_denominators_tested": tested, "residue_lifts_tested": lifts}


def nested_lift_checks():
    """Double lifting at adversarial offsets, in an exact rational curved chart."""
    r, sigma, period = Q(1, 2**48), Q(1, 2**24), Q(1, 2**14)
    step, hs, hz = r/32, Q(1, 1024), Q(1, 2048)
    fine_mod = int(period/step)
    qstep = period/8
    coarse_mod = int(128*(hs+hz+period)/qstep)
    cache = {}
    def exp_poly(s, degree):
        key = (s, degree)
        if key not in cache:
            cache[key] = sum(s**k/factorial(k) for k in range(degree+1))
        return cache[key]
    def round_index(x):
        return (x+Q(1, 2)) // 1
    count, wrapped_coarse, wrapped_target = 0, 0, 0
    for anchor, offset, v, z in product((Q(0), Q(3, 8)), (Q(0), hs*Q(31, 32)),
                                         (Q(1, 9), Q(5, 9)), (Q(1, 7), Q(5, 7))):
        s = anchor + offset
        d = 1 + exp_poly(anchor, 24)
        u = s + exp_poly(s, 25)
        intercept = anchor + exp_poly(anchor, 25) - d*anchor
        z0 = (z//hz) * hz
        qi = round_index((z-d*v)/qstep)
        partial_q = (qi % coarse_mod) * qstep
        nz, nu = round_index(z/step), round_index(u/step)
        for p in (3, 17, 257):
            for j, noise in product(sorted({0, 1, p//2, p}), (-18, 0, 18)):
                t = Q(j, p)
                y = v-t*s+sigma*noise
                predicted_q = z0-d*(y+t*anchor)
                qperiod = coarse_mod*qstep
                qlift = partial_q+qperiod*round_index((predicted_q-partial_q)/qperiod)
                assert qlift == qi*qstep
                target_residue = step*((nz % fine_mod)-t*(nu % (p*fine_mod)))
                prediction = qlift+d*y-t*intercept
                estimate = target_residue+period*round_index((prediction-target_residue)/period)
                assert estimate == step*(nz-t*nu)
                assert abs(estimate-(z-t*u)) <= step
                wrapped_coarse += qlift != partial_q
                wrapped_target += estimate != target_residue
                count += 1
    assert 0 < wrapped_coarse <= count and 0 < wrapped_target <= count
    return {"curvature": "F(s)=s+Taylor_25(exp,s) at zero; rational arithmetic",
            "r_sigma_B": list(map(str, (r, sigma, period))), "tested": count,
            "nonzero_coarse_lifts": wrapped_coarse, "nonzero_target_lifts": wrapped_target}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    results = {"model": "Free-height, finite sensor-bin LP; not Gaussian risk or message counts",
               "ordinate_scale": UNIT, "query_denominator": TIME_DEN,
               "triangle": cycle_fixture(), "geometry": geometry_sweep(),
               "full_action_interval_finite_source": continuum_action_sweep(),
               "arithmetic": gap_and_residue_checks(), "nested_lifts": nested_lift_checks(),
               "scalar_ridge_sublevels": ridge_sublevel_counts()}
    data = (json.dumps(results, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if args.write:
        OUTPUT.write_bytes(data)
    elif OUTPUT.read_bytes() != data:
        raise SystemExit("FAIL: computed results differ")
    print("PASS: cycle LP and primal certificates, geometries, Fourier and residue checks")


if __name__ == "__main__":
    main()
