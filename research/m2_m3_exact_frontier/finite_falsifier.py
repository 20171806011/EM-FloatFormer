"""Finite A2 Bayes/minimax search and dyadic crowding audit (CPU only).

Run: python research/m2_m3_exact_frontier/finite_falsifier.py
Every optimization is over the documented finite model only.
"""

import argparse
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.special import ndtr


L = np.log(2.0)


def midpoint_source(v_prior):
    unit = np.array([0.25, 0.75])
    s_points = np.log1p(unit)
    v_points = np.log1p(unit) if v_prior == "repository" else L * unit
    return np.array(list(itertools.product(s_points, v_points, unit))).T


def gaussian_bin_masses(means, sigma, cutoffs):
    """Fold the right tail so that small positive bin masses avoid 1 - 1."""
    edges = np.r_[-np.inf, cutoffs, np.inf]
    ends = (edges[:, None] - means[None, :]) / sigma
    left, right = ends[:-1], ends[1:]
    mass = np.where(left >= 0, ndtr(-left) - ndtr(-right), ndtr(right) - ndtr(left))
    assert np.min(mass) >= 0
    np.testing.assert_allclose(mass.sum(axis=0), 1, atol=3e-14, rtol=0)
    return mass


def enumerate_channel(v_prior, sigma, intervals, action_steps):
    """Return quadratic risk coefficients for every subset, action and delta.

    Per action, bin and subset, use the unnormalized posterior pair risks.
    Cache the (z, F(s)) covariance coefficients for arbitrary later queries.
    """
    s, v, z = midpoint_source(v_prior)
    count = s.size
    cutoffs = np.linspace(-L - 8 * sigma, L + 8 * sigma, intervals + 1)
    actions = np.linspace(0, 1, action_steps + 1)
    masks = np.arange(1 << count)
    bits = ((masks[:, None] >> np.arange(count)) & 1).astype(bool)
    i, j = np.triu_indices(count, 1)
    pairs_in_set = bits[:, i] & bits[:, j]
    dz = z[i] - z[j]
    vectors = []
    for delta in (0, 1):
        f = s + delta * np.exp(s)
        df = f[i] - f[j]
        vectors.extend([dz ** 2, -2 * dz * df, df ** 2])
    vectors = np.array(vectors).T
    coeffs = np.empty((actions.size, masks.size, 2, 3))
    for a_index, a in enumerate(actions):
        chan = gaussian_bin_masses(v - a * s, sigma, cutoffs)
        # einsum avoids tiny matrix multiplication thread-pool overhead.
        denom = np.einsum("mi,bi->mb", bits, chan)
        # Bins with negligible cell likelihood contribute zero at this
        # precision. Mask before division to avoid an overflowing reciprocal.
        inv_denom = np.divide(1, denom, out=np.zeros_like(denom), where=denom > 1e-280)
        pair_masses = np.einsum("mb,bp->mp", inv_denom, chan[:, i] * chan[:, j])
        coeffs[a_index] = ((pair_masses * pairs_in_set) @ vectors / count).reshape(-1, 2, 3)
    return coeffs


def optimize(coeffs, delta, queries):
    """Enumerate all deterministic one-bit encoders; solve the shared-seed LP."""
    queries = np.asarray(queries)
    basis = np.array([np.ones_like(queries), queries, queries ** 2])
    risks = np.einsum("ams,st->amt", coeffs[:, :, delta], basis)
    assert risks.min() >= -1e-12
    optimal_subsets = np.maximum(0, risks.min(axis=0))
    full = risks.shape[1] - 1
    # Swap the two message labels to put the final state in message 1.
    # Mask 0 encodes a constant. Every other partition appears exactly once.
    mask = np.arange((full + 1) // 2)
    losses = optimal_subsets[mask] + optimal_subsets[full ^ mask]
    det = losses.max(axis=1)
    # Dual LP chooses a probability law on queries to maximize the smallest
    # expected loss across partitions. Primal and dual are checked separately.
    nq = queries.size
    ne = losses.shape[0]
    dual = linprog(np.r_[np.zeros(nq), -1], A_ub=np.c_[-losses, np.ones(ne)],
                   b_ub=np.zeros(ne), A_eq=[np.r_[np.ones(nq), 0]], b_eq=[1],
                   bounds=(0, None), method="highs")
    primal = linprog(np.r_[np.zeros(ne), 1], A_ub=np.c_[losses.T, -np.ones(nq)],
                     b_ub=np.zeros(nq), A_eq=[np.r_[np.ones(ne), 0]], b_eq=[1],
                     bounds=(0, None), method="highs")
    assert primal.success and dual.success
    mixed_empirical_upper = float((primal.x[:-1] @ losses).max())
    mixed_empirical_lower = float((losses @ dual.x[:-1]).min())
    assert -1e-13 <= mixed_empirical_upper - mixed_empirical_lower <= 1e-7
    return {"deterministic_mse": float(det.min()), "shared_seed_mse": mixed_empirical_upper,
            "dual_lower": mixed_empirical_lower, "optimal_deterministic_mask": int(np.argmin(det))}


def crowding_exhaustive():
    """Test the maximal dyadic rejection bounds including t with a=1.

    Labels are exchangeable. Sorted action tuples and all binary bad masks
    exhaust the counting lemma for five queries on this nine-action grid.
    """
    n, depth = 5, 3
    action_den = 2 ** depth
    checked = 0
    removed_bad_ratio = 0.0
    removed_light = 0
    for actions in itertools.combinations_with_replacement(range(action_den + 1), n):
        # Use integer lengths and masses in all rejection tests.
        tree = []
        for level in range(depth + 1):
            denom = 2 ** level
            by_bin = {}
            for t, a in enumerate(actions):
                index = min(a * denom // action_den, denom - 1)
                by_bin[index] = by_bin.get(index, 0) | (1 << t)
            tree.extend((denom, mask) for mask in by_bin.values())
        light = 0
        for den, mask in tree:
            if 8 * den * mask.bit_count() < n:
                light |= mask
        assert 8 * light.bit_count() <= n
        for bad in range(2 ** n):
            dirty = 0
            for _, mask in tree:
                if 4 * (bad & mask).bit_count() > mask.bit_count():
                    dirty |= mask
            assert dirty.bit_count() <= 4 * bad.bit_count()
            if bad:
                removed_bad_ratio = max(removed_bad_ratio, dirty.bit_count() / bad.bit_count())
            removed_light = max(removed_light, light.bit_count())
            checked += 1
    return {"sorted_action_bad_configurations": checked, "maximum_dirty_to_bad_ratio": removed_bad_ratio,
            "maximum_light_rejections": removed_light, "grid": "5 queries; 9 actions; depth 3"}


def crowding_stress():
    """Exercise sparse bins, exact endpoints and the two-good-query geometry."""
    rng = np.random.default_rng(71806011)
    n, sigma = 1024, 1 / 16
    depth = int(np.ceil(np.log2(2 / sigma)))
    max_light_fraction = 0.0
    tested_pairs = 0
    for _ in range(1000):
        actions = np.where(rng.random(n) < 0.94, rng.random(n) ** 12, rng.random(n))
        actions[0], actions[-1] = 0, 1
        pair_bad = rng.random((2, n)) < 1 / 16
        light = np.zeros(n, dtype=bool)
        dirty = np.zeros_like(pair_bad)
        ids_per_depth = []
        for d in range(depth + 1):
            den = 2 ** d
            ids = np.minimum((den * actions).astype(int), den - 1)
            ids_per_depth.append(ids)
            total = np.bincount(ids, minlength=den)
            light |= 8 * total[ids] * den < n
            for k in range(2):
                bad_counts = np.bincount(ids[pair_bad[k]], minlength=den)
                dirty[k] |= 4 * bad_counts[ids] > total[ids]
        assert light.sum() * 8 <= n
        assert np.all(dirty.sum(axis=1) <= 4 * pair_bad.sum(axis=1))
        max_light_fraction = max(max_light_fraction, light.mean())
        kept = np.flatnonzero(~(light | dirty.any(axis=0)))
        if not kept.size:
            continue
        anchor = rng.choice(kept)
        for u in (0.01, 0.1, 0.3, L):
            radius = min(1, sigma / u)
            d = int(np.ceil(-np.log2(radius)))
            h = 2.0 ** (-d)
            ids = ids_per_depth[d]
            shared = np.flatnonzero((ids == ids[anchor]) & ~pair_bad.any(axis=0))
            assert radius / 2 < h <= radius
            assert shared.size >= max(2, n * h / 16)
            assert (shared[-1] - shared[0]) / n >= h / 32
            tested_pairs += 1
    assert max_light_fraction > 0 and tested_pairs > 0
    return {"random_tables": 1000, "retained_pair_scales_checked": tested_pairs,
            "maximum_light_fraction": float(max_light_fraction), "queries": n, "sigma": sigma}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("finite_results.json"))
    args = parser.parse_args()
    r = 1 / 16
    q_ray = np.linspace(0, 1, 17)
    result = {"r": r, "sensor_interior_intervals": 512, "action_intervals": 32,
              "source": "eight independent-coordinate midpoint-quantile product atoms, equiprobable",
              "messages": 2, "query_intervals_ray": 16, "dyadic_count": crowding_exhaustive(),
              "dyadic_geometry": crowding_stress(), "rays": [], "grids": [], "refinement": []}
    for v_prior in ("user_uniform", "repository"):
        for kappa in (0.1, 1 / 3, 0.5, 1, 2, 8, 32, 2048):
            coeffs = enumerate_channel(v_prior, kappa * r, 512, 32)
            for delta in (0, 1):
                search = optimize(coeffs, delta, q_ray)
                result["rays"].append(dict(v_prior=v_prior, kappa=kappa, delta=delta,
                                           risk_over_budget=search["shared_seed_mse"] / r ** 2, **search))
        coeffs = enumerate_channel(v_prior, np.sqrt(r), 512, 32)
        for p in (1, 2, 4, 8, 16):
            qs = np.arange(p + 1) / p
            for delta in (0, 1):
                result["grids"].append(dict(v_prior=v_prior, P=p, delta=delta, **optimize(coeffs, delta, qs)))
    for kappa in (0.1, 1, 8):
        old = None
        for steps in (16, 32, 64):
            coeffs = enumerate_channel("user_uniform", kappa * r, 16 * steps, steps)
            row = optimize(coeffs, 1, q_ray)
            if old is not None:
                assert row["shared_seed_mse"] <= old + 1e-7
            old = row["shared_seed_mse"]
            result["refinement"].append(dict(kappa=kappa, action_intervals=steps,
                                             sensor_intervals=16 * steps, **row))
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n",
                           encoding="utf-8", newline="\n")
    print(f"{len(result['rays'])} ray and {len(result['grids'])} mesh optimizations; "
          f"{len(result['refinement'])} refinements; {result['dyadic_count']}; {result['dyadic_geometry']}")


if __name__ == "__main__":
    main()
