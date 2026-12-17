"""CPU checks of switch coding and exact cluster randomization.

python verify.py writes results.json beside this file. --check only reads it.
The fading models are synthetic four-action decision problems. All action
tables, pairs and quantile boundaries are frozen before held-out evaluation.
"""

import argparse
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import integrate, special, stats


SNAPSHOT = Path(__file__).with_name("results.json")
SEED = 20261201
TRAIN = 65536
TEST = 262144
BITS = (1, 2, 4)
K = 6
ALPHA = Fraction(1, 20)
ROOT_TWO_PI = math.sqrt(2 * math.pi)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def phi(z):
    return np.exp(-0.5 * z * z) / ROOT_TWO_PI


def upper_gain(delta, sd):
    return float(sd * phi(delta / sd) - delta * special.ndtr(-delta / sd))


def gaussian_sweep():
    delta, sigma_u, sigma_noise = 0.04, 0.10, 0.25
    rows = []
    for rho in np.linspace(0.0, 0.95, 20):
        var_d = 2 * (1 - rho) * sigma_u**2
        var_y = var_d + sigma_noise**2
        beta = var_d / var_y
        sd = beta * math.sqrt(var_y)
        z = delta / sd
        # Independent tail integral with no subtraction of close probabilities.
        integrated = integrate.quad(lambda u: sd * u * phi(z + u), 0, np.inf,
                                    epsabs=1e-100, epsrel=1e-10)[0]
        asym = upper_gain(delta, sd)
        require(math.isclose(asym, integrated, rel_tol=2e-10), "Gaussian tail integral")
        require(0 < asym <= upper_gain(delta, math.sqrt(var_d)), "information ordering")
        gains = {}
        for bits in BITS:
            levels = 2**bits
            cuts = special.ndtri(np.arange(levels + 1) / levels)
            masses = -delta / levels + sd * (phi(cuts[:-1]) - phi(cuts[1:]))
            calibrated = np.maximum(masses, 0).sum()
            blind = masses[levels // 2:].sum()
            require(calibrated <= asym + 1e-14, "cell envelope")
            require(abs(blind - (-delta / 2 + sd / ROOT_TWO_PI)) < 1e-14, "blind half")
            gains[str(bits)] = {"calibrated": float(calibrated), "ignore_margin": float(blind)}
        require((gains["1"]["calibrated"] == 0) == (delta >= sd * math.sqrt(2 / math.pi)),
                "one-bit plateau")
        rows.append({"rho_win": float(rho), "sigma_eff": math.sqrt(var_d), "beta": beta,
                     "posterior_sd": sd, "posterior_zero_in_raw_y": delta / beta - delta,
                     "switch_probability": float(special.ndtr(-z)), "asymmetric_gain": asym,
                     "oracle_gain": upper_gain(delta, math.sqrt(var_d)), "equal_mass": gains})
    require(all(a["asymmetric_gain"] > b["asymmetric_gain"] for a, b in zip(rows, rows[1:])),
            "correlation sweep monotonicity")
    return {"delta": delta, "sigma_u": sigma_u, "sigma_est": sigma_noise, "rows": rows}


def estimate(x):
    return {"mean": float(np.mean(x)), "mc_se": float(np.std(x, ddof=1) / math.sqrt(len(x)))}


def eigen_map(x, contrast, common):
    """Apply an exchangeable matrix by its contrast and common eigenvalues."""
    return contrast * x + (common - contrast) * np.mean(x, axis=1, keepdims=True)


def generate(rng, n, model, contrast, common, noise):
    def standard():
        x = rng.standard_normal((n, 4))
        if model == "gaussian":
            return x
        return (x + 1j * rng.standard_normal(x.shape)) / math.sqrt(2)

    h = eigen_map(standard(), math.sqrt(contrast), math.sqrt(common))
    obs = h + math.sqrt(noise) * standard()
    m = eigen_map(obs, contrast / (contrast + noise), common / (common + noise))
    if model == "gaussian":
        return h, m
    post_var = (3 * contrast * noise / (contrast + noise) + common * noise / (common + noise)) / 4

    def posterior_score(mean):
        return 0.5 - np.exp(-np.abs(mean)**2 / (1 + post_var)) / (1 + post_var)

    rotated = eigen_map(obs[:64] * np.exp(0.731j), contrast / (contrast + noise),
                        common / (common + noise))
    require(np.allclose(posterior_score(rotated), posterior_score(m[:64]), atol=2e-15, rtol=0),
            "U(1) invariance")
    return 0.5 - np.exp(-np.abs(h)**2), posterior_score(m)


def symmetric_codes(evidence, cuts):
    winner = np.argmax(evidence, axis=1)
    pair = np.asarray(evidence[:, 1] > evidence[:, 0], dtype=int)
    gap = np.max(evidence, axis=1) - np.partition(evidence, 2, axis=1)[:, 2]
    return {1: (pair, pair), 2: (winner, winner),
            4: (4 * winner + np.searchsorted(cuts, gap), winner)}, gap


def select_table(codes, scores, levels):
    sums = np.stack([np.bincount(codes, weights=col, minlength=levels)
                     for col in scores.T], axis=1)
    return np.argmax(sums, axis=1)


def evaluate_actions(actions, posterior, utility):
    rows = np.arange(len(actions))
    predicted = posterior[rows, actions] - posterior[:, 0]
    realized = utility[rows, actions] - utility[:, 0]
    residual = estimate(realized - predicted)
    require(abs(residual["mean"]) <= 6 * residual["mc_se"] + 1e-14, "latent/posterior agreement")
    return {"switch_frequency": float(np.mean(actions != 0)), "posterior_gain": estimate(predicted),
            "latent_gain": estimate(realized), "latent_minus_posterior": residual}


def gaussian_max_mean(offsets):
    # Density of the maximum of four independent unit normals with means -d.
    def integrand(x):
        marginals = special.ndtr(x + offsets)
        density = sum(phi(x + d) * np.prod(np.delete(marginals, j))
                      for j, d in enumerate(offsets))
        return x * density

    return integrate.quad(integrand, -np.inf, np.inf, epsabs=1e-12)[0]


def pair_reference(model, contrast, common, noise, d):
    """Population switch probability and unscaled gain for the frozen pair."""
    contrast_m = contrast**2 / (contrast + noise)
    if model == "gaussian":
        sd = math.sqrt(2 * contrast_m)
        return float(special.ndtr(-d / sd)), upper_gain(d, sd)
    common_m = common**2 / (common + noise)
    a = (3 * contrast_m + common_m) / 4  # variance of a posterior mean
    r = (common_m - contrast_m) / (4 * a)
    k = 2 - a  # 1 + posterior residual variance, for a unit-variance channel
    c = a * (1 - r**2)

    def integrand(t):
        # P=|M1|^2=a*t; given P, 2|M2|^2/c is noncentral chi-squared.
        # Exponential tilting by exp(-|M2|²/k) rescales its complex Gaussian
        # variance to ck/(c+k), mean to k/(c+k) times the untilted mean.
        p = a * t
        cutoff = math.exp(-p / k) - k * d
        if cutoff <= 0:
            return np.zeros(2)
        lower_power = -k * math.log(cutoff)
        mean_sq = r**2 * p
        tail = stats.ncx2.sf(2 * lower_power / c, 2, 2 * mean_sq / c)
        ratio = k / (k + c)
        tilted = (ratio * math.exp(-mean_sq / (k + c)) *
                  stats.ncx2.sf(2 * lower_power / (ratio * c), 2, 2 * ratio * mean_sq / c))
        return np.array([tail, (cutoff * tail - tilted) / k]) * math.exp(-t)

    value = integrate.quad_vec(integrand, 0, np.inf, epsabs=1e-13, epsrel=1e-10)[0]
    return float(value[0]), float(value[1])


def four_windows(rng, model):
    if model == "gaussian":
        # Contrast variance one; common fading cancels in every action difference.
        contrast, common, noise = 1.0, 7.0, 9999.0
        offsets = np.array([0.0, 0.025, 0.031, 0.038])
        excess = gaussian_max_mean(offsets)
        scales = [0.0964 / excess, 0.013 / excess]
        distribution = "unbounded Gaussian utility proxy; location shifts are accuracy-scale anchors"
    else:
        contrast, common, noise = 0.4, 2.8, 70.0
        offsets = np.array([0.0, 0.009, 0.011, 0.013])
        scales = [0.408, 0.055]
        distribution = "bounded success probabilities from correlated circular Gaussian channel power"
    _, fit_evidence = generate(rng, TRAIN, model, contrast, common, noise)
    latent, evidence = generate(rng, TEST, model, contrast, common, noise)
    _, fit_gap = symmetric_codes(fit_evidence, [])
    cuts = np.quantile(fit_gap, [0.25, 0.50, 0.75])
    fit_codes, _ = symmetric_codes(fit_evidence, cuts)
    test_codes, _ = symmetric_codes(evidence, cuts)
    fit_scores = fit_evidence - offsets
    pairs = list(itertools.combinations(range(4), 2))
    pair = max(pairs, key=lambda ids: float(np.mean(np.max(fit_scores[:, ids], axis=1))))
    require(pair == (0, 1), "preferred development pair")
    pair_prob, pair_excess = pair_reference(model, contrast, common, noise, offsets[1])
    tables = {b: select_table(fit_codes[b][0], fit_scores, 2**b) for b in BITS}
    require(all(np.all(table == 0) for table in tables.values()), "development cell tables stay")
    rows = []
    for target, scale in zip([0.7452, 0.877], scales):
        posterior = target + scale * (evidence - offsets)
        utility = target + scale * (latent - offsets)
        if model == "u1":
            require(target - scale * (0.5 + offsets.max()) >= 0 and target + scale * 0.5 <= 1,
                    "bounded utilities")
        symmetric = {}
        for b in BITS:
            cells, blind = test_codes[b]
            fit_decode = tables[b][cells]
            require(cells.min() == 0 and cells.max() == 2**b - 1, "alphabet")
            symmetric[str(b)] = {
                "development_action_by_code": tables[b].tolist(),
                "calibrated": evaluate_actions(fit_decode, posterior, utility),
                "ignore_margin": evaluate_actions(blind, posterior, utility),
                "balanced_prior_gain_same_blind_rule": estimate(
                    scale * (evidence[np.arange(TEST), blind] - evidence[:, 0]))}
            require(symmetric[str(b)]["ignore_margin"]["posterior_gain"]["mean"] < 0,
                    "negative expected gain estimate")
            require(symmetric[str(b)]["balanced_prior_gain_same_blind_rule"]["mean"] > 0,
                    "exchangeable control")
        pair_choice = np.asarray(pair)[np.argmax(posterior[:, pair], axis=1)]
        flag = evaluate_actions(pair_choice, posterior, utility)
        gain_est = flag["posterior_gain"]
        require(abs(gain_est["mean"] - scale * pair_excess) < 6 * gain_est["mc_se"],
                "population pair reward versus paired simulation")
        require(abs(flag["switch_frequency"] - pair_prob) < 6 * math.sqrt(pair_prob * (1-pair_prob) / TEST),
                "population pair probability versus simulation")
        all_actions = evaluate_actions(np.argmax(posterior, axis=1), posterior, utility)
        require(flag["posterior_gain"]["mean"] > 0 and all_actions["posterior_gain"]["mean"]
                >= flag["posterior_gain"]["mean"], "representable envelopes")
        oracle = estimate(np.max(utility, axis=1))
        anchor = 0.8416 if target == 0.7452 else 0.890
        require(abs(oracle["mean"] - anchor) < 0.002, "synthetic oracle scale")
        rows.append({"population_fixed": target, "fixed": estimate(utility[:, 0]),
                     "utility_scale": scale, "latent_oracle": oracle, "symmetric": symmetric,
                     "asymmetric_1bit": flag, "population_pair_switch_probability": pair_prob,
                     "population_pair_gain": scale * pair_excess, "asymmetric_2bit_all_actions": all_actions})
    return {"distribution": distribution, "development_n": TRAIN, "evaluation_n": TEST,
            "covariance_contrast_eigenvalue": contrast, "covariance_common_eigenvalue": common,
            "observation_noise_variance": noise, "unit_offsets": offsets.tolist(),
            "development_gap_quartiles": cuts.tolist(), "frozen_pair_zero_indexed": list(pair),
            "sample_latent_utility_corr_12": float(np.corrcoef(latent[:, :2].T)[0, 1]),
            "rows": rows}


def late_query():
    """Exhaustive four late binary queries, sixteen decoding rows, 32 early states."""
    signs = np.array(list(itertools.product((-1, 1), repeat=4)))
    amplitudes = np.repeat([1, 9], 16)
    masses = np.repeat([15, 1], 16)  # denominator 256
    observed = amplitudes[:, None] * np.tile(signs, (2, 1))
    rows = np.array(list(itertools.product((0, 1), repeat=4)))
    centered = observed @ rows.T
    true = (observed - 2) @ rows.T
    normalizer = 4 * int(masses.sum()) * 100  # query average and utility scale
    values = {}
    for b in BITS:
        levels = 2**b
        books = list(itertools.combinations(range(16), levels))

        def envelope(score, book):
            return int(score[:, book].max(axis=1) @ masses)

        closed = [book for book in books if set(book) == {15 - word for word in book}]
        blind_book = max(closed, key=lambda book: envelope(centered, book))
        require(envelope(centered, blind_book) == max(envelope(centered, book) for book in books),
                "balanced-prior optimal book")
        best_book = max(books, key=lambda book: envelope(true, book))
        blind_scores = centered[:, blind_book]
        # In a tie choose the last row if s_1>0 and first if s_1<0. Global sign
        # reversal then complements the transmitted action row, even on ties.
        last = levels - 1 - np.argmax(blind_scores[:, ::-1], axis=1)
        code = np.where(observed[:, 0] > 0, last, np.argmax(blind_scores, axis=1))
        blind_rows = np.asarray(blind_book)[code]
        blind_gain = int(true[np.arange(len(true)), blind_rows] @ masses)
        refit_gain = 0
        for cell in range(levels):
            mask = code == cell
            refit_gain += int((true[mask] * masses[mask, None]).sum(axis=0).max())
        gain = envelope(true, best_book)
        calibrated_rows = np.asarray(best_book)[np.argmax(true[:, best_book], axis=1)]
        word_frequency = Fraction(int(masses[calibrated_rows != 0].sum()), int(masses.sum()))
        require(blind_gain < refit_gain == 0 < gain, "shared late-query trap")
        values[str(b)] = {"books_searched": len(books), "symmetric_book_row_ids": list(blind_book),
                          "aligned_book_row_ids": list(best_book),
                          "blind_gain": float(Fraction(blind_gain, normalizer)),
                          "refit_same_cells_gain": float(Fraction(refit_gain, normalizer)),
                          "optimal_gain": float(Fraction(gain, normalizer)),
                          "optimal_gain_fraction": str(Fraction(gain, normalizer)),
                          "probability_nonbaseline_row": float(word_frequency)}
    oracle = (np.maximum(observed - 2 + 5, 0) + np.maximum(observed - 2 - 5, 0)).sum(axis=1)
    oracle_gain = Fraction(int(oracle @ masses), 2 * normalizer)
    unlimited = int(np.maximum(observed - 2, 0).sum(axis=1) @ masses)
    require(values["4"]["optimal_gain"] == float(Fraction(unlimited, normalizer)) < oracle_gain,
            "four bits suffice for four late binary actions")
    return {"baseline": 0.8, "query_probabilities": [0.25] * 4,
            "amplitudes": [1, 9], "amplitude_probabilities": [15/16, 1/16],
            "difference": "0.01*(A*s_j - 2 + 5*xi_j); s_j and hidden xi_j are independent fair signs",
            "oracle_gain_fraction": str(oracle_gain), "oracle_gain": float(oracle_gain),
            "codes": values}


def sign_sums(magnitudes):
    """Every signed integer sum, including duplicate sums and both zero signs."""
    sums = np.array([0], dtype=np.int64)
    for magnitude in magnitudes:
        sums = np.concatenate((sums - magnitude, sums + magnitude))
    return sums


def tail_counts(magnitudes, observed):
    values = sign_sums(magnitudes)
    return {"two_sided": int(np.count_nonzero(np.abs(values) >= abs(observed))),
            "one_sided_greater": int(np.count_nonzero(values >= observed))}


def sign_resolution():
    rows = []
    for g in range(6, 21):
        unit = [1] * g
        all_pos = tail_counts(unit, g)
        zero = tail_counts(unit[:-1] + [0], g - 1)
        opposite = tail_counts(unit, g - 2)
        tiny = [1] + [3] * (g - 1)
        tiny_opp = tail_counts(tiny, sum(tiny) - 2)
        median = list(range(100, 100 + g))
        # Lower median for even g. No two magnitudes sum below its value.
        rank = (g - 1) // 2
        mid_opp = tail_counts(median, sum(median) - 2 * median[rank])
        for counts, one_tail in [(all_pos, 1), (zero, 2), (opposite, g + 1),
                                 (tiny_opp, 2), (mid_opp, rank + 2)]:
            require(counts == {"two_sided": 2 * one_tail, "one_sided_greater": one_tail},
                    "exact tail count")
        rows.append({"G": g, "denominator": 2**g, "all_positive": all_pos, "one_zero": zero,
                     "one_opposite_equal_magnitudes": opposite,
                     "one_opposite_unique_smallest": tiny_opp,
                     "one_opposite_distinct_lower_median": mid_opp})
    # A candidate can pass as a later Holm rank with K*p > alpha.
    p = sorted([Fraction(2, 512)] * 5 + [Fraction(20, 512)])
    adjusted = []
    for i, raw in enumerate(p):
        adjusted.append(min(1, max([raw * (K - i)] + adjusted)))
    require(adjusted[-1] < ALPHA and K * p[-1] > ALPHA, "later Holm rank")
    return {"G_min_first_Holm_two_sided": next(r["G"] for r in rows if
            Fraction(r["all_positive"]["two_sided"], r["denominator"]) <= ALPHA / K),
            "G_min_first_Holm_one_sided": next(r["G"] for r in rows if
            Fraction(r["all_positive"]["one_sided_greater"], r["denominator"]) <= ALPHA / K),
            "G9_later_Holm_example_raw": [float(v) for v in p],
            "G9_later_Holm_example_adjusted": [float(v) for v in adjusted], "rows": rows}


def exact_power(g, weighted):
    # Independent alternative signs, fixed magnitudes and prespecified weights.
    # The five companion arms have all-zero differences (p=1), so this is also
    # the probability of an actual Holm rejection, not just crossing a cutoff.
    levels = ([(1, 9, 10), (1, 3, 4), (4, 1, 2)] * (g // 3))
    weights = ([10, 3, 0] if weighted else [1, 1, 1]) * (g // 3)
    magnitudes = [a * w for (a, _, _), w in zip(levels, weights)]
    null_counts = np.bincount(np.abs(sign_sums(magnitudes)))
    tails = np.cumsum(null_counts[::-1])[::-1]
    alternative = {0: 1}
    denominator = 1
    mean, variance = 0.0, 0.0
    for (_, numerator, total), a in zip(levels, magnitudes):
        following = {}
        for s, count in alternative.items():
            following[s + a] = following.get(s + a, 0) + count * numerator
            following[s - a] = following.get(s - a, 0) + count * (total - numerator)
        alternative = following
        denominator *= total
        bias = 2 * numerator / total - 1
        mean += a * bias
        variance += a**2 * (1 - bias**2)
    rejected = sum(count for s, count in alternative.items()
                   if Fraction(int(tails[abs(s)]), 2**g) <= ALPHA / K)
    power = Fraction(rejected, denominator)
    require(sum(alternative.values()) == denominator, "alternative probability mass")
    return {"noncentrality": mean / math.sqrt(variance), "power": float(power),
            "exact_power": str(power)}


def compute():
    streams = np.random.SeedSequence(SEED).spawn(2)
    power = [{"G": g, "equal_weight": exact_power(g, False),
              "inverse_variance_signal_weight": exact_power(g, True)} for g in [9, 12, 15, 18]]
    require(power[0]["inverse_variance_signal_weight"]["power"] == 0
            and power[1]["inverse_variance_signal_weight"]["power"] > power[1]["equal_weight"]["power"],
            "discreteness and eventual recovery")
    return {"seed": SEED, "holm_family_size": K, "alpha": float(ALPHA),
            "gaussian_pair": gaussian_sweep(),
            "gaussian_four": four_windows(np.random.default_rng(streams[0]), "gaussian"),
            "u1_four": four_windows(np.random.default_rng(streams[1]), "u1"),
            "four_late_binary_queries": late_query(),
            "sign_flip": sign_resolution(), "snr_stratified_exact_power": power}


def check(actual, saved, key="root"):
    if isinstance(actual, dict):
        require(isinstance(saved, dict) and actual.keys() == saved.keys(), key)
        for name in actual:
            check(actual[name], saved[name], key + "." + name)
    elif isinstance(actual, list):
        require(isinstance(saved, list) and len(actual) == len(saved), key)
        for i, (a, s) in enumerate(zip(actual, saved)):
            check(a, s, f"{key}[{i}]")
    elif isinstance(actual, float):
        require(isinstance(saved, (int, float)) and math.isclose(actual, saved, rel_tol=2e-9,
                abs_tol=0.0 if 0 < abs(actual) < 1e-12 else 2e-13), key)
    else:
        require(type(actual) is type(saved) and actual == saved, key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="recompute and compare; read only")
    args = parser.parse_args()
    result = compute()
    if args.check:
        check(result, json.loads(SNAPSHOT.read_text(encoding="utf-8")))
        print("PASS: numerical checks and saved results agree.")
    else:
        SNAPSHOT.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8")
        print("PASS: wrote results.json.")


if __name__ == "__main__":
    main()
