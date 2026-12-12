"""Dot G1 fixed-G paired gates and prospective design checks. No confirmatory access."""

from fractions import Fraction as F
from functools import lru_cache
from math import exp, fsum, lcm, lgamma, log, log1p
import random
from collections import defaultdict
from hashlib import sha256
import json

N = 4096
SEED_R = 2026121201
SEED_C = 2026121202
Q = F(169, 512)  # 1-(7/8)^3
QC = Q / 50  # same mean one-way loss as ordinary stress
DELTA = (F(1, 50), F(3, 100))
SMALL = (33, 40, 48, 64, 80)
M = 84  # number of gates, not groups
REG = SMALL + (99, 149, 244, 328, 336, 344, 368, 576, 592, 600, 608, 640)
BUNDLE = SMALL + (99, 149, 154, 160, 240, 260)
CATA = SMALL + (244, 344, 368, 608, 768, 900, 1024, 1500, 1800, 2048)
ONE, TWO_THIRDS = F(1), F(2, 3)
# Error (1 - BF accuracy) and one-way (FP correct, BF incorrect) loss pairs
# as (quiet, stressed). All endpoints of a family see the same G groups.
LEVELS = {
    "regular": ((F(5, 100), F(18, 100)), (F(0), F(2, 100))),
    "catastrophe": ((F(5, 100), F(1)), (F(0), F(1))),
}


def p_upper_null(xs, threshold, lam=ONE, cap=ONE):
    """Exact p for H0: G^-1 sum E X_g >= threshold.
    Input X_g <= cap. Call with fractions, not unvalidated floating percentages.
    """
    if not xs or not (0 < lam <= 1 and 0 < threshold < cap):
        raise ValueError("empty sample, invalid bet or threshold")
    prod = F(1)
    for x in xs:
        if x > cap:
            raise ValueError("hard support assertion violated; do NOT clip")
        prod *= 1 - lam * x / cap
    return min(F(1), (1 - lam * threshold / cap) ** len(xs) / prod) if prod else F(1)


def paired_gate(rows, delta, *, lam=ONE, loss_cap=ONE):
    """One row per independent group: (both_correct, BF_only, FP_only, neither).
    Optional p-values are descriptive unless covered by a pre-fixed family.
    """
    err, loss, gain = [], [], []
    for row in rows:
        if len(row) != 4 or any(type(x) is not int or x < 0 for x in row) or sum(row) <= 0:
            raise ValueError("missing/invalid group")
        both, bf, fp, neither = row
        n = sum(row)
        err.append(F(fp + neither, n))
        loss.append(F(fp, n))
        gain.append(F(bf, n))
    pA = p_upper_null(err, F(1, 4), lam)
    pL = p_upper_null(loss, delta, lam, loss_cap)
    pR = p_upper_null(gain, delta, lam)
    pD = p_upper_null([l - r for l, r in zip(loss, gain)], delta, lam)
    return dict(absolute=pA, one_way=pL, gate=max(pA, pL), reverse=pR, net=pD, bidirectional=max(pL, pR))


def family_decisions(families, delta, *, scope="bonferroni", lam=ONE, loss_cap=ONE, strict=False):
    """Assumes fixed, prespecified full panels. Caller establishes group IDs,
    matching, support and independence; cell counts cannot verify those facts.
    """
    if len(families) != M or len({len(rows) for rows in families}) != 1:
        raise ValueError("need the complete fixed common 84-gate panel")
    ps = tuple(paired_gate(rows, delta, lam=lam, loss_cap=loss_cap)["gate"] for rows in families)

    def passes(p, a):
        return p < a if strict else p <= a

    if scope == "bonferroni":
        return tuple(passes(p, F(1, 20 * M)) for p in ps)
    if scope == "bundle":
        return passes(max(ps), F(1, 20))
    raise ValueError("unknown scope")


def first_n(base, m):
    """First n>=1 with base**n <= 1/(20m), using exact integer comparisons."""
    if not (0 < base < 1 and m >= 1):
        raise ValueError
    n = 1
    while base**n > F(1, 20 * m):
        n += 1
    return n


@lru_cache(None)
def kcut(g, threshold, levels, lam, cap, m):
    """Largest stress count passing the exact component gate, -1 if impossible."""
    lo, hi = levels
    if not (0 <= lo <= hi <= cap and 0 < threshold < cap and 0 < lam <= 1):
        raise ValueError
    ratios = [1 - lam * x / cap for x in (threshold, lo, hi)]
    d = lcm(*(x.denominator for x in ratios))
    t, a, b = (int(x * d) for x in ratios)
    goal = 20 * m * t**g
    left, right = -1, g + 1
    while right - left > 1:
        k = (left + right) // 2
        if a ** (g - k) * b**k >= goal:
            left = k
        else:
            right = k

    return left


def regular_trials(grid):
    """Independent replicates; prefixes reused only across candidate designs.
    Bit positions are groups. OR(shared, block, idiosyncratic) iid Bernoulli(1/8)
    masks; exact maximum stress count is sufficient for the entire 84-gate event.
    """
    rng = random.Random(SEED_R)
    z = rng.getrandbits
    gmax = max(grid)

    def shock():
        return z(gmax) & z(gmax) & z(gmax)

    masks = [(1 << g) - 1 for g in grid]
    out = {g: [] for g in grid}
    for _ in range(N):
        shared = shock()
        all_gates = []
        for _b in range(7):
            block = shared | shock()
            all_gates.extend(block | shock() for _j in range(12))
        for g, mask in zip(grid, masks):
            out[g].append(max((v & mask).bit_count() for v in all_gates))
    return out


def catastrophe_trials(grid):
    """One global all-gate stress indicator per independent group."""
    rng = random.Random(SEED_C)
    draw = rng.randrange
    num, den = QC.numerator, QC.denominator
    out = {g: [] for g in grid}
    for _ in range(N):
        k = start = 0
        for g in grid:
            k += sum(draw(den) < num for _j in range(g - start))
            out[g].append(k)
            start = g
    return out


@lru_cache(None)
def exact_cdf(n, k, q):
    """Exact Bin(n,q) CDF for rational q."""
    if n < 0 or not 0 <= q <= 1:
        raise ValueError("invalid binomial law")
    if k < 0:
        return F(0)
    if k >= n:
        return F(1)
    if q == 1:
        return F(0)
    a, b = q.numerator, q.denominator
    c = b - a
    term = c**n
    total = term
    for j in range(k):
        term = term * (n - j) * a // ((j + 1) * c)
        total += term
    return F(total, b**n)


@lru_cache(None)
def eighth(n):
    """Floating reference for Bin(n,1/8); n <= 640 here."""
    p = [0.875**n]
    for j in range(n):
        p.append(p[-1] * (n - j) / (7 * (j + 1)))
    return p


@lru_cache(None)
def regular_probability(n, k):
    """Analytic all-pass probability by conditioning on shared and block counts.
    Only a floating cross-check. The union lower bound below uses integers.
    """
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    private12 = [fsum(eighth(n - c)[: k - c + 1]) ** 12 for c in range(k + 1)]

    def block(u):
        b = eighth(n - u)
        return fsum(b[j] * private12[u + j] for j in range(k - u + 1))

    return min(1.0, fsum(eighth(n)[u] * block(u) ** 7 for u in range(k + 1)))


@lru_cache(None)
def cp_cut(n, den):
    """Min k for CP(1-1/den) one-sided lower > .8 via exact Bin(n,4/5) tail."""
    term = 4**n
    total = 0
    for j in range(n, -1, -1):
        total += term
        if total * den >= 5**n:
            return j + 1
        term = term * j // (4 * (n - j + 1))
    raise AssertionError


@lru_cache(None)
def cp_lower(k, n, den=20):
    """Lower CP bound solves P_p(Bin(n,p)>=k)=1/den; one-sided."""
    if k == 0:
        return 0.0
    if k == n:
        return (1 / den) ** (1 / n)
    const = lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
    a, b = 0.0, k / n
    for _ in range(60):
        p = (a + b) / 2
        term = exp(const + k * log(p) + (n - k) * log1p(-p))
        total = term
        for j in range(k, n):
            term *= (n - j) * p / ((j + 1) * (1 - p))
            total += term
            if term < total * 1e-17 or total >= 1 / den:
                break
        if total < 1 / den:
            a = p
        else:
            b = p
    return (a + b) / 2


def shape_free_bound(g, d, t):
    """Exact uniform power lower bound if EACH gate has E L<=.007, E B>=.90.
    Independent clusters, arbitrary bounded shapes/dependence across gates.
    Both components use lambda=1/2. No hard support cap below one assumed.
    """

    def tail(threshold, mu, cut):
        count = cut * g
        assert count.denominator == 1 and 0 < mu < cut < threshold < 1
        k = int(count)
        # log(1-x/2) >= x log(1/2) on [0,1].
        assert F(1, 2) ** k > (20 * M) * (1 - threshold / 2) ** g
        return (mu / cut) ** k * ((1 - mu) / (1 - cut)) ** (g - k)

    return 1 - M * (tail(d, F(7, 1000), t) + tail(F(1, 4), F(1, 10), F(15, 100)))


ROOT = F(1, 20)
P0 = {
    "p0_reconstruction_pass",
    "power_only_c5_full_bf16_equal",
    "metadata_only_timing_full_bf16_equal",
    "dark_noninterference",
    "encoder_query_blind",
    "clean_text_bypass_exact",
}
HARD_KEYS = P0 | {"c5_encoder_calls", "timing_control_encoder_calls"}
FLOW = {"train", "calibration", "confirm"}


def digest(x):
    return sha256(
        json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    ).hexdigest()


def allocation(gates):
    """Gate IDs include seed, endpoint, comparison, split, and any separate claim."""
    if not gates or any(not isinstance(g, str) or not g for g in gates) or len(set(gates)) != len(gates):
        raise ValueError("empty or duplicate gate")
    return {g: ROOT / len(gates) for g in sorted(gates)}


def minimum_zero(delta, alpha):
    # Match the pre-specified p <= alpha boundary exactly.
    d, a = F(delta), F(alpha)
    if not (0 < d < 1 and 0 < a < 1):
        raise ValueError("delta/alpha")
    n, tail = 0, F(1)
    while tail > a:
        n, tail = n + 1, tail * (1 - d)
    return n


def role_schedule(training_pairs, seed, epoch=0):
    """One role draw per group, both twin members share it. Opposite next epoch."""
    by_stratum = defaultdict(list)
    ids = set()
    for parental_id, stratum, split in training_pairs:
        if split != "train" or parental_id in ids or not parental_id:
            raise ValueError("not a unique training pair")
        ids.add(parental_id)
        by_stratum[stratum].append(parental_id)
    out = {}
    for stratum, group in by_stratum.items():
        if len(group) % 2:
            raise ValueError("pre-freeze an even number of parent draws per stratum")
        order = sorted(group, key=lambda p: (digest([seed, epoch // 2, stratum, p]), p))
        for i, p in enumerate(order):
            out[p] = bool((i % 2) ^ (epoch % 2))
    if not out:
        raise ValueError("empty train")
    return out


def check_group_manifest(groups):
    """Counts attested units, not rows. Cannot authenticate provenance or independence."""
    roots, unit_ids = {}, {}
    for g in groups:
        split, uid, root, declared = g["split"], g["unit"], g["root"], g["truth"]
        if split not in FLOW or not uid or not root:
            raise ValueError("missing group key")
        for table, key in ((roots, root), (unit_ids, uid)):
            if key in table:
                raise ValueError("same dependence root or unit listed more than once")
            table[key] = split
        if split == "confirm" and (type(declared) is not bool or not declared):
            raise ValueError("no independently attested truth")
    return sum(x == "confirm" for x in roots.values())


def gate0(hard):
    return (
        set(hard) == HARD_KEYS
        and all(hard[k] is True for k in P0)
        and all(type(hard[k]) is int and hard[k] == 0 for k in HARD_KEYS - P0)
    )


def signature_ready(m):
    return isinstance(m, str) and len(m) == 64 and all(c in "0123456789abcdef" for c in m)


def design_seal(gates, delta, synthetic, real, loss_upper="1"):
    """Content digest to record externally before confirmatory access."""
    keys = (
        "reserve",
        "alternatives_frozen",
        "n_mc",
        "joint_power_lower",
        "groups",
        "design_id",
        "support_certificate",
    )
    return digest(
        dict(
            gates=sorted(allocation(gates)),
            delta=str(F(delta)),
            loss_upper=str(F(loss_upper)),
            tracks=[{k: track[k] for k in keys} for track in (synthetic, real)],
        )
    )


def evaluate_prereg_plan(
    *, gates, delta, synthetic, real, hard, manifest_digest, prior_budget_cu, loss_upper="1"
):
    """Eligibility checks only. No phase admission, claiming, payment or execution."""
    a = allocation(gates)
    d, u = F(delta), F(loss_upper)
    if not 0 < d < u <= 1:
        return "STOP_DESIGN", None
    need = minimum_zero(d / u, next(iter(a.values())))
    if not signature_ready(manifest_digest) or not gate0(hard):
        return "STOP_PROTOCOL", need
    try:
        if manifest_digest != design_seal(gates, delta, synthetic, real, loss_upper):
            return "STOP_SEAL_MISMATCH", need
        if u < 1 and not all(signature_ready(p["support_certificate"]) for p in (synthetic, real)):
            return "STOP_SCOPE_UNCERTIFIED", need
        past, s, r = map(F, (prior_budget_cu, synthetic["reserve"], real["reserve"]))
        if min(past, s, r) < 0 or past + s + r > 120 or s == 0 or r == 0:
            return "STOP_BUDGET", need
        if not all(
            p["alternatives_frozen"] is True
            and type(p["n_mc"]) is int
            and p["n_mc"] >= 2000
            and 0 <= F(p["joint_power_lower"]) <= 1
            for p in (synthetic, real)
        ):
            return "STOP_DESIGN", need
        ns = check_group_manifest(synthetic["groups"])
        nr = check_group_manifest(real["groups"])
        check_group_manifest(synthetic["groups"] + real["groups"])
    except (ValueError, KeyError, TypeError, ZeroDivisionError):
        return "STOP_DESIGN", need
    # A signed reviewer outside this tool must substantiate the statements.
    if ns < need or F(synthetic["joint_power_lower"]) <= F(4, 5):
        return "STOP_SYNTHETIC_UNDERPOWERED", need
    if synthetic["confirmatory_pass"] is not True:
        return "SYNTHETIC_ELIGIBLE_FOR_SEPARATE_APPROVAL", need
    if (
        nr < need
        or F(real["joint_power_lower"]) <= F(4, 5)
        or real.get("cross_campaign_truth_attested") is not True
    ):
        return "SYNTH_REPLICATED_ONLY", need
    return "REAL_ELIGIBLE_FOR_SEPARATE_APPROVAL", need


def apply_role_permutation(coords, y, swap, endpoint):
    """Acts on public reader rows and repository targets, never on packet bytes.

    Tensor targets: [...,1] BCE or [...,2] cosine/sine. Scalar phase tensors
    are angles. A scalar Python int +/-1 (polarity) is negated; use floats
    or a tensor for BCE. A single swap bit can broadcast across a batch.
    """
    import torch

    if endpoint not in ("amplitude_ordering", "continuous_c5_phase"):
        raise ValueError("not a two-role task")
    if coords.ndim < 2 or coords.size(-1) not in (16, 17):
        raise ValueError("coordinate width")
    flag = torch.as_tensor(swap, device=coords.device)
    batch = coords.shape[:-2]
    if flag.dtype != torch.bool or (flag.ndim and flag.shape != batch):
        raise ValueError("one boolean per observation")
    flag = flag.expand(batch)
    c = coords.clone()
    q = c[..., 10:14]
    # Only raw rows beyond the page can be invalid in an active request.
    # Non-raw spectral rows are valid even for a partially padded region.
    valid = ~((coords[..., 0] == 1) & (coords[..., 7] == 0))
    q.copy_(torch.where((flag[..., None] & valid)[..., None], q.roll(2, -1), q))
    amp = endpoint == "amplitude_ordering"
    if not torch.is_tensor(y):
        if flag.numel() != 1:
            raise ValueError("scalar labels require a single observation")
        flip = 1.0 - y if amp and type(y) != int else -y
        return c, flip if bool(flag) else y
    if y.shape == batch:
        rev = 1 - y if amp else -y
    elif y.shape == batch + (1,):
        rev = 1 - y if amp else -y
        flag = flag[..., None]
    elif not amp and y.shape == batch + (2,):
        rev = torch.stack((y[..., 0], -y[..., 1]), -1)
        flag = flag[..., None]
    else:
        raise ValueError("target shape")
    return c, torch.where(flag.to(y.device), rev, y)


def audit_real_rf_corpus_readiness():
    """Registry inspection only. Membership is not evidence of physical independence."""
    from . import public_datasets as p
    from pathlib import Path

    catalog = dict(p.CAMRAS_OVERPASS_CATALOG)
    test = p.get_camras_confirmatory_test_clusters()
    assets = p.get_camras_confirmatory_test_assets()
    train = p.get_clean_camras_train_assets()

    def utc(k):
        return catalog[k.split("_")[-1]]

    blocked = (
        set(test)
        | p.CAMRAS_HISTORICALLY_EXPOSED_UTC_CLUSTERS
        | p.CAMRAS_HISTORICAL_TEST_CONFLICT_UTC_CLUSTERS
    )
    clean = {utc(k) for k in train}
    assert len(clean) == len(train) and clean.isdisjoint(blocked)
    assert {utc(k) for k in assets} == set(test) and all(
        p.assign_public_asset_split(k) == "test" for k in assets
    )
    cttc = {k: p.assign_public_asset_split(k) for k, *_ in p.CTTC_RUN_CATALOG}
    runs = [k for k, split in cttc.items() if split == "train"]
    assert all(
        p.PUBLIC_RF_ASSETS[k].modality == "iq" and p.assign_public_asset_split(k) == "train"
        for k in (*train, *runs)
    )
    config = Path(__file__).parent / "configs" / "phase2_ssl_screen.json"
    cfg = json.loads(config.read_text("utf8"))["data"]
    return dict(
        track1=dict(
            status="STOP_SYNTHETIC_UNDERPOWERED",
            fresh_generators_opened=False,
            scope="untouched independent Fresh1 and Fresh2; no claim from diagnostic pairs",
            delta=list(map(float, DELTA)),
            bonferroni_zero=[first_n(1 - d, 84) for d in DELTA],
            iut_zero=[first_n(1 - d, 1) for d in DELTA],
            regular_sufficient_not_minimal={"bonferroni": [608, 336], "iut": [260, 149]},
            at_most_80_power_impossible=all(F(1, 20) / (1 - d) ** 80 < F(4, 5) for d in DELTA),
        ),
        track2=dict(
            status="REAL_NOT_ADMITTED",
            ceiling_after_synthetic_confirmation="SYNTH_REPLICATED_ONLY",
            evidence="registry only; no raw downloads, no independent calibrated dual-burst RX amplitude/phase truth",
            confirmed_truth_groups=0,
            camras=p.get_camras_utc_cluster_audit(),
            cttc=dict(
                runs=len(cttc),
                splits=cttc,
                setting="static indoor; cells are not independent campaigns",
                catalog_signal_conditions=sorted({k.rsplit("_", 1)[1] for k in cttc}),
            ),
            loradar=dict(
                archive_parts=len(p.LORADAR_PART_CATALOG),
                nominal_sessions=len(p.LORADAR_SESSION_IDS),
                cross_part_physical_membership_verified=False,
            ),
        ),
        ssl=dict(
            usage="unlabeled only; candidates, not observed exposures",
            camras_train_count=len(train),
            cttc_train_assets=runs,
            cttc_train_count=len(runs),
            camras_train_assets=list(train),
            intersect_blocked_utc=len(clean & blocked),
            synthetic=cfg["synthetic_mix_ratio"],
            real=cfg["real_rf_mix_ratio"],
            policy=cfg["real_rf_policy"],
        ),
    )
