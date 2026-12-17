"""V2-H2 design only. No waveform imports, sampling, label access or release authority."""
from __future__ import annotations

import ast
import copy
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import random

from .phase2_v2g_prereg import Q, QC, exact_cdf, first_n

PIN = "43b7e57dd747d8151c924dd4fa50f43485161e7d"
REGISTRY_SHA256 = "dee113f41535e905532ecbeb6ee3304576d7be22332c3af42cc2bd396846ca94"
DESIGN_SEAL = "2265c2a8b6922e2ecd7d5e914f2b753efd8f35db747011e9be6c2344e660de9e"
ROOT = Path(__file__).resolve().parent
SPECS = ("atomic_suite", "phase1_legibility_probe", "phase1_option_a_probe", "phase2_eval", "phase2_ssl_data")
FRESH_NAMESPACES = {
    "phase2_fresh1": dict(seed_base=3141000, pg_prefix="syn_v2h_fresh1", pid_prefix="v2h_fresh1_pair",
                          fs_pool=(67000, 268000, 1060000, 3760000),
                          fc_pool=(138100000, 412700000, 872100000, 2401300000)),
    "phase2_fresh2": dict(seed_base=3241000, pg_prefix="syn_v2h_fresh2", pid_prefix="v2h_fresh2_pair",
                          fs_pool=(69000, 273000, 1080000, 3790000),
                          fc_pool=(139300000, 413900000, 873300000, 2403700000)),
}
TRIALS = 4096


def _need(ok):
    if not ok:
        raise ValueError("manifest violation")


def digest(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")).hexdigest()


def _parse(name):
    env = {}

    def literal(node):
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.Dict):
            keys = list(map(literal, node.keys))
            _need(len(set(keys)) == len(keys))
            return dict(zip(keys, map(literal, node.values)))
        return ast.literal_eval(node)

    source = (ROOT / (name + ".py")).read_text("utf8")
    for node in ast.parse(source).body:
        if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
            key = node.target.id
            if key.endswith(("_SEED_BASE", "_FS_POOL", "_FC_POOL", "_NAMESPACES")):
                _need(key not in env)
                env[key] = literal(node.value)
    registry, = (v for k, v in env.items() if k.endswith("_NAMESPACES"))
    return registry


def _parts(n):
    return (
        {n[k] for k in ("seed_base", "m3b_seed_base") if k in n},
        {n[k] for k in ("pg_prefix", "m3b_pg_prefix") if k in n},
        {n["pid_prefix"]}, set(n["fs_pool"]), set(n["fc_pool"]),
    )


def seal(fresh=None):
    regs = [_parse(spec) for spec in SPECS]
    _need(list(map(len, regs)) == [8, 2, 4, 4, 3])
    old = {k: v for reg in regs for k, v in reg.items()}
    _need(len(old) == 21 and digest(old) == REGISTRY_SHA256)
    taken = [set.union(*sets) for sets in zip(*map(_parts, old.values()))]
    counts = list(map(len, taken))
    _need(counts == [23, 23, 21, 92, 92])
    fr = copy.deepcopy(FRESH_NAMESPACES if fresh is None else fresh)
    _need(set(old).isdisjoint(fr) and sorted(fr) == ["phase2_fresh1", "phase2_fresh2"])
    for i, key in enumerate(sorted(fr), 1):
        n = fr[key]
        _need(set(n) == {"seed_base", "pg_prefix", "pid_prefix", "fs_pool", "fc_pool"})
        _need(type(n["seed_base"]) is int and n["seed_base"] == 3041000 + i * 100000)
        for k in ("fs_pool", "fc_pool"):
            _need(len(n[k]) == 4 and all(type(v) is int and v > 0 for v in n[k]))
        parts = _parts(n)
        _need(list(map(len, parts)) == [1, 1, 1, 4, 4])
        for new, used in zip(parts, taken):
            _need(not new & used)
            used.update(new)
    design = dict(v="V2H2-design-only", pin=PIN, registry=digest(old), fresh=fr, M=12, G=445,
                  delta=[1, 50], trials=TRIALS, bet=[1, 1], pairs_per_group=100,
                  seed_rule="intersection-B/union-L",
                  endpoints=["timing", "signed_freq", "amp+", "amp-", "C5+", "C5-"],
                  status="NOT_ELIGIBLE", selected_arm=None, phase3a_admitted=False, real="REAL_NOT_ADMITTED")
    _need(digest(design) == DESIGN_SEAL)
    return dict(design=design, design_seal=digest(design), registry_sha=digest(old),
                registry_names=sorted(old), unique_counts=counts, static_overlap=0,
                fresh_generators_opened=False, parent_roots_planned=890, gate_pairs_planned=534000,
                execution_sealed=False, blockers=["candidate and seed hashes", "generator and signed frequency specification",
                "parser, labels and tolerances", "parent independence, streams, visible bytes, templates and sources"])


def derive_parent_seed_sequence(fresh, parent, *, version="V2H2-parent-v1"):
    """All eight SHA words, without the legacy 31-bit reduction. No RNG draws."""
    import numpy as np

    _need(fresh in FRESH_NAMESPACES and type(version) is str and version)
    _need((type(parent) is int and parent >= 0) or (type(parent) is str and parent))
    raw = bytes.fromhex(digest([version, fresh, parent]))
    return np.random.SeedSequence(np.frombuffer(raw, dtype=">u4").tolist())


def seed_events(fp, bf):
    """Two seed-level double-correct booleans for one pair; not a net loss."""
    _need(len(fp) == len(bf) == 2 and all(type(x) is bool for x in (*fp, *bf)))
    return all(bf), any(f and not b for f, b in zip(fp, bf))


def _cut(g, m, d):
    lo, hi = -1, g + 1
    abs_limit, loss_limit = 20 * m * 75**g, 20 * m * (100 - d)**g
    while hi - lo > 1:
        k = (hi + lo) // 2
        if 95**(g-k) * 82**k >= abs_limit and 100**(g-k) * 98**k >= loss_limit:
            lo = k
        else:
            hi = k
    return lo


def _simulate(g, m, gates, d, kcut):
    seed = 202612120300 + 1000 * m + d
    z = random.Random(seed).getrandbits

    def hit():
        return z(g) & z(g) & z(g)

    success = 0
    for _ in range(TRIALS):
        worst = 0
        for _ in range(2):
            common = hit()
            for start in range(0, gates // 2, 12):
                block = common | hit()
                for _ in range(min(12, gates // 2 - start)):
                    worst = max(worst, (block | hit()).bit_count())
        success += worst <= kcut
    return seed, success


def cp95(success):
    # Strict upper-tail inequality, ten simultaneous one-sided bounds. Use
    # the lower tail of failures so there is no subtraction close to one.
    lo, hi = 0, 10**6
    while hi - lo > 1:
        j = (lo + hi) // 2
        if exact_cdf(TRIALS, TRIALS - success, F(10**6 - j, 10**6)) < F(1, 200):
            lo = j
        else:
            hi = j
    return lo / 10**6


def power_table():
    rows = []
    for m in (12, 16, 24, 84, 1):
        gates = 84 if m == 1 else m
        for d in (2, 3):
            zero = first_n(F(100 - d, 100), m)
            first = {}
            # kcut is discrete: the bound need not be monotone in G.
            for g in range(zero, 1001):
                k = _cut(g, m, d)
                lower = 1 - gates * (1 - exact_cdf(g, k, Q))
                for level in (85, 90, 95):
                    if lower > F(level, 100):
                        first.setdefault(f"G{level}", g)
                if "G95" in first:
                    break
            else:
                raise ArithmeticError("no G95")
            seed, success = _simulate(g, m, gates, d, k)
            rows.append(dict(family=str(m) if m != 1 else "IUT-84", M=m, gates=gates, delta=d / 100,
                             G_zero=zero, **first, kcut=k, lower_exact=str(lower), joint_lower=float(lower),
                             seed=seed, success=success, cp95_lower=cp95(success)))
    return dict(trials=TRIALS, rows=rows, shock=str(Q), catastrophe_rate=str(QC),
                catastrophe_joint_power={str(g): float((1 - QC)**(2 * g)) for g in (445, 247)},
                scope="Specified alternatives only. IUT-84 permits only the combined claim.")


class StageBudgetFSM:
    """Fail closed. No escalation or automatic reserve transfer, even after success."""
    caps = {"A": 15, "B": 45, "C": 40, "reserve": 20}
    total = 120
    concurrency = 1
    reserve_auto_release = False
    require_meter = require_enforced_stop = True
    unknown_billing = "STOP_PENDING_ZERO"
    formula = "settled + pending_upper + max_rate * (unit_s + stop_s + telemetry_s + rounding_s) / 3600"

    def __init__(self):
        self.status = "NO_SPEND_AUTHORIZED"
        self.active = None
        self.settled = {}

    def ledger(self):
        return dict(status=self.status, currency="CU", total=self.total, caps=dict(self.caps),
                    reserve_auto_release=False, concurrency=1, require_meter=True, require_enforced_stop=True,
                    unknown_billing=self.unknown_billing, formula=self.formula, active=self.active,
                    settled={k: str(v) for k, v in self.settled.items()})

    def stop(self):
        self.status = self.unknown_billing

    @staticmethod
    def reservation(*, settled, pending_upper, max_rate, unit_s, stop_s, telemetry_s, rounding_s):
        a, b, r, u, t, l, q = [F(str(x)) for x in (settled, pending_upper, max_rate, unit_s, stop_s, telemetry_s, rounding_s)]
        if min(a, b, l, q) < 0 or min(r, u, t) <= 0:
            raise ValueError("invalid meter bounds")
        return a + b + r * (u + t + l + q) / 3600

    def authorize(self, stage, cap, *, meter, enforced_stop, balance, bounds, execution_sealed=False, synthetic_pass=False):
        previous = {"A": "NO_SPEND_AUTHORIZED", "B": "A_COMPLETE", "C": "B_COMPLETE"}
        if stage not in previous or self.active or self.status != previous[stage] or cap != self.caps[stage]:
            raise PermissionError("no concurrent, skipped, repeated or reserve stage")
        if (stage != "A" and execution_sealed is not True) or (stage == "C" and synthetic_pass is not True):
            raise PermissionError("missing independent evidence")
        try:
            if meter is not True or enforced_stop is not True:
                raise ValueError("untrusted billing or cutoff")
            needed = self.reservation(**bounds)
            if needed > min(cap, F(str(balance)), self.total - sum(self.settled.values())):
                raise ValueError("insufficient CU headroom")
        except (ValueError, TypeError, ZeroDivisionError, OverflowError):
            self.stop()
            raise
        self.active, self.status = stage, stage + "_AUTHORIZED"
        return needed

    def finish(self, *, zero, billed, passed):
        stage = self.active
        try:
            paid = F(str(billed))
            if (not stage or self.status != stage + "_AUTHORIZED" or zero is not True or passed is not True
                    or not 0 < paid <= self.caps[stage] or paid + sum(self.settled.values()) > self.total):
                raise ValueError("unconfirmed stage end")
        except (ValueError, TypeError, ZeroDivisionError, OverflowError):
            self.stop()
            raise
        self.settled[stage] = paid
        self.active, self.status = None, stage + "_COMPLETE"
