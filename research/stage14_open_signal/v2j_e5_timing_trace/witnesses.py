"""Synthetic counterexamples on the published scoring constraints. Never a history export."""
import json
import math
import struct
import sys
from pathlib import Path
from types import ModuleType

sys.path.insert(0, str(Path(__file__).resolve().parent))
import timing_trace as e

N = e.N


def d4_module():
    path = e.ROOT / "v2j_d1_d5_public/D4/d4_equivalence.py"
    m = ModuleType("d4")
    raw = e.pinned(path, "964ff16c0a121337f56b41ae4fdd77def11e14e7dfec0477ec46f056af639a69")
    exec(compile(raw, "d4_equivalence.py", "exec"), vars(m))
    return m


def sentinel(d4, split, q, upper):
    record = next(row for row in d4.CELLS if row[:2] == (split, q))
    t, y = d4.make(record, "clip" if upper else "pull")
    if (split, q) == ("P", "bf16"):
        # The original D4 arrays predate #03's disclosure of two changed pair verdicts.
        # Swap *errors* across two synthetic pairs, preserving the shared target table.
        old = y[:]
        for i in (430, 430+N):
            for u, v in ((i, i+22), (i+22, i)):
                y[u] = tuple((a-b)/e.PAGE+c for a, b, c in zip(t[u], t[v], old[v], strict=True))
    return t, y


def pass_set(n, split, w):
    # Satisfy both published overlaps with #01, keeping the two P swap sites out.
    if n in (2, 4):
        if split == "P":
            common = 422 if n == 2 else 382
            outside = [i for i in range(432, N) if i != 452][:w-common]
            return set(range(common)).union(outside)
        common = w-53 if n == 2 else 342
        return set(range(common)).union(range(424, 424+w-common))
    return set(range(w))


def assign(n, split, ref, t, upper):
    """Integer allocation with four dyadic corrections; no parameter search or fitting."""
    passed = pass_set(n, split, ref["W"])
    fail = sorted(set(range(N)) - passed)
    bad = set(fail)
    pos = []
    h, c = {}, {}
    if (n, split) == (4, "H"):
        shared = [i for i in fail if i >= 424]
        bad.update(N+i for i in shared[:19])
        # Spread the 17 width-only members over 17 lost pairs, or pack them
        # into 9 shared pairs. All remaining failed members are joint-only.
        wide = (shared[:9]+[N+i for i in shared[:8]]) if upper else fail[:17]
        for i in bad:
            h[i], c[i] = (-140, 0) if i in wide else (-100, 40)
    elif (n, split) == (5, "H"):
        if upper:
            bad.update(N+i for i in fail)
            pos = sorted(bad) + [i+s for s in (0, N) for i in range(2, 12)]
        else:
            pos = list(range(2, 34))
            pos.remove(4)
            pos.remove(6)
        for i in bad:
            c[i] = 130 if upper else 0
            if not upper:
                h[i] = -140
    else:
        for i in bad:
            h[i], c[i] = (-140, 0) if upper else (-100, 40)
    if split == "P":
        pos = [i for i in range(2, 104) if i not in (4, 6)]

    def spread(table, indices, total):
        base, extra = divmod(math.floor(total), len(indices))
        for k, i in enumerate(indices):
            table[i] = base + int(k < extra)

    # Exact binary fractions at the displayed precision; all scaled sums are small.
    C = ref[e.C]*2*N
    positive, negative = (ref[e.A]+ref[e.S])*N, (ref[e.A]-ref[e.S])*N
    if pos:
        spread(h, pos, positive)
    negative_rows = [i for i in range(2*N) if i not in h]
    spread(h, negative_rows, math.floor(negative)+sum(min(0, v) for v in h.values()))
    for i in negative_rows:
        h[i] = -h[i]
    spread(c, [i for i in range(2*N) if i not in c], C-sum(c.values()))
    c[6] = -c[6]
    dn, dp = negative % 1, positive % 1
    delta = (C % 1 - dn + dp)/2
    for i, change in ((0, dn), (2, -dp), (4, delta), (6, -delta)):
        c[i] += change
        h[i] -= change
    return [((l+c[i]-h[i])/e.PAGE, (r+c[i]+h[i])/e.PAGE) for i, (l, r) in enumerate(t)]


def reflect(t, y):
    # c -> -c, h unchanged. Keep the original if either reflected value is off-grid.
    result = []
    for (l, r), (a, b) in zip(t, y, strict=True):
        z = ((l+r)/e.PAGE-b, (l+r)/e.PAGE-a)
        result.append(z if struct.unpack(">ff", struct.pack(">ff", *z)) == z else (a, b))
    return result


def packet(refs, upper):
    d4 = d4_module()
    targets, cells = {}, []
    for ref in refs:
        seed, split = ref["seed"], ref["split"]
        n = e.SEEDS.index(seed)+1
        y = {}
        for q in e.PREC:
            if n == 1:
                t, pred = sentinel(d4, split, q, upper)
                e.require(t == targets.setdefault(split, t), "inconsistent synthetic targets")
            else:
                t = targets[split]
                pred = assign(n, split, ref[q], t, upper)
            y[q] = reflect(t, pred) if upper else pred
        rows = [dict(index=i, target=list(v), **{q: list(y[q][i]) for q in e.PREC})
                for i, v in enumerate(t)]
        cells.append(dict(seed=seed, split=split, source_receipt_sha256=None, rows=rows))
    return dict(schema="v2j_e5_timing_full116_v1", provenance="synthetic",
                scale="targets_samples_outputs_page8192", cells=cells)


def verify():
    d, p = e.reviewers()
    docs, digests = e.sources()
    refs = e.public(docs, digests)["cells"]
    worlds = {}
    for upper in (False, True):
        data = packet(refs, upper)
        result = e.replay(data, d, p, docs, digests, compare_synthetic=True)
        e.require(not result["missing_cells"], "missing synthetic cells")
        for row, ref in zip(result["cells"], refs, strict=True):
            for q in e.PREC:
                x = row[q]
                e.require(all(x[k] == ref[q][k] for k in (e.C, e.A, e.S)), "not exact")
                e.require(x["mean_signed_center_samples"] * (-1 if upper else 1) > 0, "center sign")
        outcomes = {}
        for q in e.PREC:
            a, b, c = [result["cells"][k][q] for k in (1, 7, 9)]
            e.require(b["all_failures_joint_pairs"] == [130, 138][upper]
                      and b["all_joint_among_arm01_pass_arm04_fail"] == [65, 82][upper]
                      and c["both_narrow_passed_pairs"] == [477, 497][upper], "boundary")
            outcomes[q] = dict(sentinel_H_joint_members=a["failed_instance_counts"][e.J],
                               sentinel_H_signed_center=a["mean_signed_center_samples"],
                               arm04_H_only_joint_failed_pairs=b["all_failures_joint_pairs"],
                               arm04_H_only_joint_among_lost=b["all_joint_among_arm01_pass_arm04_fail"],
                               arm05_H_both_narrow_success_pairs=c["both_narrow_passed_pairs"])
        worlds["upper" if upper else "lower"] = outcomes
    return dict(scope="SYNTHETIC_NONIDENTIFIABILITY_NOT_HISTORICAL_ROWS",
                per_world_precision_cells=20, per_world_exact_moments=60, worlds=worlds)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, allow_nan=False))

