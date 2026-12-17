#!/usr/bin/env python3
"""Exact finite calibration search. No floating point or third-party packages."""
import argparse
import json
from functools import cache
from itertools import combinations
from pathlib import Path


def paths(span, left, right):
    """All nonnegative 1-Lipschitz integer paths with the specified two endpoints."""
    def extend(prefix):
        steps_left = span + 1 - len(prefix)
        if steps_left == 0:
            yield prefix
            return
        last = prefix[-1]
        low = max(0, last - 1, right - (steps_left - 1))
        high = min(last + 1, right + (steps_left - 1))
        for value in range(low, high + 1):
            yield from extend(prefix + (value,))

    return list(extend((left,)))


def energy(path):
    return sum(value * value for value in path)


class Search:
    """Subsets of worlds are integer bit masks; each query reads one interior site."""
    def __init__(self, worlds, threshold):
        self.worlds = worlds
        self.n = len(worlds[0]) - 2
        self.full = (1 << len(worlds)) - 1
        self.below = sum(1 << j for j, world in enumerate(worlds)
                         if energy(world) < threshold)
        self.partitions = []
        for site in range(1, self.n + 1):
            masks = {}
            for j, world in enumerate(worlds):
                value = world[site]
                masks[value] = masks.get(value, 0) | (1 << j)
            self.partitions.append(dict(sorted(masks.items())))

    def settled(self, state):
        return not (state & self.below) or not (state & ~self.below)

    def adaptive(self, report_rule=False):
        @cache
        def optimum(state):
            if self.settled(state):
                return 0, None
            options = []
            for site, partition in enumerate(self.partitions):
                branches = [state & mask for mask in partition.values() if state & mask]
                if len(branches) > 1:
                    options.append((1 + max(optimum(b)[0] for b in branches), site))
            return min(options)

        def rule(state):
            depth, site = optimum(state)
            if depth == 0:
                return {"below_threshold": bool(state & self.below)}
            return {"site": site + 1, "replies": {
                str(value): rule(state & mask) for value, mask in self.partitions[site].items()
                if state & mask}}

        depth = optimum(self.full)[0]
        details = None
        if report_rule:
            details = {
                "policy": rule(self.full),
                "residual_depths_by_first_read": [{
                    str(v): optimum(mask)[0] for v, mask in part.items()}
                    for part in self.partitions],
            }
        optimum.cache_clear()
        return depth, details

    def fixed(self):
        for size in range(self.n + 1):
            for sites in combinations(range(self.n), size):
                buckets = [self.full]
                for site in sites:
                    buckets = [bucket & mask for bucket in buckets
                               for mask in self.partitions[site].values() if bucket & mask]
                if all(self.settled(bucket) for bucket in buckets):
                    return [i + 1 for i in sites]
        raise AssertionError("Reading every interior position must identify the label")

    def costs(self):
        depth, _ = self.adaptive()
        return [depth, len(self.fixed())]


def threshold_table(span, left, right):
    worlds = paths(span, left, right)
    levels = sorted({energy(world) for world in worlds})
    rows = []
    # T <= levels[0] and T > levels[-1] both cost zero. The remaining
    # integer thresholds split into windows with identical labels throughout.
    for low, high in zip(levels, levels[1:]):
        rows.append({"T_min": low + 1, "T_max": high,
                     "costs": Search(worlds, low + 1).costs()})
    return {"H": span, "endpoints": [left, right], "worlds": len(worlds),
            "energies": levels, "nonconstant_thresholds": rows}


def gap_witness(span, left, right):
    threshold = 7
    worlds = paths(span, left, right)
    search = Search(worlds, threshold)
    depth, details = search.adaptive(report_rule=True)
    fixed = search.fixed()
    pairs = []
    for i in range(1, span):
        # A same-label tie is insufficient. Require a pair differing only at i
        # which lies on opposite sides of the strict threshold.
        a, b = next((a, b) for a in worlds for b in worlds
                    if energy(a) < threshold <= energy(b)
                    and a[:i] + a[i + 1:] == b[:i] + b[i + 1:])
        pairs.append({"site": i, "below": list(a), "at_or_above": list(b),
                      "energies": [energy(a), energy(b)]})

    def predict(world):
        node = details["policy"]
        while "site" in node:
            node = node["replies"][str(world[node["site"]])]
        return node["below_threshold"]

    assert all(predict(w) == (energy(w) < threshold) for w in worlds)
    assert [depth, len(fixed)] == [span - 2, span - 1]
    return {"H": span, "endpoints": [left, right], "T": threshold,
            "worlds": len(worlds), "costs": [depth, len(fixed)],
            "fixed_sites": fixed, "pivotal_pairs": pairs, **details}


def locked_threshold_table():
    rows = []
    for span in range(1, 12):
        for left, right in [(0, 0), (0, 1), (1, 1)]:
            # (1,0) is the reflection of (0,1). A squared endpoint at least
            # four rules out E<4 before reading any unknown interior site.
            worlds = paths(span, left, right)
            costs = Search(worlds, 4).costs()
            n = span - 1
            remaining = 4 - left - right
            if n >= remaining:
                predicted = n
            else:
                predicted = int(n == remaining - 1)
            assert costs == [predicted, predicted], (span, left, right, costs)
            rows.append({"H": span, "endpoints": [left, right],
                         "worlds": len(worlds), "costs": costs})
    return rows


def bounded_noise_panel():
    """Independent minimax recursion with overlapping response sets and no-op branches."""
    candidates = paths(4, 0, 1)
    yes = frozenset(i for i, w in enumerate(candidates) if energy(w) < 7)
    full = frozenset(range(len(candidates)))
    result = []
    for spacing in range(1, 6):
        for error in range(4):
            outcomes = []
            for site in (1, 2, 3):
                groups = []
                for y in range(2*spacing + error + 1):
                    group = frozenset(i for i, w in enumerate(candidates)
                                      if abs(spacing*w[site]-y) <= error)
                    if group:
                        groups.append(group)
                outcomes.append(groups)

            def uniform(state):
                return state <= yes or state.isdisjoint(yes)

            @cache
            def depth(state):
                if uniform(state):
                    return 0
                options = []
                for groups in outcomes:
                    successors = {state & group for group in groups} - {frozenset()}
                    if state in successors:
                        continue
                    costs = [depth(part) for part in successors]
                    if all(cost is not None for cost in costs):
                        options.append(1 + max(costs))
                return min(options, default=None)

            def plan(sites):
                pending = {full}
                for site in sites:
                    pending = {part & group for part in pending for group in outcomes[site]
                               if part & group}
                return all(uniform(part) for part in pending)

            fixed_cost = next((k for k in range(4)
                               if any(plan(sites) for sites in combinations(range(3), k))), None)
            actual = [depth(full), fixed_cost]
            expected = [2, 3] if 2*error < spacing else [None, None]
            if actual != expected:
                raise AssertionError((spacing, error, actual))
            result.append({"q_spacing": spacing, "p_error": error, "costs": actual})
    return result


def compare(span, left, right, threshold):
    if min(span, left, right, threshold) < 0 or abs(left-right) > span:
        raise ValueError("Require H,a,b,T>=0 and |a-b|<=H.")
    if span == 0:
        return {"H": 0, "endpoints": [left, right], "T": threshold, "worlds": 1,
                "costs": [0, 0], "fixed_sites": [], "policy": {"below_threshold": left**2 < threshold},
                "residual_depths_by_first_read": []}
    worlds = paths(span, left, right)
    search = Search(worlds, threshold)
    depth, details = search.adaptive(report_rule=True)
    fixed = search.fixed()
    return {"H": span, "endpoints": [left, right], "T": threshold,
            "worlds": len(worlds), "costs": [depth, len(fixed)],
            "fixed_sites": fixed, **details}


def reproduce():
    rows = [threshold_table(h, 0, 0) for h in range(1, 6)]
    assert all(t["costs"][0] == t["costs"][1]
               for row in rows[:4] for t in row["nonconstant_thresholds"])
    forty = compare(5, 2, 4, 40)
    assert forty["costs"] == [2, 3] and forty["worlds"] == 30
    return {
        "same_record_at_40": forty, "bounded_noise": bounded_noise_panel(),
        "cost_order": ["adaptive", "fixed"],
        "zero_endpoints_all_thresholds": rows,
        "unequal_endpoints_example_all_thresholds": threshold_table(4, 0, 1),
        "separations": [gap_witness(4, 0, 1), gap_witness(5, 0, 0)],
        "T4_full_world_search": locked_threshold_table(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--output", type=Path, help="write newly computed JSON")
    modes.add_argument("--check", nargs="?", type=Path,
                       const=Path(__file__).with_name("verification.json"),
                       help="recompute and compare with a JSON file (default: verification.json)")
    modes.add_argument("--solve", type=int, nargs=4, metavar=("H", "A", "B", "T"),
                       help="solve a feasible noiseless instance and print one optimal policy")
    args = parser.parse_args()
    if args.solve is not None:
        try:
            print(json.dumps(compare(*args.solve), indent=2))
        except ValueError as exc:
            parser.error(str(exc))
        return
    result = reproduce()
    if args.check is not None:
        if result != json.loads(args.check.read_text()):
            raise SystemExit("FAIL: computed results differ from " + str(args.check))
        print("PASS: exact policies, fixed sets, pivotal witnesses at thresholds 4/7/40, and 20 bounded-noise cases")
        return
    data = json.dumps(result, indent=2) + "\n"
    if args.output is None:
        print(data, end="")
    else:
        args.output.write_text(data)


if __name__ == "__main__":
    main()
