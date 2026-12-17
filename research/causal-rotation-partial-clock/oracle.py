#!/usr/bin/env python3
"""Solver B. Exhaust every table at each claimed infeasible cap.
No imports from the trie solver and no use of its output until cross-check.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json


def powers(word, T, num):
    # Gaussian powers on the reversed bit stream, computed independently.
    a, b, x, y = 1, 0, 0, 0
    for k in range(T):
        if word & (1 << k):
            scale = num * 5**(T-1-k)
            x += a*scale
            y += b*scale
        a, b = 3*a - 4*b, 4*a + 3*b
    return x, y


class Endpoints:
    def __init__(self, T, num, den, words):
        self.T = T
        self.unit = num
        self.D = den * T * 5**(T-1)
        self.points = [powers(w, T, num) for w in words]
        self.streams = [[int(x) for x in format(w, '0%db' % T)] for w in words]
        self.by_time = list(zip(*self.streams))
        self.trie_free = len(words) == 2**T and list(words) == list(range(2**T))
        self.origin = [0]*len(words)

    def one_probe(self, ids, target, probe):
        # Candidate receipt r = v[probe]/D - sigma for each v in the cell.
        # Every nonempty receipt fiber is contained in one checked here.
        for k in ids:
            left = self.points[k][probe]
            obs = [self.points[i][target] for i in ids
                   if self.points[i][probe] <= left and
                   (left-self.points[i][probe])**2*self.T <= 4*self.D**2]
            if self.T**3*(max(obs)-min(obs))**2 > 4*self.D**2:
                return False
        return True

    @lru_cache(maxsize=None)
    def valid(self, ids):
        return all(any(self.one_probe(ids, t, j) for j in (0, 1))
                   for t in (0, 1))

    def partition(self, W, p, tab, track=False):
        assert len(tab) == 2*W*p
        if self.trie_free and not track:
            # Build an entire layer of the literal table in big-endian order.
            v = [0]
            for i in range(self.T):
                base = (i % p)*2*W
                nxt = []
                for x in v:
                    j = base + 2*x
                    nxt.append(tab[j])
                    nxt.append(tab[j+1])
                v = nxt
        else:
            v = self.origin
            reached = {0}
            for i, letters in enumerate(self.by_time):
                base = (i % p)*2*W
                v = [tab[base+2*s+letter] for s, letter in zip(v, letters)]
                reached.update(v)
            if track:
                assert reached == set(range(W))
        cells = [[] for _ in range(W)]
        for i, s in enumerate(v):
            cells[s].append(i)
        return tuple(tuple(x) for x in cells if x)

    def check(self, W, p, table, track=True):
        ids = self.partition(W, p, table, track)
        return all(self.valid(cell) for cell in ids)

    def exhaustive(self, W, p):
        passed = 0
        tight = None
        for table in product(range(W), repeat=2*W*p):
            group = self.partition(W, p, table)
            if all(self.valid(cell) for cell in group):
                passed += 1
            if self.T == 6:
                # Auxiliary record only, independent of the receipt decision.
                size = self.spread(group)
                tight = size if tight is None else min(size, tight)
        return {"all": W**(2*W*p), "feasible": passed, "best_spread_unscaled": tight}

    @lru_cache(maxsize=None)
    def spread(self, group):
        return max(max(xs)-min(xs) for cell in group for xs in
                   zip(*(self.points[j] for j in cell))) // self.unit

    def no_read_triple(self):
        # The two extremes and one central input must all be separated.
        for i, j in ((0, 1), (0, 2), (1, 2)):
            assert self.T**3*(self.points[i][0]-self.points[j][0])**2 > 4*self.D**2
        assert self.one_probe((0, 1), 0, 0)
        assert not self.one_probe((0, 1), 0, 1)
        assert not self.valid((0, 2)) and not self.valid((1, 2))

    def no_read(self, W, p, tab, track=False):
        partition = self.partition(W, p, tuple(map(int, tab)), track)
        return all(self.T**3 * (max(v)-min(v))**2 <= 4*self.D**2
                   for cell in partition for v in zip(*(self.points[k] for k in cell)))

    def verify_rows(self, raw):
        for p, cert in raw.items():
            tab = tuple(x for row in cert["rows"] for x in row)
            assert self.check(cert["union"], int(p), tab)


def main():
    six = Endpoints(6, 131, 500, range(64))
    lag = Endpoints(6, 5, 6, [0, 4, 32, 36])
    long = Endpoints(14, 1, 1, [7996, 8675, 127, 236, 288])
    long.no_read_triple()
    assert all(6*(max(v)-min(v))**2 <= 4*six.D**2 for v in zip(*six.points))
    # Chronological rows. The initial physical name is 0, including in all
    # negative checks. No pruning, reachability exclusions, or normalization.
    upper6 = [
        (4, "01023200"),
        (3, "000001021100"),
        (3, "001200000111110200"),
        (3, "000111001200000000120000"),
        (2, "00110100001100110011"),
        (2, "000001000011001100110011"),
    ]
    upper14 = []
    for p in range(1, 15):
        if p in (1, 3):
            upper14.append((3, "012210"*p))
        else:
            # Try all parity subsets of the available phase tags.
            for code in product(("0011", "0110"), repeat=p):
                tab = ''.join(code)
                if long.check(2, p, tuple(map(int, tab)), track=False):
                    upper14.append((2, tab))
                    break
            else:
                raise AssertionError(p)
    upper_lag = [(3,"121122"*p) if 3 % p == 0 else (2,"0111"+"0011"*(p-1))
                 for p in range(1,7)]
    output = {}
    for name, solver, winners in (("T6", six, upper6), ("T14", long, upper14),
                                   ("T6_lag", lag, upper_lag)):
        info = []
        for p, (width, rows) in enumerate(winners, 1):
            assert solver.check(width, p, tuple(map(int, rows)))
            negative_tests = [solver.exhaustive(n, p) for n in range(1, width)]
            assert all(a["feasible"] == 0 for a in negative_tests)
            info.append({"p": p, "width": width, "rows": rows, "lower": negative_tests})
        output[name] = info
    # The same five-word promise without any receipt.
    no_read3 = sum(long.no_read(3, 1, tab) for tab in product(range(3), repeat=6))
    assert no_read3 == 0
    no_read = [(4, "01021322"), (3, "000111021000"),
               (3, "200200112202102022")]
    for p, (width, rows) in enumerate(no_read, 1):
        assert long.no_read(width, p, rows, track=True)
    output["T14_no_read"] = {"p1_cap3_successes_of_729": no_read3,
                              "width_and_rows_p1_p2_p3": no_read}
    positive = long.exhaustive(2, 2)
    assert positive["feasible"] == 4
    output["T14_per2_all"] = positive
    # Cross-check starts only after both sets of unconditional results.
    data = json.loads(Path("FINITE.json").read_text())
    for name, solver in (("T6", six), ("T14", long), ("T6_lag", lag)):
        assert data[name]["widths"] == [t["width"] for t in output[name]]
        solver.verify_rows(data[name]["periods"])
    assert data["T14"]["numerators"] == [list(z) for z in long.points]
    assert data["T6_lag"]["numerators"] == [list(z) for z in lag.points]
    output["independent_rows_cross_checked"] = 26
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
