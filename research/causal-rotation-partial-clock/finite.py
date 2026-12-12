#!/usr/bin/env python3
"""Decision solver A: grow actual deterministic rows on a prefix trie."""
import json


def plant(w, T, num, den):
    # Scale X_t by den*5^(t-1). The denominator of Z includes T.
    x = y = 0
    for t in range(T):
        bit = (w >> (T-1-t)) & 1
        x, y = 3*x - 4*y + num*bit*5**t, 4*x + 3*y
    return x, y


class Instance:
    def __init__(self, T, num, den, words):
        self.T = T
        self.words = tuple(words)
        self.points = [plant(w, T, num, den) for w in words]
        self.scale = T * den * 5**(T-1)
        # Bits 0 and 1 are the allowable probes for question x.
        # Bits 2 and 3 are the allowable probes for question y.
        self.good = [[sum(1 << (2*q+a) for q in (0, 1) for a in (0, 1)
                           if T*(x[a]-y[a])**2 > 4*self.scale**2 or
                           T**3*(x[q]-y[q])**2 <= 4*self.scale**2)
                      for y in self.points] for x in self.points]
        self.visits = []
        for t in range(1, T+1):
            groups = {}
            for k, w in enumerate(self.words):
                prefix, suffix = divmod(w, 2**(T-t))
                groups.setdefault(prefix, []).append((suffix, k))
            self.visits.extend((t, node, values)
                               for node, values in sorted(groups.items()))

    @staticmethod
    def possible(mask):
        return bool(mask & 3) and bool(mask & 12)

    def mask(self, points):
        out = 15
        for x in points:
            for y in points:
                out &= self.good[x][y]
        return out

    def audit(self, rows):
        T, p = self.T, len(rows)
        assert rows and len(rows[0]) % 2 == 0
        width = len(rows[0])//2
        assert all(len(row) == 2*width and all(0 <= k < width for k in row)
                   for row in rows)
        cuts = [set() for _ in range(T+1)]
        classes = {}
        for k, w in enumerate(self.words):
            label = 0
            cuts[0].add(label)
            for i in range(T):
                bit = w >> (T-1-i) & 1
                label = rows[i % p][2*label+bit]
                cuts[i+1].add(label)
            classes.setdefault(label, []).append(k)
        masks = {k: self.mask(v) for k, v in classes.items()}
        if not all(self.possible(m) for m in masks.values()):
            return None
        return {"rows": rows,
                "union": len(set.union(*cuts)),
                "cuts": [len(c) for c in cuts],
                "probe_masks": [masks.get(k) for k in range(width)],
                "classes": [[self.words[j] for j in classes.get(k, [])]
                            for k in range(width)] if T == 14 else None}

    def decide(self, W, p):
        # Try simple XOR witnesses on larger promise periods first.
        # Failed XOR search never substitutes for a negative decision.
        if self.T == 14 and p >= 4 and W == 2:
            for mask in range(1 << p):
                rows = [(0, 1, 1, 0) if mask >> j & 1 else (0, 0, 1, 1)
                        for j in range(p)]
                hit = self.audit(rows)
                if hit:
                    return hit, {"xor_witness": mask}

        table = [[None]*(2*W) for _ in range(p)]
        cells = {}  # time, name, common remaining input -> (words, probe mask)
        cut = {(0, 0): 0}
        count = {"trie_calls": 0, "incompatible": 0, "complete": 0}

        def search(i, used):
            count["trie_calls"] += 1
            if i == len(self.visits):
                count["complete"] += 1
                result = self.audit([[z if z is not None else 0 for z in row]
                                     for row in table])
                assert result
                return result
            t, node, values = self.visits[i]
            old = cut[(t-1, node//2)]
            r = (t-1) % p  # row index 0 carries the label 1 mod p
            pos = 2*old + node % 2
            saved = table[r][pos]
            choices = [saved] if saved is not None else range(min(used+1, W))
            for z in choices:
                table[r][pos] = cut[(t, node)] = z
                undo = []
                for suffix, k in values:
                    key = (t, z, suffix)
                    previous = cells.get(key, ((), 15))
                    members, valid = previous
                    for m in members:
                        valid &= self.good[m][k]
                    if not self.possible(valid):
                        count["incompatible"] += 1
                        break
                    undo.append((key, previous))
                    cells[key] = (members+(k,), valid)
                else:
                    hit = search(i+1, max(used, z+1))
                    if hit:
                        return hit
                for key, previous in undo:
                    cells[key] = previous
                table[r][pos] = saved
            return None
        answer = search(0, 1)
        return answer, count

    def solve(self):
        results = {}
        for p in range(1, self.T+1):
            checks = []
            for width in range(1, 5):
                hit, count = self.decide(width, p)
                checks.append(count)
                if hit:
                    assert width == hit["union"]
                    results[p] = dict(hit, attempts=checks)
                    break
            else:
                raise AssertionError("increase search range")
        return results


def main():
    small = Instance(6, 131, 500, range(64))
    promised = Instance(14, 1, 1, [7996, 8675, 127, 236, 288])
    lag = Instance(6, 5, 6, [0,4,32,36])
    a, b, c = small.solve(), promised.solve(), lag.solve()
    wa, wb = ([c["union"] for c in data.values()] for data in (a, b))
    wc = [v["union"] for v in c.values()]
    assert wc == [3, 2, 3, 2, 2, 2]
    assert wa == [4, 3, 3, 3, 2, 2]
    assert wb == [3, 2, 3]+[2]*11
    print(json.dumps({
        "algorithm": "canonical physical names, common-suffix cell pruning",
        "rows": "chronological tags 1 mod p through 0, outputs ordered by (name,bit)",
        "T6": {"widths": wa, "periods": a, "scale": small.scale},
        "T6_lag": {"widths": wc, "periods": c, "scale": lag.scale,
                   "numerators": lag.points, "pair_masks": lag.good},
        "T14": {"widths": wb, "periods": b, "scale": promised.scale,
                "numerators": promised.points, "pair_masks": promised.good}},
        indent=2))


if __name__ == "__main__":
    main()
