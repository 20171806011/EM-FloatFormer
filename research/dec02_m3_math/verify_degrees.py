"""Exact checks of the dyadic selection, degree bound and near four-walk count."""
from collections import Counter
from itertools import product
import json


def check(rows=3, cols=4):
    cells = list(product(range(rows), range(cols)))
    verified = Counter()
    for bits in range(1, 1 << len(cells)):
        edges = {p for k, p in enumerate(cells) if (bits >> k) & 1}
        left = Counter(i for i, j in edges)
        right = Counter(j for i, j in edges)
        groups = {}
        for i, j in edges:
            key = left[i].bit_length(), right[j].bit_length()
            groups.setdefault(key, set()).add((i, j))
        key = min(groups, key=lambda b: (-len(groups[b]), b))
        sub = groups[key]
        e = len(sub)
        I = len({i for i, j in sub})
        J = len({j for i, j in sub})
        K = len(groups)
        assert len(edges) <= K * e
        D = max(max(Counter(i for i, j in sub).values()),
                max(Counter(j for i, j in sub).values()))
        assert D * min(I, J) <= 2 * len(edges)
        R = 0
        for i, j in sub:
            opposite = [(ip, jp) for ip, jp in sub if (i, jp) in sub and (ip, j) in sub]
            R += len(opposite)
            for u in (1, 2):
                near = sum(abs(ip - i) <= u or abs(jp - j) <= u for ip, jp in opposite)
                assert near <= 2 * (2*u+1) * D
                verified["edge_and_width_checks"] += 1
        r2 = sum(sum((i,j) in sub and (ip,j) in sub for j in range(cols)) ** 2
                 for i in range(rows) for ip in range(rows))
        assert R == r2 and e**4 <= (I*J)**2 * R
        verified["nonempty_graphs"] += 1
    return dict(verified)


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
