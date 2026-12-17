"""Integer/Fraction replay for sealed additive/relative-phase transfer."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm

P = list(product(range(4), repeat=2))
S = tuple((x + y) % 4 for x, y in P)
B = tuple((x - y) % 4 for x, y in P)
CHORD2 = (0, 2, 4, 2)


def check_uniform_product_banks():
    slots = [(a, b, tuple(((a >> x) ^ (b >> y)) & 1 for x, y in P))
             for a in range(0, 16, 2) for b in range(0, 16, 2)][1:]
    checked = balanced = density_checks = 0
    imbalance_example = None
    for i, j, k in combinations(range(len(slots)), 3):
        bank = [slots[q] for q in (i, j, k)]
        labels = tuple(a + 2*b + 4*c for a, b, c in zip(*(z[2] for z in bank)))
        cells = [[] for q in range(8)]
        for ix, word in enumerate(labels):
            cells[word].append(ix)
        counts = list(map(len, cells))
        occupied = [n for n in counts if n]
        L = lcm(*occupied)
        pmax = max(occupied)
        pmin = min(occupied)
        cs = [Counter(S[a] for a in c) for c in cells]
        cb = [Counter(B[a] for a in c) for c in cells]
        ds = [max(a, key=lambda s: (a[s], -s)) if a else -1 for a in cs]
        risk_a = 16 - sum(max(x.values(), default=0) for x in cs)
        risk_b = 16 - sum(max(x.values(), default=0) for x in cb)

        raw_s = [0] * 4
        raw_b = [0] * 4
        deploy_s = [0] * 4
        deploy_b = [0] * 4
        q = [0] * 16
        tv = union = 0
        for c in cells:
            if not c:
                continue
            w = L // len(c)
            for u, v in product(c, repeat=2):
                x, y = P[u]
                z, t = P[v]
                u1, v1 = 4*x + t, 4*z + y
                d = labels[u1]
                assert d == labels[v1]
                ds0, db0 = (S[u] - S[v]) % 4, (B[u] - B[v]) % 4
                assert db0 == (S[u1] - S[v1]) % 4
                raw_s[ds0] += 1
                raw_b[db0] += 1
                deploy_s[ds0] += w
                deploy_b[db0] += w
                tv += abs(w - L // counts[d])
                union += w * (ds[d] != S[u1] or ds[d] != S[v1])
                q[u1] += w
        # Q(x,y)/P(x,y) = sum_z pG(z xor F(x)) pF(z xor G(y))/p_z.
        # q's units are 1/(16L), counting pF/pG in quarters.
        FX = [sum(((a >> x) & 1) << t for t, (a, b, _) in enumerate(bank)) for x in range(4)]
        GY = [sum(((b >> y) & 1) << t for t, (a, b, _) in enumerate(bank)) for y in range(4)]
        fc, gc = Counter(FX), Counter(GY)
        for u, (x, y) in enumerate(P):
            raw_formula = sum((L // n)*gc[z ^ FX[x]]*fc[z ^ GY[y]]
                              for z, n in enumerate(counts) if n)
            assert q[u] == raw_formula
            assert q[u]*pmax >= L*counts[labels[u]]
            assert q[u]*pmin <= L*counts[labels[u]]
            density_checks += 1
        assert sum(q) == 16*L
        assert raw_s == raw_b                       # exact p_z squared identity
        assert tv*pmax <= 2*L*(16*pmax - sum(n*n for n in counts))
        assert risk_b*L <= union
        assert (sum(deploy_b[1:]) - sum(deploy_s[1:]))*2 <= tv
        assert 2*risk_b*L <= 4*risk_a*L + tv       # B failure <= 2*A failure + TV
        chord_a = sum(a*b for a, b in zip(deploy_s, CHORD2))
        chord_b = sum(a*b for a, b in zip(deploy_b, CHORD2))
        assert abs(chord_a-chord_b) <= 2*tv        # half-pair-energy Bayes loss
        if pmin == pmax:
            assert q == [L]*16 and tv == 0 and deploy_s == deploy_b
            balanced += 1
        elif chord_a != chord_b and imbalance_example is None:
            imbalance_example = ([a[:2] for a in bank], counts,
                                 Q(chord_a, 32*L), Q(chord_b, 32*L))
        checked += 1
    print(f"Independent uniform QPSK: {checked:,} three-slot banks; {balanced:,} balanced banks; "
          f"{density_checks:,} exact Q/P checks; all pair-dispersion, TV, MAP and chord-risk checks pass")
    print("Independent unbalanced example: slot masks", imbalance_example[0], "cell counts",
          imbalance_example[1], "Bayes chord losses", *map(str, imbalance_example[2:]))


def code(x, y):
    return int(y in (1, 2)) + 2*int(x in (1, 2)) + 4*((x ^ y) & 1)


C = tuple(code(x, y) for x, y in P)
M = tuple((2 if s == 0 else 0) if c < 4 else 1 for c, s in zip(C, S))
H = [0, 0, 0, 0, 3, 1, 1, 3]


def joint_hist(weights, codewords, target):
    hist = defaultdict(Counter)
    for w, c, t in zip(weights, codewords, target):
        hist[c][t] += w
    return dict(hist)


def map_success(hist):
    return sum(max(v.values()) for v in hist.values())


def correlated_mixture():
    for k in range(4):
        assert sum(M[4*k+y] for y in range(4)) == 4
        assert sum(M[4*x+k] for x in range(4)) == 4
    assert all(sum(w for w, d in zip(M, C) if d == c) == C.count(c) == 2 for c in range(8))
    assert joint_hist(M, C, B) == joint_hist([1]*16, C, B)
    assert all(w == 0 or H[c] == s for w, c, s in zip(M,C,S))
    one = Q(0)
    union = Q(0)
    cross = [Q(0)]*16
    for i, j in product(range(16), repeat=2):
        if C[i] != C[j]:
            continue
        x, y = P[i]
        z, t = P[j]
        a, b = 4*x+t, 4*z+y
        w = Q(M[i]*M[j], 32)
        cross[a] += w
        e1, e2 = H[C[a]] != S[a], H[C[b]] != S[b]
        one += w*e1
        union += w*(e1 or e2)
    assert (one, union, sum(cross)) == (Q(1,8), Q(1,4), 1)
    assert sum(q for q, p in zip(cross,M) if p == 0) == one
    eta = Q(1,100)
    for m in range(1,4):
        items = list(product(range(16), repeat=m))
        mass = [eta / 16**m + (1-eta)*Q(prod(M[k] for k in ks), 16**m) for ks in items]
        codewords = [tuple(C[k] for k in ks) for ks in items]
        old = [tuple(S[k] for k in ks) for ks in items]
        late = [tuple(B[k] for k in ks) for ks in items]
        assert sum(mass) == 1 and min(mass) > 0
        a = 1-map_success(joint_hist(mass, codewords, old))
        b = 1-map_success(joint_hist(mass, codewords, late))
        assert (a,b) == (eta*(1-Q(3,4)**m), 1-Q(3,4)**m)
        print(f"Full-support blend eta={eta}, {m} modes: joint S failure={a}, joint B failure={b}")
    print("The correlated one-mode exchange: deployed S failure=0, crossed S failure=1/8, "
          "crossed union=1/4, late B failure=1/4, uncovered cross mass=1/8")


def prod(values):
    result = 1
    for v in values:
        result *= v
    return result


def moddist(x, y, n):
    return min((x-y) % n, (y-x) % n)


def jitter_fixture():
    pairs = list(product(range(4), (-1,1), (0,1), range(4), (-1,1)))
    weights = [Q(1+14*(bad==0), 64*16) for x,j,bad,y,k in pairs]
    labels = [(x&1,y&1,(x>>1)^(y>>1)^bad) for x,j,bad,y,k in pairs]
    aa = [(8*(x+y)+j+k)%32 for x,j,bad,y,k in pairs]
    bb = [(8*(x-y)+j-k)%32 for x,j,bad,y,k in pairs]
    assert sum(weights)==1
    pred_s, pred_b = {}, {}
    for (x,j,bad,y,k),c in zip(pairs,labels):
        if bad==0:
            pred_s[c] = 8*(x+y)%32
            pred_b[c] = 8*(x-y)%32
    h_s, h_b = joint_hist(weights, labels, aa), joint_hist(weights, labels, bb)
    assert {sum(v.values()) for v in h_s.values()} == {Q(1,8)}
    assert {sum(v.values()) for v in h_b.values()} == {Q(1,8)}
    def optimum(hist, t):
        return 1-sum(max(sum(w for z,w in d.items() if moddist(z,p,32)<=t)
                         for p in range(32)) for d in hist.values())
    assert optimum(h_s,2) == optimum(h_b,4) == Q(1,16)
    assert sum(w for w,c,v in zip(weights,labels,aa) if moddist(v,pred_s[c],32)>2) == Q(1,16)
    assert sum(w for w,c,v in zip(weights,labels,bb) if moddist(v,pred_b[c],32)>4) == Q(1,16)
    print("32-tick phase jitter: +/-1 tick each stream, 1/16 signed-lane flips; "
          "best S failure at t=2 and B failure at 2t=4 both 1/16")


if __name__ == "__main__":
    check_uniform_product_banks()
    correlated_mixture()
    jitter_fixture()
