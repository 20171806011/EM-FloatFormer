"""Exact late-mode parity cache controllers. Python 3.10+, stdlib only.

History s = x + 8*y; vectors are little-endian 3-bit integers.
A tree (a,b,c,d) reads parity a, then parity b or c as a function of
the first noisy receipt i, and returns bit 2*i+j of d for receipt j.
In ONE, a=0, b=c and the first receipt is ignored: omit it entirely.
Controller weights are exact (integer tickets); n/(2*n+w) = flip rate.
No argument to controller() contains the hidden state, only its old cell.
"""
from itertools import permutations, product
from collections import Counter
from functools import lru_cache

V = range(8)
H = range(64)
MODES = range(1, 8)
KINDS = ("one", "parallel", "adaptive")


def dot(x, y):
    return (x & y).bit_count() & 1


def quad(x):
    a, b, c = [(x >> k) & 1 for k in range(3)]
    return (b*c ^ a ^ b ^ c) | ((a*c ^ b ^ c) << 1) | ((a*b ^ c) << 2)


def q(s):
    return dot(s, s >> 3)


def view(r, s):
    x, y = s & 7, s >> 3
    i = r.bit_length() - 1
    x ^= r if (x >> i) & 1 else 0
    low = (x & ((1 << i)-1)) | ((x >> (i+1)) << i)
    return low | (dot(r, y) << 2)


def affine_maps(dim=3):
    space = range(1 << dim)
    for cols in permutations(range(1, 1 << dim), dim):
        col = [sum(dot(m, z) << i for i, m in enumerate(cols)) for z in space]
        if len(set(col)) == 1 << dim:
            for b in space:
                yield tuple((col[z % len(space)] ^ b) | (z & ~((1 << dim)-1)) for z in V)


AFF = tuple(affine_maps())
AFF2 = tuple(affine_maps(2))
Y = {4:(0,0,0,1), 6:(0,0,0,1,1,1), 7:(0,0,0,1,0,1,1),
     8:tuple(dot(z,4) ^ (dot(z,1) & dot(z,2)) for z in V)}


def act(tree, z, flip1=0, flip2=0):
    a, b, c, d = tree
    i = dot(z, a) ^ flip1
    j = dot(z, c if i else b) ^ flip2
    return (d >> (2*i+j)) & 1


@lru_cache(None)
def pullmask(g, mask):
    off = dot(g[0], mask)
    lin = sum((dot(g[1 << i], mask) ^ off) << i for i in range(3))
    return lin, off


def pulltree(tree, g, complement):
    """Run tree on g(z), then complement if requested. No affine offset is measured."""
    a, a0 = pullmask(g, tree[0])
    b, b0 = pullmask(g, tree[1+a0])
    c, c0 = pullmask(g, tree[2-a0])
    d = sum((complement ^ ((tree[3] >> (2*(i^a0) + (j^(c0 if i else b0)))) & 1))
            << (2*i+j) for i, j in product(range(2), repeat=2))
    return a, b, c, d


@lru_cache(None)
def automorphisms(k):
    y = Y[k]
    ans = []
    for g in (AFF2 if k == 4 else AFF):
        if max(g[:k]) >= k:
            continue
        b = y[0] ^ y[g[0]]
        if all(y[z] == (y[g[z]] ^ b) for z in range(k)):
            ans.append((g, b))
    return tuple(ans)


# Each record = unnormalized weights for maximal input orbits (in ascending
# representative order); list of (tree, weight), mixed uniformly within
# each tree orbit; risk numerator. Polynomials are low-to-high powers of w
# with n=1. The probability denominator is sum(weights)*(2+w)^2.
# The two shape-6 entries with no trees are dual-only: extend to shape 8.
H8ONE = [((0,4,4,10),(2,)), ((0,5,5,10),(2,)),
         ((0,6,6,10),(2,)), ((0,7,7,5),(2,))]
CERT = {
 (4,"one"): ([(3,3),(3,1)],
      [((0,0,0,0),(0,1)),((0,1,1,10),(6,3))], (12,16,7,1)),
 (4,"parallel"): ([(6,6),(6,6,1)],
      [((1,2,2,8),(6,8,1)),((1,1,1,14),(6,4))], (24,40,19,2)),
 (4,"adaptive"): ([(3,3),(3,3)],
      [((1,0,2,8),(0,2)),((1,1,2,10),(6,4))], (12,20,8)),
 (6,"one"): ([(4,),(4,)], [], (16,12,2)),
 (6,"adaptive"): ([(4,),(4,)], [], (16,12)),
 (6,"parallel"): ([(4,4),(4,2)],
      [((0,4,4,10),(0,2)),((1,4,4,14),(8,4))], (16,24,10,1)),
 (7,"parallel"): ([(24,36,16,2),(24,42,21,3),(48,78,39,6)],
      [((1,7,7,4),(48,78,42,6)),((1,2,2,14),(48,66,24,3)),
       ((7,7,7,7),(0,12,10,2))], (192,456,402,163,30,2)),
 (8,"one"): ([(8,)], H8ONE, (16,12,2)),
 (8,"parallel"): ([(8,)], H8ONE, (16,12,2)),
 (8,"adaptive"): ([(8,)], [((1,4,6,10),(4,)),((1,5,7,6),(4,))], (16,12)),
}


def eval_homogeneous(poly, degree, n, w):
    return sum(a*w**i*n**(degree-i) for i, a in enumerate(poly))


@lru_cache(None)
def canonical(k, kind, n, w):
    prior, recipes, _ = CERT[k,kind]
    assert recipes
    degree = max(len(p) for p in prior)-1
    ans = Counter()
    for t, p in recipes:
        weight = eval_homogeneous(p, degree, n, w)
        if weight:
            for g,b in automorphisms(k):
                ans[pulltree(t,g,b)] += weight
    assert sum(ans.values()) > 0
    return tuple(sorted(ans.items()))


@lru_cache(None)
def patterns():
    """Index partial truth tables. Keys = sorted tuples of (index, bit).
    For k=4 the canonical function is an AND of two low parities.
    Affine maps supply offsets and permutations; no extra probes.
    """
    from itertools import combinations
    ans = {}
    def record(zs, ys, value):
        for size in range(1, len(zs)+1):
            for subset in combinations(range(len(zs)),size):
                key = tuple((zs[i],ys[i]) for i in subset)
                ans.setdefault(key, value)

    for a in V:
        for b in range(2):
            record(tuple(V),tuple(dot(a,z)^b for z in V),("lin",a,b))
    for k in (4,6,7,8):
        seen = set()
        for g,b in product(AFF,range(2)):
            zs = tuple(z for z in V if k == 4 or g[z] < k)
            ys = tuple(Y[k][g[z]%k]^b for z in zs)
            if (zs,ys) not in seen:
                record(zs,ys,(k,g,b))
                seen.add((zs,ys))
    return ans


@lru_cache(None)
def to_full(key):
    """Even completion to the balanced eight-point game when needed."""
    for g,b in product(AFF,range(2)):
        if all(y == (Y[8][g[z]]^b) for z,y in key):
            return g,b
    raise ValueError("no balanced completion")


@lru_cache(None)
def compile_key(key, kind, n, w):
    if kind not in KINDS or n < 0 or w < 0 or n+w == 0:
        raise ValueError("invalid kind or BSC weights")
    k,g,b = patterns()[key]
    if k == "lin":
        return (((0,g,g,5 if b else 10),1),)
    if k in (6,7) and kind != "parallel":
        k = 8
        g,b = to_full(key)
    return tuple((pulltree(t,g,b),weight) for t,weight in canonical(k,kind,n,w))


def controller(cell, r, query, kind, n, w):
    """Return a distribution over trees, using the whole named cell, not its member."""
    if r not in MODES or query not in H:
        raise ValueError("invalid mode or parity")
    key = tuple(sorted((view(r,s),dot(s,query)) for s in cell))
    if not key or len({z for z,_ in key}) != len(key):
        raise ValueError("empty cell or non-injective mode restriction")
    return compile_key(key,kind,n,w)


def cells(f):
    labels = {}
    for s in H:
        labels.setdefault(f(s), []).append(s)
    return tuple(map(tuple,labels.values()))


# Punctured packings from a deterministic exact-cover search. Their
# correctness, not their method of discovery, is checked by oracle.py.
PART = {
 4: cells(lambda s:(s&4,(s>>3) ^ ((s&3) ^ ((s>>1)&1)))),
 5: ((2,11,17,24),(6,34,47,53,60),(9,27,39,48,61),(10,23,35,46,57),
     (13,16,36,41,62),(0,15,18,25,43),(8,31,38,45,52),(3,14,20,49,58),
     (5,19,28,32,55),(4,29,33,40,59),(7,21,30,44,50),(12,26,37,54,63),
     (1,22,42,51,56)),
 6: ((2,11,17,24),(6,9,20,31,51,58),(4,18,25,32,45,55),(15,29,33,40,54,59),
     (0,22,37,44,50,63),(13,16,27,36,41,62),(7,30,34,43,53,56),(3,12,21,42,48,57),
     (5,10,23,28,35,46),(1,14,19,39,52,61),(8,26,38,47,49,60)),
 7: ((0,15,22,25),(5,12,18,27),(9,23,26,37,46,51,60),(1,8,31,38,45,52,59),
     (7,10,16,35,44,53,62),(2,17,24,36,43,54,61),(14,19,28,32,41,55,58),
     (6,13,20,33,40,50,63),(3,21,30,39,42,48,57),(4,11,29,34,47,49,56)),
 8: cells(lambda s:(s>>3)^quad(s&7)),
}

def max_size(label_budget):
    if label_budget < 1:
        raise ValueError("old alphabet must be nonempty")
    if label_budget < 8:
        return None
    if label_budget >= 64:
        return 1
    return next(k for k in range(4,9) if len(PART[k]) <= label_budget)


def lock(history, label_budget):
    """Only this operation sees history. It receives neither mode nor query."""
    if history not in H:
        raise ValueError("history out of range")
    k = max_size(label_budget)
    if k is None:
        return 0
    if k == 1:
        return history
    return next(i for i,c in enumerate(PART[k]) if history in c)


def distribution(label, label_budget, mode, query, kind, n, w):
    """A single decoder, selected by public design and a locked label.
    Returns ordered (tree, integer ticket count) pairs. Constant leaves
    need not read anything. Fresh coins choose a tree before its probes.
    """
    if mode not in MODES or query not in H or kind not in KINDS:
        raise ValueError("invalid mode, query or access")
    if n < 0 or w < 0 or n+w == 0:
        raise ValueError("invalid BSC rate")
    k = max_size(label_budget)
    if k is None:
        return (((0,0,0,0),1),((0,0,0,15),1))
    if k == 1:
        return (((0,0,0,15*dot(label,query)),1),)
    return controller(PART[k][label],mode,query,kind,n,w)
