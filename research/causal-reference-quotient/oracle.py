"""Independent exact checks for the fixed-mode reference experiment.

Only Python integers and rational arithmetic. No files, Lean terms, sampled
noise, floating-point comparisons, or nonstandard modules. Words here are
chronological (the Lean list convention is reversed).
"""
import hashlib
import json
from fractions import Fraction as Q
from itertools import product

B = (0, 1)
LETTERS = tuple(product(B, repeat=2))
ROOT = (1, 1, 2)  # x = X/D, y = Y/D
J = (1, 2)  # threshold J/3
PAIRS = tuple(product(B, J))


def need(ok):
    if not ok:
        raise ValueError("independent check failed")


def words(N):
    for n in range(N + 1):
        yield from product(LETTERS, repeat=n)


def step(z, o):
    x, y, d = z
    a, b = o
    return (x + a*d, (1 + b)*d - y, 2*d)


def after(z, word):
    for o in word:
        z = step(z, o)
    return z


def digest(obj):
    return hashlib.sha256(json.dumps(obj, separators=(",", ":")).encode()).hexdigest()


def direct(w, word):
    # Joint (mechanism, current truth, visible word), summing hidden ports
    # and both transitions before any conditioning.
    mass = {(m, i): Q(1, 4) for m in B for i in B}
    for a, b in word:
        nxt = {(m, i): Q(0) for m in B for i in B}
        for (m, i), v in mass.items():
            for hidden_port in B:
                p_b = w if b == m ^ hidden_port else 1-w
                p_h = Q(1+4*(1-i)+2*b if m else 1+4*i+2*a, 8)
                for h in B:
                    nxt[m, h] += v*p_b*(p_h if h else 1-p_h)/4
        mass = nxt
    base = sum(mass.values())
    need(base == Q(1, 4**len(word)))
    x, y, d = after(ROOT, word)
    for m in B:
        need(sum(mass[m, i] for i in B)*2 == base)
        need(mass[m, 1]*2/base == Q(1, 4)+Q((x, y)[m], 2*d))
    # Unnormalized losses also average over the independent late question.
    cells = []
    for r, j in PAIRS:
        t = Q(1, 4) + Q(j, 6)
        atom = [sum(mass[m, h]*(w if r == m else 1-w) for m in B) for h in B]
        need(sum(atom) == base/2)
        cells.append(((1-t)*atom[1]/(2*base), t*atom[0]/(2*base)))
    losses = {tag: sum(pair[b] for pair, b in zip(cells, tag))
              for tag in product(B, repeat=4)}
    best = min(losses.values())
    passive = min(losses[t+t] for t in product(B, repeat=2))
    mid = Q(x+y, 2*d)
    skew = (2*w-1)*Q(abs(x-y), 2*d)
    need(8*(passive-best) == sum(max(0, skew-abs(mid-Q(j, 3))) for j in J))
    tag = tuple(int(((1-w)*x + w*y if r else w*x + (1-w)*y)*3 >= j*d)
                for r, j in PAIRS)
    need(losses[tag] == best)
    return passive-best, tag, sum(a == b for a, b in cells)


def raw_checks():
    record = []
    for w in [Q(1, 2), Q(2, 3), Q(3, 4), Q(4, 5), Q(5, 6), Q(7, 8), Q(1)]:
        rows = [direct(w, word) for word in words(4)]
        g = 2*w-1
        cap = max(g/3, g-Q(1, 3))/8
        gap = max(z[0] for z in rows)
        need(gap <= cap and (gap == 0) == (w == Q(1, 2)))
        record.append(dict(accuracy=str(w), words=len(rows), all_tables=16*len(rows),
                           tied_cells=sum(z[2] for z in rows), prefix_max=str(gap),
                           all_word_sup=str(cap)))
    return record


def compress(rows):
    groups = {}
    return [groups.setdefault(row, len(groups)) for row in rows]


def rational_machine(a, d):
    """Explicit floor machine then Moore refinement; no planar enumeration."""
    def code(z):
        x, y, b = z
        return tuple((3*(u*x+(d-u)*v))//b for u in (a, d-a) for v in (y, b-y))

    def follow(s, o):
        # Floor((r+n)/2) = floor((floor(r)+n)/2) for integer n.
        x, y = o
        return tuple((s[2*r+1-k]+3*(u*x+(d-u)*v))//2
                     for r, u in enumerate((a, d-a)) for k, v in enumerate((y, 1-y)))

    reps = [ROOT]
    index = {code(ROOT): 0}
    out, edges = [], []
    for z in reps:
        s = code(z)
        out.append((s[0]//d, s[2]//d))
        children = []
        for o in LETTERS:
            t = follow(s, o)
            new = step(z, o)
            need(t == code(new))
            if t not in index:
                index[t] = len(reps)
                reps.append(new)
            children.append(index[t])
        edges.append(tuple(children))
    colors = compress(out)
    classes = [len(set(colors))]
    while True:
        refined = compress((colors[i], tuple(colors[j] for j in row))
                           for i, row in enumerate(edges))
        if refined == colors:
            break
        colors = refined
        classes.append(len(set(colors)))
    quotient = {}
    for i, key in enumerate(colors):
        row = (out[i], tuple(colors[j] for j in edges[i]))
        need(quotient.setdefault(key, row) == row)
    need(len(quotient) == classes[-1] and classes[0] <= 9)
    need(d*d <= 256*len(quotient) <= 256*((12*d)**2+1))
    # Terminal table agreement with direct raw model, independent of floors.
    if d <= 5:
        for word in words(3):
            k = 0
            for o in word:
                k = quotient[k][1][LETTERS.index(o)]
            need(tuple(int(quotient[k][0][r] >= j) for r, j in PAIRS)
                 == direct(Q(a, d), word)[1])
    return dict(w=str(Q(a, d)), lean_no_tie_condition=d % 3 != 0,
                floor_states=len(reps), by_suffix_depth=classes,
                canonical_names=len(quotient), quotient_sha256=digest(list(quotient.values())))


def sgn(u, v):
    """Exact sign of u + v sqrt(2) on integers."""
    if not v:
        return (u > 0) - (u < 0)
    if v < 0:
        return -sgn(-u, -v)
    if u >= 0:
        return 1
    return 1 if 2*v*v > u*u else -1  # no equality for nonzero v


def margins(z):
    """6D times each normalized score minus threshold, at w=sqrt(2)/2."""
    x, y, d = z
    for r, j in PAIRS:
        a, b = (y, x) if r else (x, y)
        yield (6*b - 2*d*j, 3*(a-b))


def response(z):
    return tuple(sgn(u, v) >= 0 for u, v in margins(z))


def forcing(e, depth, tail):
    """Greedy, fully witnessed pair separation, not an optimal clique claim."""
    chosen = []
    suffixes = list(words(tail))
    for idx, a in enumerate(product(LETTERS, repeat=depth)):
        yes = no = 0
        initial = after(ROOT, a)
        for v in suffixes:
            z = after(initial, v)
            for u, t in margins(z):
                slop = 48*z[2]
                yes = 2*yes + int(sgn(e*u-slop, e*t) > 0)
                no = 2*no + int(sgn(e*u+slop, e*t) < 0)
        need(not (yes & no))
        if all((yes & n) | (no & y) for _, y, n in chosen):
            chosen.append((idx, yes, no))
    # Reinspect one explicit common suffix, receipt, question per pair.
    pair_count = 0
    candidates = list(product(LETTERS, repeat=depth))
    for at, (i, yes, no) in enumerate(chosen):
        for j, y, n in chosen[:at]:
            b = ((yes & n) | (no & y)).bit_length()-1
            need(b >= 0)
            si, cell = divmod(4*len(suffixes)-1-b, 4)
            signs = []
            for row in (i, j):
                z = after(ROOT, candidates[row]+suffixes[si])
                u, t = list(margins(z))[cell]
                signs.append(sgn(u, t))
                need(sgn(e*u-48*z[2]*signs[-1], e*t) == signs[-1] != 0)
            need(signs[0]*signs[1] < 0)
            pair_count += 1
    need(len(chosen) > 9)
    return dict(epsilon=str(Q(1, e)), depth=depth, max_suffix=tail,
                suffixes=len(suffixes), forced_names=len(chosen), pairs=pair_count,
                prefix_ids_sha256=digest([i for i, _, _ in chosen]))


def finite_writer(K, depth):
    """BFS on reachable grid cells plus short-test signs, not all real cells."""
    L = K.bit_length()-1
    suffixes = list(words(L))

    def signature(z):
        x, y, d = z
        return (K*x//d, K*y//d, tuple(response(after(z, v)) for v in suffixes))

    reps, pos, edges = [ROOT], {signature(ROOT): 0}, []
    for z in reps:
        row = []
        for o in LETTERS:
            b = step(z, o)
            h = signature(b)
            if h not in pos:
                pos[h] = len(reps)
                reps.append(b)
            row.append(pos[h])
        edges.append(row)
    need(len(reps) <= (26*K+12)**2+1)
    D = 2**(depth+1)
    worst = (0, 0)
    checks = mistakes = 0
    for a in words(depth):
        i = 0
        for o in a:
            i = edges[i][LETTERS.index(o)]
        z = after(ROOT, a)
        acts = response(reps[i])
        u = v = 0
        for bit, (x, y) in zip(acts, margins(z)):
            t = sgn(x, y)
            if bit != (t >= 0):
                u += t*x
                v += t*y
        mistakes += int(bool(u or v))
        u, v = u*(D//z[2]), v*(D//z[2])
        need(sgn(u, v) >= 0 and sgn(K*K*u-48*D, K*K*v) <= 0)
        if sgn(u-worst[0], v-worst[1]) > 0:
            worst = (u, v)
        checks += 1
    need(mistakes > 0)
    return dict(K=K, names=len(reps), depth=depth, checked_words=checks,
                nonoptimal_words=mistakes, worst_a_b_denominator=[*worst, 48*D],
                all_word_bound=str(Q(1, K*K)))


def main():
    weights = sorted({Q(a, d) for d in range(1, 10)
                      for a in range((d+1)//2, d+1)} | {Q(7, 10), Q(13, 16), Q(17, 23),
                                                         Q(23, 32), Q(45, 64)})
    result = {
        "raw_comparison": raw_checks(),
        "quotients": [rational_machine(q.numerator, q.denominator) for q in weights],
        "irrational_forcing": [forcing(e, 4, 4) for e in (4096, 65536)],
        "irrational_writer": [finite_writer(k, 7) for k in (4, 8)],
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
