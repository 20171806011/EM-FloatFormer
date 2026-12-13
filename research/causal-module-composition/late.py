"""Exact late-label and entropy checks, including a search over finite row recipes."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
import pricing
import oracle


def recipes(m, d):
    """All integer weights of total d. A separate integer entropy test avoids logs."""
    if m == 1:
        yield (d,)
    else:
        for w in range(d+1):
            for tail in recipes(m-1,d-w):
                yield (w,) + tail


def entropy_key(counts):
    return prod(x**x for x in counts if x)


def direct_collision(first, second):
    return sum(p for p,q in zip(first,second,strict=True) if q)


def compatible_graph(rows, limit):
    neighbors = [0]*len(rows)
    for i,j in combinations(range(len(rows)),2):
        if (direct_collision(rows[i],rows[j]) <= limit and
                direct_collision(rows[j],rows[i]) <= limit):
            neighbors[i] |= 1<<j
            neighbors[j] |= 1<<i
    return neighbors


def max_clique(neighbors):
    """Exact branch and bound for the tiny directed-pair compatibility instances."""
    best = ()
    def extend(taken, free):
        nonlocal best
        if len(taken) > len(best):
            best = taken
        while free and free.bit_count()+len(taken)>len(best):
            bit = free & -free
            free ^= bit
            node = bit.bit_length()-1
            extend(taken+(node,), free & neighbors[node])
    extend((), (1<<len(neighbors))-1)
    assert all((neighbors[a] >> b) & 1 for a,b in combinations(best,2))
    return best


def entropy_grid():
    d = 8
    out = []
    for m in (2,3,4,5,6):
        rows = list(recipes(m,d))
        assert len(rows) == comb(d+m-1,m-1)
        for limit in range(4,8):
            key = entropy_key((limit,d-limit))
            at = [a for a in rows if entropy_key(a) >= key]
            below = [a for a in rows if entropy_key(a) > key]
            a = len(max_clique(compatible_graph(at,limit)))
            b = len(max_clique(compatible_graph(below,limit)))
            assert (a,b) == (max(m,comb(m,2)),m)
            row = {"labels":m,"q":Q(limit,d),"recipes":len(rows),
                   "at_entropy":a,"below_entropy":b,"admitted_recipes":[len(at),len(below)]}
            if m in (4,5,6):
                values = [len(max_clique(compatible_graph(at,v))) for v in range(limit+1)]
                found = next(v for v in range(limit+1) if values[v] >= 6)
                # Six labels permit a deterministic injection of six records.
                assert found == (0 if m==6 else limit)
                row["six_records_minimum"] = Q(found,d)
                row["capacities_by_eighths"] = values
            out.append(row)
    return out


def direct_physical(first,second,eta,gap):
    """Score the immutable fair bit on every elementary path. A positive unsafe path
    invalidates the rule even when the eventual answer would be correct.
    """
    per_code = []
    for symbol in range(len(first)):
        scores = []
        for buy, y0, y1 in product((0,1),repeat=3):
            score, valid = Q(0), True
            for old,truth,flip in product((0,1),repeat=3):
                prob_code = (first,second)[old][symbol]
                cross = eta if (old or buy) else eta+gap
                mass = prob_code * (cross if flip else 1-cross) / 4
                if mass > 0 and old+buy > 1:
                    valid = False
                answer = (y0,y1)[truth ^ flip]
                score += mass*int(answer != truth)
            if valid:
                scores.append(score)
        per_code.append(scores)
    return min(sum(costs) for costs in product(*per_code)), prod(map(len,per_code))


def first_probe_curve():
    m = 4
    pairs = list(combinations(range(m),2))
    eta, gap = Q(1,8), Q(1,4)
    ans = []
    for q in (Q(1,2),Q(5,8),Q(3,4),Q(7,8),Q(1)):
        enc = [tuple(q if j == x else 1-q if j == y else Q(0) for j in range(m))
               for x,y in pairs]
        worst, prices, count = Q(0), {}, 0
        for a,b in product(range(6), repeat=2):
            if a == b:
                continue
            hit, policies = direct_physical(enc[a],enc[b],eta,gap)
            count += policies
            collision = direct_collision(enc[a],enc[b])
            worst = max(worst, hit)
            original, bill = [[[Q(1,2),Q(1,2)]]], [[[(0,),(1,)]]]
            code = [enc[a],enc[b]]
            cert = pricing.solve(original,bill,code)
            oracle.audit_exact(original,bill,code,cert)
            assert hit == eta+gap*collision/2 == eta+gap*cert["value"]
            prices[str(cert["value"])] = prices.get(str(cert["value"]),0)+1
        assert worst == eta+gap*q/2
        ans.append({"q":q,"encoder":enc,"ordered_tasks":30,"legal_suffix_rules":count,
                    "worst_risk":worst,"prices":prices})
    return {"eta":eta,"gap":gap,"profiles":ans}


def cycles():
    def colors(size,edges):
        for k in range(1,size+1):
            for color in product(range(k),repeat=size):
                if all(color[i] != color[j] for i,j in edges):
                    return k,color
        raise AssertionError("no colors")
    c5 = [(j,(j+1)%5) for j in range(5)]
    all6 = list(combinations(range(6),2))
    result = {}
    for n,edges in ((5,c5),(6,all6)):
        k,scheme = colors(n,edges)
        assert k == (3 if n==5 else 6)
        result[str(n)] = {"public_edges":edges,"late_width":k,"colors":scheme,"early_width":2}
    return result


def packing_check():
    cases = []
    for m in range(2,12):
        for d in range(1,min(5,m)+1):
            for k in range(1,d+1):
                used, fam = set(), []
                for block in combinations(range(m),d):
                    small = set(combinations(block,k))
                    if used.isdisjoint(small):
                        used.update(small)
                        fam.append(block)
                assert comb(m,k) <= len(fam) * comb(d,k)**2
                assert all(len(set(a)&set(b))<k for a,b in combinations(fam,2))
                # An independent double count of private k-subsets gives an upper bound.
                assert len(fam) * comb(d,k) <= comb(m,k)
                cases.append((m,d,k,len(fam)))
    return {"instances":len(cases),"last":cases[-10:]}


def run():
    return {"curve":first_probe_curve(),"entropy_cliques":entropy_grid(),
            "task_graphs":cycles(),"uniform_packings":packing_check()}
