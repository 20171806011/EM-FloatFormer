"""Exact independent brute-force experiment. Standard library; no theorem imports.

Latents: every pilot sequence, both signs of every component of the four-component
target, event pair, event slot and full raw sign sequence.  Along fixed branches,
sum actual *likelihoods* over missing signs and targets, only then optimize actions
by backwards induction.  Does not feed slot scores or an ideal policy to the DP.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from functools import lru_cache

W = ((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))
Z = tuple(product((-1,1), repeat=4))
ACTIONS = (-1,0,1)

def code(i, b):
    return W[(2 if i else 0)+b]

def prob(i, c):
    return F(11+4*c,16) if not i else F(10*8**i+1+c,16*8**i)

def rawtable(r):
    # Scale all probabilities to common denominator.  For each target, the two
    # integer entries hold mass and derivative in the old mean x.
    n = 2*r
    denom_p = 16*8**(r-1)
    denom = (2**n)*len(Z)*r*denom_p*(2**n)*32
    rows = defaultdict(lambda: [0]*(2*len(Z)))
    dots = {w: [sum(a*b for a,b in zip(w,z)) for z in Z] for w in W}
    for y in product((0,1),repeat=n):
        for h in range(r):
            yes = int(prob(h,y[2*h+1])*denom_p)
            for tape in product((-1,1),repeat=n):
                nominate = y[0]
                for j in range(1,h+1):
                    nominate = y[2*j] ^ int(tape[2*j-2+nominate] < 0)
                for slot in (0,1):
                    mass = yes if slot==nominate else denom_p-yes
                    e = 2*h+slot
                    v = dots[code(h,slot)]
                    for aa in product(ACTIONS,repeat=n):
                        history = tuple((p,a,(s if a else 0))
                                        for p,a,s in zip(y,aa,tape))
                        dest = rows[history]
                        # Summing the unobserved event outcome to one leaves
                        # a simple fair auxiliary bit if no read occurred.
                        sign = tape[e] if aa[e] else 0
                        for j,zz in enumerate(v):
                            dest[2*j] += mass*(32+4*sign*zz)
                            dest[2*j+1] += mass*(aa[e]*sign*zz)
    assert len(rows) == 10**n
    # With any fixed open-loop actions sum over observations is exactly 1.
    normalizer = defaultdict(lambda: [0,0])
    for hist,p in rows.items():
        w = normalizer[tuple(a for _,a,_ in hist)]
        w[0] += sum(p[::2])
        w[1] += sum(p[1::2])
    assert len(normalizer) == 3**n and all(v==[denom,0] for v in normalizer.values())
    return rows,denom

def check(r, x, rows, denom):
    n = 2*r
    possible = list(product((0,1),repeat=n))
    nonadaptive = defaultdict(F)
    tail = {}
    for hist,row in rows.items():
        w = [a*x.denominator + b*x.numerator for a,b in zip(row[::2],row[1::2])]
        assert min(w) > 0
        total = sum(w)
        assert total > 0
        # Direct Bayes fits to raw observed likelihoods, independent of additive
        # martingale/score identity.
        gain = F(sum(sum(z[q]*v for z,v in zip(Z,w))**2 for q in range(4)),
                 total*4*denom*x.denominator)
        tail[hist] = gain
        nonadaptive[(tuple(p for p,_,_ in hist),tuple(a for _,a,_ in hist))] += gain

    @lru_cache(None)
    def solve(hist,k):
        if len(hist) == n:
            return tail[hist]
        net = F()
        for p in (0,1):
            choices = [solve(hist+((p,0,0),),k)]
            if k:
                for a in (-1,1):
                    choices.append(sum(solve(hist+((p,a,s),),k-1) for s in (-1,1)))
            net += max(choices)
        return net

    out = []
    for k in range(n+1):
        actual = solve((),k)
        ceiling = F()
        for y in possible:
            weights = []
            for i in range(r):
                h = prob(i,y[2*i+1])
                weights.extend((h*h,(1-h)**2))
            ceiling += sum(sorted(weights,reverse=True)[:k])
        ceiling *= ((4+abs(x))/8)**2 / (16*r*r*len(possible))
        assert actual == ceiling, (x,r,k,actual,ceiling)
        out.append(actual)
    # An even stronger comparator than an open-loop controller: full access
    # to all future pilots before scheduling, but no sign-dependent choices.
    upper = sum(max(nonadaptive[y,aa] for aa in product(ACTIONS,repeat=n)
                    if sum(map(abs,aa))<=r) for y in possible)
    margin = F(r-1,2)*F(1,4)*F(1,4)/(16*r*r)
    assert out[r] >= upper+margin
    return out, upper, solve.cache_info().currsize

def run():
    print("Independent latent-table DP: exact Fractions, all four late queries averaged")
    total=0
    for r in (1,2):
        tab,den=rawtable(r)
        print(f"r={r} leaves={len(tab)}, fixed-action normalizations={3**(2*r)}, denominator={den}")
        for j in range(-4,5):
            x = F(j,4)
            opt,static,nodes=check(r,x,tab,den)
            total += len(opt)
            print(f"mean={x} histories/budgets={nodes} gains[0..{2*r}]="
                  + ','.join(map(str,opt))+f" all-pilots/no-sign@k=r={static} gap={opt[r]-static}")
    print("PASS exact full-history causal optimal gains:",total)

if __name__ == "__main__":
    run()
