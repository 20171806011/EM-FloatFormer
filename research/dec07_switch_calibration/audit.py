"""Independent exact calibration and policy check using direct noisy latents."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

B = (0, 1)
K = range(3)
policies = list(product(K, K, K, product(B, repeat=4)))
assert len(policies) == 432

def pmf(lam, p, q):
    out = Counter()
    for s, a, b, u, gate, es, ea, eb in product(B, repeat=8):
        def mass(bit, rate):
            return rate if bit else 1-rate
        w = (mass(gate, abs(lam))*mass(es, q)*mass(ea, p)*mass(eb, p))/16
        chosen = s ^ int(lam < 0) if gate else u
        out[(s ^ es, a ^ ea, b ^ eb, (a,b)[chosen])] += w
    assert sum(out.values()) == 1
    return out

def marginal(d, *idx):
    c = Counter()
    for x, w in d.items():
        c[tuple(x[i] for i in idx)] += w
    return c

def all_scores(d):
    ans = []
    for x, y, z, vals in policies:
        ans.append(sum(w for v,w in d.items()
                       if v[-1] == vals[2*v[x]+v[z if v[x] else y]]))
    return ans

def test():
    cases = 0
    for p, q in product(map(F, ('0','1/7','1/4','1/2')), repeat=2):
        ref = pmf(F(0),p,q)
        for lam in map(F, ('-1','-2/3','0','1/3','1')):
            d = pmf(lam,p,q)
            for idx in [(0,1,2), (1,2,3), (0,3),(1,3),(2,3)]:
                assert marginal(d,*idx) == marginal(ref,*idx)
            fixed = F(3,4)-p/2
            gap = abs(lam)*(1-2*p)*(1-2*q)/4
            allr = all_scores(d)
            reverse = all_scores(pmf(-lam,p,q))
            assert max(allr) == fixed+gap
            assert max(r for (i,j,k,v),r in zip(policies,allr) if j==k) == fixed
            assert max(min(rv,sv) for rv,sv in zip(allr,reverse)) == fixed
            assert all(rv+sv <= 2*fixed for rv,sv in zip(allr,reverse))
            rt = [sum(2*w for v,w in d.items() if v[0]==s and v[1]==v[3]) for s in B]
            assert abs(rt[0]-rt[1])/2 == gap
            assert (rt[0]-rt[1]) == lam*(1-2*p)*(1-2*q)/2
            cases += 1
    print(f'{cases} rational noise/route settings; {len(policies)} policies per setting; '
          'exact marginals, Bayes optima, mirrored bound and matched-calibration formula verified')
    for name, lam,p,q in [('routed',1,0,0),('blind',0,0,0),
                            ('mirrored',-1,0,0),('noisy',1,F(1,8),F(1,4))]:
        d=pmf(F(lam),F(p),F(q))
        scores=all_scores(d)
        print(name, 'fixed', max(r for (_,j,k,_),r in zip(policies,scores) if j==k),
              'adaptive',max(scores),
              'forward',scores[policies.index((0,1,2,(0,1,0,1)))])
if __name__ == '__main__':
    test()
