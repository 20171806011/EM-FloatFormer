"""Post-lock supplementary exact check, not another confirmatory test.
Includes asymmetric, three-symbol and selectable non-balanced pilot menus.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

BITS = (0,1)
PAIRS = tuple(product(BITS,repeat=2))
GX = GZ = F(7,8)
# Rows are nonnegative integer weights for Y|R=0,1. No probability fitted.
NULL = ((1,),(1,))
WEAK = ((5,3),(3,5))
GOOD = ((15,1),(1,15))
RIGHT = ((4,0),(1,3))
LEFT = ((3,1),(0,4))
ERASURE = ((4,3,1),(1,1,6))
PANELS = {'blank':[NULL],'weak':[WEAK],'good':[GOOD],'asym':[RIGHT],
          'directional':[LEFT,RIGHT],'triple':[ERASURE],
          'heterogeneous':[WEAK,LEFT,RIGHT,ERASURE]}


def prob(a, b, g):
    return ((1+g) if a==b else (1-g))/2


def law(c,r):
    return tuple((y,F(v,sum(c[r]))) for y,v in enumerate(c[r]))


def policies(panel,rho):
    out = []
    for ci,c in enumerate(panel):
        for action in product(BITS, repeat=len(c[0])):
            uv = tuple(sum(prob(r,h,rho)*w*(1 if action[y]==r else -1)
                           for r in BITS for y,w in law(c,r)) for h in BITS)
            out.append((ci,action,uv))
    return out


def supports(panel,rho):
    plans = policies(panel,rho)
    plus, minus = [max(plans,key=lambda x:x[2][j]) for j in BITS]
    neutral = max(plans,key=lambda x:sum(x[2]))
    b0 = sum(neutral[2])/2
    d = (plus[2][0]+minus[2][1])/2 - b0
    assert 0<=d<=1
    return b0,d,neutral,plus,minus


def signatures(panel,rho):
    # A second formulation: elementary worlds, competing all-action maps, then
    # unbounded terminal memory allowed. Column totals belong to actual receipts.
    # Equal X,Z priors are *conditional* after observing H,P via a BSC.
    plans = policies(panel,rho)
    cost = {}
    for mask in range(1,16):
        old = [pair for i,pair in enumerate(PAIRS) if mask>>i & 1]
        for ci,action,_ in plans:
            joint = defaultdict(lambda:[F(0)]*4)
            for (h,p),r,x,z,v in product(old,BITS,BITS,BITS,BITS):
                base = prob(x,p,GX)*prob(r,h,rho)/8
                for y,w in law(panel[ci],r):
                    vis = prob(v,z,GZ) if action[y]==r else F(1,2)
                    atom = base*w*vis
                    joint[y,v][x] += atom
                    joint[y,v][2+z] += atom
            assert sum(sum(row) for row in joint.values())==F(len(old),2)
            cost[mask,ci,action] = (sum(min(k[:2]) for k in joint.values()),
                                    sum(min(k[2:]) for k in joint.values()))
    return cost


def parts(rem=15):
    if not rem:
        yield ()
    else:
        for subset in range(1,16):
            if subset & rem == subset and subset & -subset == rem & -rem:
                for p in parts(rem ^ subset):
                    yield (subset,)+p


def score(cost,q):
    # For each mask independently choose experiment, action and decoder.
    best = {m:min(q*x+(1-q)*z for (mask,_,_),(x,z) in cost.items() if mask==m)
            for m in range(1,16)}
    return tuple(min(sum(best[m] for m in p) for p in parts() if len(p)<=k)
                 for k in range(1,5))


def witness(panel,rho,q):
    # No Bayes decoder lookup here: X reconstructed as literal P or constant
    # when merged; Z reconstructed as literal selected receipt. One experiment
    # chosen per register; action and old answer fit two bits after its receipt.
    b0,delta,plain,high,low = supports(panel,rho)
    A,B = q*GX/2,(1-q)*GZ/4
    C = B*delta
    baseline = F(1,2) - B*(1+b0)
    pred = (baseline,baseline-max(A,C),baseline-max(A,C)-min(A,C)/2,baseline-A-C)
    algs = [
        [(15,0,plain)],
        [(5,0,plain),(10,1,plain)] if A>=C else [(3,0,high),(12,0,low)],
        [(5,0,plain),(2,1,high),(8,1,low)] if A>=C else [(3,0,high),(4,0,low),(8,1,low)],
        [(1,0,high),(2,1,high),(4,0,low),(8,1,low)]]
    risks = []
    for k,prog in enumerate(algs,1):
        assert len(prog)==k
        e = F(0)
        for i,(h,p) in enumerate(PAIRS):
            [(xhat,(ci,act,_))] = [(x,a) for m,x,a in prog if (m>>i)&1]
            for r in BITS:
                for y,w in law(panel[ci],r):
                    a = act[y]
                    px = prob(1-xhat,p,GX)
                    pz = (1-GZ)/2 if a==r else F(1,2)
                    e += (q*px+(1-q)*pz)*prob(r,h,rho)*w/4
        risks.append(e)
    assert tuple(risks)==pred
    return pred


def main():
    assert len(list(parts()))==15
    cases = terms = reversals = 0
    print('Post-lock supplement | exact symmetric/asymmetric/heterogeneous channel checks')
    for name,panel in PANELS.items():
        for rho in [F(0),F(1,3),F(21,32),F(1)]:
            cost = signatures(panel,rho)
            b0,d,neutral,high,low = supports(panel,rho)
            for q in [F(0),F(1,32),F(1,8),F(1,2),F(1)]:
                measured = score(cost,q)
                expected = witness(panel,rho,q)
                assert measured==expected
                cases += 1
                if q and q*GX/2 < (1-q)*GZ*d/4:
                    reversals += 1
            terms += len(cost)
            if rho==F(21,32):
                print(name, 'b0', b0,'delta',d,'neutral/+/− experiment indices',
                      neutral[0],high[0],low[0], 'q=1/32 risks',*score(cost,F(1,32)))
    print('PASS | panels/rho/query priors:',cases,'K-cells:',4*cases,
          'local mask/experiment/action tables:',terms,'nonzero query cases preferring H:',reversals)
    print('Rational arithmetic only. No physical or policy fitting.')


if __name__=='__main__':
    main()
