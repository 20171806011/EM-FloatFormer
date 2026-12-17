"""Standalone exact checks for SIGNALS.md, Python 3.10+ standard library only."""
from itertools import combinations, product
from fractions import Fraction as Q
from functools import lru_cache
import json

@lru_cache(None)
def ln(x):
    x=Q(x);assert 1<=x<=2
    a=(x-1)/(x+1)
    s=2*sum(a**(2*k+1)/(2*k+1) for k in range(32))
    return s,s+2*a**65/(65*(1-a*a))

@lru_cache(None)
def lg(x):
    x=Q(x);assert x>0
    k=0
    while x<1:x*=2;k-=1
    while x>2:x/=2;k+=1
    a,b=ln(x);c,d=ln(2)
    return k+a/d,k+b/c

def f(x):
    return tuple(1+x*a+(1-x)*b for a,b in zip(lg(x),lg(1-x)))

def hidden():
    q0,q1=Q('.2419297871844'),Q('.2419297871845')
    def preferred(q):return q**3/(q**3+(1-q)**3)
    d0,d1=preferred(q0),preferred(q1)
    assert f(q0)[0]+f(d0)[0]>1>f(q1)[1]+f(d1)[1]
    vals=[Q(3,5)*(3*d+q)/4 for d,q in [(d0,q0),(d1,q1)]]
    assert Q('.05045589')<vals[0]<vals[1]<Q('.05045591')
    return dict(named=[float(d0),float(d1)],other=[float(q0),float(q1)],
                hidden=[float(q) for q in vals])

# A cell on the four symbols is a nonzero 4-bit mask. Its incidence
# in the graph is represented by a bit at index cell-1.
def mark(cell):return 1<<(cell-1)
cells=list(range(1,16))
def members(cell):return [i for i in range(4) if cell&(1<<i)]
def gf(mask):return [cell for cell in cells if mask&mark(cell)]

def solve(rows):
    A=[list(map(Q,r)) for r in rows]
    for i in range(4):
        j=next((j for j in range(i,4) if A[j][i]),None)
        if j is None:return None
        A[i],A[j]=A[j],A[i]
        A[i]=[v/A[i][i] for v in A[i]]
        for j in range(4):
            if j!=i and A[j][i]:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    return tuple(a[-1] for a in A)

def all_duals():
    # All possible vertices for any covered graph: select four tight
    # inequalities among nonnegativity and every possible cell.
    rows=[tuple(int(i in members(c)) for i in range(4))+(1,) for c in cells]
    rows+=[tuple(int(i==k) for i in range(4))+(0,) for k in range(4)]
    points=set()
    for eqs in combinations(rows,4):
        z=solve(eqs)
        if z and min(z)>=0 and max(z)<=1:points.add(z)
    return [(sum(z),sum(mark(c) for c in cells
                     if sum(z[i] for i in members(c))>1)) for z in points]

def graphs():
    masks=set()
    singles=sum(mark(c) for c in [1,2,4,8])
    # Enumerate every graph; close downward, which does not change
    # fractional covering or which coordinates vary inside some cell.
    for ix in range(1<<15):
        if not ix&singles==singles:continue
        masks.add(sum(mark(d) for d in cells if any(d&c==d for c in gf(ix))))
    duals=all_duals();results=[]
    for mask in masks:
        tau=max(v for v,forbidden in duals if not(mask&forbidden))
        moving=tuple(i for i in range(2) if any(
           len({(s>>i)&1 for s in members(c)})>1 for c in gf(mask)))
        results.append((tau,moving))
    return results,len(duals)

def exposed():
    rr,n=graphs();caps=sorted({v for v,_ in rr})
    assert caps[0]==1 and caps[-1]==4 and 2 in caps
    checks=0;witness=[];swap=[]
    for a,b in product(map(Q,['0','1/8','1/4','2/5','1/2']),repeat=2):
        def mass(h,c,y):return ((1-a) if h==c else a)*((1-b) if h==y else b)/2
        def value(c,y,coords):
            return max([mass(i,c,y)/2 for i in coords],default=Q(0))
        for cap in caps:
            allowed=[v for cost,v in rr if cost<=cap]
            # Packet design is allowed to depend on c, never on y.
            optimum=sum(min(sum(value(c,y,v) for y in (0,1)) for v in allowed)
                        for c in (0,1))
            predicted=(1-min(a,b))/2 if cap<2 else (a/2 if cap<4 else 0)
            assert optimum==predicted
            if a==Q('1/4') and b==Q('2/5'):
                witness.append([str(cap),str(optimum)])
            if cap==2 and a==Q('2/5') and b==Q('1/8'):
                # An illegally better result if the controller sees y.
                swapped=sum(min(value(c,y,v) for v in allowed)
                            for c,y in product(range(2),repeat=2))
                assert swapped==Q('1/16')<optimum==Q('1/5')
                swap=[str(optimum),str(swapped)]
            checks+=1
    return dict(covered_downsets=len(rr),dual_points=n,
                fractional_thresholds=list(map(str,caps)),tests=checks,
                alpha_quarter_beta_two_fifths=witness,
                legal_vs_illegal_signal_order=swap)

if __name__=='__main__':
    print(json.dumps(dict(half_private=hidden(),exposed=exposed()),indent=2))
