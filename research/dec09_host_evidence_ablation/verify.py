"""Exact host-response, support coverage, and matched-pair audits."""
from collections import defaultdict
from fractions import Fraction
from itertools import product

B=(0,1)
CELLS=list(product(B,repeat=3)) # phase, amplitude, status
FACT=list(product(B,repeat=2))  # phase, status

def physical_record(p,n):
    a=n+1
    return ((a,0),(0,(-1)**p*a))

def host_input(record,s):
    z1,z2=record
    return (int(z2[1]<0),z1[0]-1,s)

def phy(x): return x[0] if x is not None else 0
def proxy(x): return x[1] if x is not None else 0
def gated(x): return x[1] if x is not None and x[2] else phy(x)

def check_legacy():
    for p,n,s in CELLS:
        assert host_input(physical_record(p,n),s)==(p,n,s)
    host=(phy,proxy,gated)
    cert=[(b,b,s) for b,s in product(B,repeat=2)]
    validated=0; daver=set(); ranges=set()
    directions=set()
    for vals in product(B,repeat=8):
        out=dict(zip(CELLS,vals))
        if any(out[x]!=phy(x) for x in cert): continue
        validated+=1
        d=tuple(out[(1,n,s)]-out[(0,n,s)] for n,s in product(B,repeat=2))
        directions.add(d)
        aver=Fraction(sum(d),4)
        acc=Fraction(sum(out[p,n,s]==p for p,n,s in CELLS),8)
        assert acc==(1+aver)/2
        daver.add(aver); ranges.add(acc)
    assert validated==16 and len(directions)==16
    for s,b in product(B,repeat=2):
        row=[(s,s,s),(b,b,s),None,None]
        assert all(tuple(f(x) for x in row)==(s,b,0,0) for f in host)
    print('Legacy: all three hosts have identical outputs; scores vs receiver truth on opposite swaps:',[1,0,.5,.5])
    print('All 16 Boolean continuations of the tested full-input cells have distinct physical-direction profiles.')
    print('Balanced, valid full-factorial accuracy ranges from',min(ranges),'to',max(ranges))
    for f in host:
        print(f.__name__, 'D_s on matched physics:',[f((1,0,s))-f((0,0,s)) for s in B],
              'nuisance-only at fixed P0:',[f((0,1,s))-f((0,0,s)) for s in B])

def bounds():
    counts=0
    for mask in product(B,repeat=4):
        for base in product(B,repeat=4):
            seen=dict((i,y) for i,y in enumerate(base) if mask[i])
            for w in ((-1,0,1,0),(0,-1,0,1),(1,-1,-1,1)):
                ext=[sum(a*b for a,b in zip(w,v)) for v in product(B,repeat=4)
                     if all(v[i]==y for i,y in seen.items())]
                value=sum(w[i]*y for i,y in seen.items())
                lb=value+sum(min(0,w[i]) for i in range(4) if i not in seen)
                ub=value+sum(max(0,w[i]) for i in range(4) if i not in seen)
                assert (min(ext),max(ext))==(lb,ub)
                counts+=1
    hist=defaultdict(set)
    for n in range(1,10):
        for a,b,c,d in product(range(n+1),repeat=4):
            if a+b+c+d!=n: continue
            hist[n,c+d,b+d].add(b)
            assert a+2*b+d-n==(b+d)-(c+d)
    for (n,k0,k1),v in hist.items():
        assert min(v)==max(0,k1-k0) and max(v)==min(n-k0,k1)
    print(counts,'exact missing-cell contrast bounds; sharp paired-correctness bounds across',len(hist),'marginal-count settings.')

if __name__=='__main__':
    check_legacy()
    bounds()
