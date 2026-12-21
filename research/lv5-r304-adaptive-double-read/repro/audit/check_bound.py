"""Verify a directionally weighted entropy inequality for arbitrary overlap.
Usage: python3 check_bound.py [witness.json]. Pure integer outward rounding.
The optimizer is not imported. The two epigraph slots and the suggested
objective stored in the JSON are explicitly ignored.
"""
from iv import *
from pathlib import Path
from itertools import permutations,product
import json,sys
I=Interval
wt=int.bit_count
classes={
 "0":(0,), "P":(0,1),
 "AND":(0,0,0,1), "andnot":(0,1,0,0), "nor":(1,0,0,0), "xor":(0,1,1,0),
 "mux00":tuple((i>>2)&1 if i&1 else (i>>1)&1 for i in range(8)),
 "mux01":tuple(1-((i>>2)&1) if i&1 else (i>>1)&1 for i in range(8))}
def prove_coverage():
    # Enumerate depth-two trees on three inputs by first address.
    X=range(8)
    bits=[tuple(x>>j&1 for x in X) for j in range(3)]
    branches=[(0,)*8,(1,)*8]+bits+[tuple(1-b for b in v) for v in bits]
    allf={tuple((h if s[x] else l)[x] for x in X)
          for s,l,h in product(bits,branches,branches)}
    generated=set()
    for f in classes.values():
        k=len(f).bit_length()-1
        for perm in permutations(range(3),k):
            for flip in (0,1):
                generated.add(tuple(f[sum(bits[j][x]<<i for i,j in enumerate(perm))]^flip for x in X))
    assert len(allf)==62 and generated==allf
def verify(path):
    prove_coverage()
    data=json.loads(Path(path).read_text(),parse_float=Q)
    A,B,k,l,P,R,_=map(I,data['glob'])
    assert A>0 and B>0 and A+B<1
    assert k.lo==0==k.hi and P>0 and l>0 and R>0
    d=1-A-B
    J=(1-A)*soft(-P/(1-A))+(1-B)*soft(-R/(1-B))
    vals=[]
    for label,f in classes.items():
        n=len(f);m=n.bit_length()-1
        z=list(map(I,data['certs'][label]))
        if not m:
            # Conditionals for the constant bit and convexity of binary KL.
            val=-(A+B)*soft(-l/(A+B))
            vals.append(val)
            print(label,val)
            continue
        Y=range(n)
        SE=[(S,y) for S in range(1,n-1) for y in Y if (y&S)==y]
        assert len(z)==4*n+2+len(SE)
        s=z[:n];u=z[n:2*n];eta=z[2*n:4*n];v=z[4*n+2:]
        assert all(h>0 for h in u) and all(h>=0 for h in v)
        rr=data['rr'].get(label)
        V=[]
        for x in (0,1):
            row=[]
            for g in Y:
                # >= E[h(x,Y)] + weighted power tests on conditional law of Y.
                cost=[l*(x^f[y])-B*soft(((1-2*x)*s[y])/B) for y in Y]
                b=eta[x*n+g]
                lower=b
                for j,(mask,w) in enumerate(SE):
                    if v[j].hi==0: continue
                    r=I(rr[x][g][j])
                    assert r>=0
                    lam=v[j]*(P*wt(w)+R*wt((g^w)&mask)+J*wt(mask)).exp()
                    t=lam*r.power(d)
                    lower-=d*t*r
                    for y in Y:
                        if y&mask==w: cost[y]+=(1+d)*t
                for y in Y:
                    lam=u[y]*(P*wt(y)+R*wt(g^y)+J*m).exp()
                    a=(b-cost[y]).pluspart()
                    lower-=d/(1+d)*a*(a/((1+d)*lam)).power(1/d)
                row.append(lower)
            V.append(lower_min(row))
        val=-A*logsum(-x/A for x in V)-sum(u)-sum(v)
        print(label,val)
        vals.append(val)
    # Low branch inverse binary entropy. Logs here are natural.
    log2=I(2).log()
    dlo,dhi=I('.11002786443835'),I('.11002786443837')
    assert h(dlo)<log2/2<h(dhi)
    c=lower_min(vals)
    gamma=(log2+c-J-P*span(dlo,dhi))/(P+l+R)
    print('min local value',c,'baseline',J)
    print('unrestricted two-probe lower-bound expression',gamma)
    return gamma

if __name__=="__main__":
    path=sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("sub.json")
    ans=verify(path)
    if len(sys.argv)==1: assert ans>I(".0631256")

