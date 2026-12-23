"""Repeated high controls. Run: python3 -B repeat.py bivariate.json
Uses bivariate_verify.py from the preceding certificate.
"""
import sys,json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from collections import Counter
import bivariate_verify as root
if not __debug__:raise RuntimeError("enable assertions")
bit=root.bit;pc=int.bit_count
F=10**7;V=10**12;B=10**6
q=4526357;r=2836180;c=11303531
# target per query R, c1 <= c*R
R=Q(4999,5000)
c1=c*R.numerator//R.denominator
lo=1283755;hi=15959350;rl=2836178
L=F*F+q*r;M=F*(q+r);N=c1*F
assert 0<M<L<N
full=(1,2,4,6,7,8,9,11,13,14)
A=(943340,480440,943340,480440,990386,362439,857348,641205,843309,677546)
unit=(884680,400438);single=(782658,354259,160351)
cap=(0,782670,354270,898000,354270,898000,580000,1008550,
     160370,823000,417000,935200,417000,935200,640200,B)
def previous(path):
    obj=json.loads(open(path,"rb").read())
    W=root.verify(obj)
    T=root.singles(root.freeze(obj[0]),[0]*4)
    assert root.qh*F<=q and root.rh*F<=r and root.cl*F>=c
    assert root.rl*F>=rl and root.ql*root.rl*F>=lo and root.qh*F<=hi*root.rl
    assert all(root.qh**i*B<=x*root.cl for i,x in enumerate(unit))
    assert all(root.qh**i*B<=x*root.cl**2 for i,x in enumerate(single))
    assert all(max(a[3+i]for a in T.values())*B<=x*root.D for i,x in enumerate((916891,506090)))
    assert all(max(t[i]for t in W.values())*B<=x*root.D for i,x in enumerate(A))
    assert root.HVAL==(2,4,8,6,14) and root.DIR[3:5]==((10**8,28361790),(28361790,10**8))
def constraints():
    # Each row a,b,c,d,e means a P00+...+d P11 <= e.
    def row(t,e):return tuple(t)+(e,)
    rows=[(1,1,1,1,1)]
    for j in range(4):
        rows.append(row((B*int(k==j)for k in range(4)),single[pc(j)]))
    for j in range(2):
        for u in range(2):
            rows.append(row((B*int(bit(k,j)==u)for k in range(4)),unit[u]))
        for a in range(4):
            if bit(a,j):continue
            b=a|(1<<j)
            rows.append(row((lo*(k==a)-F*(k==b)for k in range(4)),0))
            rows.append(row((F*(k==b)-hi*(k==a)for k in range(4)),0))
    for j,m in enumerate((2,4,8,6,14,10,12)):
        for b in range(2):
            z=A[2*j+b] if j<5 else (916891,506090)[b]
            rows.append(row((F if bit(m,k)==b else rl for k in range(4)),z*(F//B)))
    return rows
def det4(a,b,c,d):
    p0,p1,p2,p3,p4,p5=(a[i]*b[j]-a[j]*b[i]for i,j in combinations(range(4),2))
    return (p0*(c[2]*d[3]-c[3]*d[2])-p1*(c[1]*d[3]-c[3]*d[1])
           +p2*(c[1]*d[2]-c[2]*d[1])+p3*(c[0]*d[3]-c[3]*d[0])
           -p4*(c[0]*d[2]-c[2]*d[0])+p5*(c[0]*d[1]-c[1]*d[0]))
def vertices(rows):
    verts=set()
    for sel in combinations(rows,4):
        den=det4(*sel)
        if not den:continue
        num=tuple(det4(*(r[:i]+(r[4],)+r[i+1:]for r in sel))for i in range(4))
        if den<0:num=tuple(-x for x in num);den=-den
        x,y,z,w=num
        if min(num)<0:continue
        if any(a*x+b*y+d*z+e*w>den*t for a,b,d,e,t in rows):continue
        verts.add(tuple((V*b+den-1)//den for b in num))
    return tuple(verts)

def audit():
    rows=constraints();pts=vertices(rows)
    print('constraints and vertices',len(rows),len(pts))
    assert (0,0,0,0) in pts and len(pts)>1
    @lru_cache(None)
    def support(s,d):
        # d is a Hamming distance vector. numerator has scale V*F**max(d)
        u=max(d)
        a,b,e,h=(r**t*F**(u-t) if bit(s,j)else 0 for j,t in enumerate(d))
        return max(a*x+b*y+e*z+h*w for x,y,z,w in pts)
    def price(s,G):
        k=len(G)
        words=tuple(sum(bit(m,j)<<i for i,m in enumerate(G))for j in range(4))
        num=0
        for y in range(1<<k):
            t=pc(y)
            d=tuple(pc(z^y)for z in words)
            num+=q**t*F**(k-t)*support(s,d)*F**(k-max(d))
        den=N**k*V
        return (num*B+den-1)//den
    def prune(s,H):
        d={}
        for j in range(4):
            if bit(s,j):
                g=tuple(bit(m,j)for m in H)
                d[g]=d.get(g,0)|(1<<j)
        assert len(d)>1 and all(t<s for t in d.values())
        return sum(L**(len(g)-sum(g))*M**sum(g)*cap[t]for g,t in d.items())<=cap[s]*N**len(H)
    cases=Counter();checked=Counter();exceptions={}
    for s in range(1,16):
        assert s==15 or price(s,())<=cap[s]
        letters=tuple(sorted({h&s for h in range(1,15)}-{0,s}))
        prev={()}
        while prev:
            curr=set()
            for g in sorted(prev):
                for m in letters:
                    if g and m<g[-1]:continue
                    h=g+(m,)
                    if any(h[:i]+h[i+1:]not in prev for i in range(len(h))):continue
                    cases[s]+=1
                    if prune(s,h):continue
                    checked[s]+=1;curr.add(h)
                    p=price(s,h)
                    if p>cap[s]:
                        assert s==15,(s,h,p)
                        exceptions[h]=p
            prev=curr
    print('considered after subset test',sum(cases.values()),'priced',sum(checked.values()),'full support priced',checked[15])
    print('support cache',support.cache_info())
    for full_only in (False,True):
        E={g:p for g,p in exceptions.items()if not full_only or all(m in full for m in g)}
        print('two essential only',full_only,'exception counts',sorted(Counter(map(len,E)).items()))
        print('exceptions size>=2',sorted((g,p)for g,p in E.items()if len(g)>=2))
    print('largest pointwise factor before R**k',max(exceptions.values()),max(exceptions,key=exceptions.get))
    assert all(len(h)<=9 for h in exceptions)
    return exceptions
if __name__=="__main__":
    previous(sys.argv[1])
    audit()
