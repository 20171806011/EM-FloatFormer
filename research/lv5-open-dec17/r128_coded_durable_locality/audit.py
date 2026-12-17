from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
import json

def law(m,r,p):
    return sum(comb(m,j)*p**(m-j)*(1-p)**j for j in range(r,m+1))
def rank(rows, p=17):
    a=[list(row) for row in rows]
    s=0
    for c in range(len(a[0]) if a else 0):
        q=next((q for q in range(s,len(a)) if a[q][c]%p),None)
        if q is None: continue
        a[s],a[q]=a[q],a[s]
        a[s]=[z*pow(a[s][c],-1,p)%p for z in a[s]]
        for j in range(s+1,len(a)):
            a[j]=[(x-a[j][c]*y)%p for x,y in zip(a[j],a[s])]
        s+=1
    return s
def evaluator(n,rows,p,r,target=0,one=False):
    # Mask tracks actual queried address flags only; no future mask table.
    @cache
    def v(good,bad,known,r):
        unresolved=[i for i in range(n) if not (good>>i&1)]
        A=[[rows[j][i] for i in unresolved] for j in known]
        A_no=[[rows[j][i] for i in unresolved if i!=target] for j in known]
        if rank(A)>rank(A_no): return F(1)
        if r<=0: return F(0)
        opts=[F(0)]
        for i in range(n):
            if (good|bad)>>i&1: continue
            opts.append((1-p)*v(good|1<<i,bad,known,r-1)+p*v(good,bad|1<<i,known,r-1))
        if not one or not known:
            for j in range(len(rows)):
                if j not in known: opts.append(v(good,bad,tuple(sorted(known+(j,))),r-1))
        return max(opts)
    return v(0,1<<target,(),r-1)
def md(n,k): return [[pow((n+j-i)%17,-1,17) for i in range(n)] for j in range(k)]
checks=0
for n in range(1,6):
    for k in range(1,min(3,n)+1):
        A=md(n,k)
        for r in range(1,n+k+2):
            p=F(1,4)
            upper=law(min(n-1,n-k+r-n-1),n-k,p) if r>=n+1 else F(0)
            assert evaluator(n,A,p,r)==upper
            checks+=1
local_checks=0
for m in range(1,5):
    p=F(1,2)
    for supports in product(range(1,1<<m),repeat=2):
        A=[[a>>i&1 for i in range(m)] for a in supports]
        for r in (2,3):
            widths=[s.bit_count() for s in supports]
            bound=sum(h*(1-p)**(h-1) for h in widths if h<=r-1)/m
            actual=sum(evaluator(m,A,p,r,q,True) for q in range(m))/m
            assert actual<=bound
            if not supports[0]&supports[1]: assert actual==bound
            local_checks+=1
p=F(1,4)
A=[[1,1,1,0,0,0],[0,0,0,1,1,1]]
G=md(6,2)
values=[1-p+p*evaluator(6,A,p,4,0,True)]+[1-p+p*evaluator(6,G,p,r) for r in (4,7,8)]
assert values==[F(57,64),F(3,4),F(849,1024),F(465,512)]
print(json.dumps({'global_DP_checks':checks,'one_parity_layout_checks':local_checks,
 'local_R4_global_R4_R7_R8':list(map(str,values))},indent=2))
