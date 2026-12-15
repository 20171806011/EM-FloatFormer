from fractions import Fraction as F
from collections import Counter
from itertools import pairwise
import json

def stop(xs,t):
    return sum((max(x-t,0) for x in xs),F())/len(xs)

def metrics(xs,ys):
    nodes=sorted(set(xs+ys)); a,b=Counter(xs),Counter(ys)
    f=F(); w=F(); g=F(); gs=[g]
    for x,y in pairwise(nodes):
        f+=F(a[x],len(xs))-F(b[x],len(ys))
        w+=abs(f)*(y-x); g+=f*(y-x); gs.append(g)
    assert f+F(a[nodes[-1]],len(xs))-F(b[nodes[-1]],len(ys))==0
    assert g==0
    assert gs==[stop(xs,t)-stop(ys,t) for t in nodes]
    return w, max(map(abs,gs)), max(gs)-min(gs)

def band(n,L=F(1,2)):
    left=(1-L)/2; step=L/n; xs=[]; ys=[]
    for k in range(n+2):
        val=left+(0 if k==0 else L if k==n+1 else (F(k)-F(1,2))*step)
        positive=(k%2==0)
        (xs if positive else ys).extend([val]*(1 if k in (0,n+1) else 2))
    assert len(xs)==len(ys)==n+1 and sum(xs)==sum(ys)==F(n+1,2)
    return xs,ys

def noisy_receipt(xs,e):
    M=len(xs); Y=[]
    for y in range(M):
        pieces=[(F(int(s==y))*(1-e)+e/M) for s in range(M)]
        assert sum(pieces)==1 and all(k>0 for k in pieces)
        masses=[sum((k*(p if i else 1-p)/M for k,p in zip(pieces,xs)),F()) for i in (0,1)]
        assert sum(masses)==F(1,M)
        Y.append(masses[1]*M)
    assert Y==[F(1,2)+(1-e)*(p-F(1,2)) for p in xs]
    return Y

def run():
    checks=0; last=[]
    for n in range(1,65):
        for L in (F(1,2),F(2,3)):
            xs,ys=band(n,L)
            for e in (F(1,10), F(1,3), F(3,4)):
                X,Y=noisy_receipt(xs,e),noisy_receipt(ys,e)
                P=L*(1-e); w,d,o=metrics(X,Y)
                assert w==P/(n+1) and d==P/(2*n*(n+1))
                assert o==(2 if n>=2 else 1)*d
                assert w*w==2*P*d*F(n,n+1) and w*w<=P*o
                checks+=1; last=[str(n),str(P),str(w),str(d),str(o)]
    print(json.dumps(dict(positive_meter_exact_cases=checks,sample_n64=last),sort_keys=True))
if __name__=='__main__':
    run()
