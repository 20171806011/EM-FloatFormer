#!/usr/bin/env python3
"""R304 short segments. Standard Python 3.10+, with assertions.
Run python3 -B cuts.py AFTER python3 -B forest_full.py.
"""
from itertools import product
from pathlib import Path
import json
import forest as c

directory=Path(__file__).resolve().parent
U=json.loads((directory/"forest.json").read_text())["U"]
D,q,r,h,E=c.D,c.q,c.r,c.h,c.E
n,H,J,L=c.n,c.H,c.J,c.L
bits=(0,1)
C=((H,J),(J,H))
def area(f):
    k=len(f)
    # Since the endpoint reverse guesses have not been applied, the
    # exponents of q and r are bounded by 2k+1 and 2k-1, respectively.
    den=D**(2*k-1)*h**(2*k+1)*H**2
    rows=[]
    for xs in product(bits,repeat=k):
        mx=[0]*4
        for gs in product(bits,repeat=k-1):
            a=[[0,0],[0,0]]
            for ys in product(bits,repeat=k+1):
                d=sum(x^((z>>(2*u+v))&1) for x,z,u,v in zip(xs,f,ys,ys[1:]))
                d+=sum(g^v for g,v in zip(gs,ys[1:-1]))
                t=sum(xs)+sum(ys)
                a[ys[0]][ys[-1]]+=q**t*r**d*D**(4*k-t-d)
            for i,j in product(bits,repeat=2):
                z=sum(a[u][v]*C[i][u]*C[v][j] for u,v in product(bits,repeat=2))
                mx[2*i+j]=max(mx[2*i+j],z)
        rows.append(mx)
    return den,rows
def check(f,weights):
    den,rows=area(f)
    assert len(weights)==len(rows)==2**len(f)
    acc={}
    for wit,goal in zip(weights,rows):
        assert all(type(i)==type(j)==type(a)==int and 0<=i<n and 0<=j<n and a>0
                   for i,j,a in wit)
        for u,v in product(bits,repeat=2):
            z=sum(a*c.V[i][u]*c.V[j][v] for i,j,a in wit)
            assert z*den>=goal[2*u+v]*E*L*L
        for i,j,a in wit:
            acc[i,j]=acc.get((i,j),0)+a
    score=max(sum(a*left[i]*right[j] for (i,j),a in acc.items())
              for left,right in product(U,repeat=2))
    assert score<E**3
    return c.ceil(score,E*E)
def contained(f,good):
    return any(f[i:j] in good for i in range(len(f))
               for j in range(i+1,len(f)+1))
def main():
    data=json.loads((directory/"cuts.json").read_text())
    good=set()
    high=[0,0,0]
    for f,w in data:
        f=tuple(f)
        assert 1<=len(f)<=3 and all(x in c.F for x in f) and f not in good
        good.add(f)
        high[len(f)-1]=max(high[len(f)-1],check(f,w))
    for k in range(1,4):
        missing=[f for f in product(c.F,repeat=k) if not contained(f,good)]
        print("length",k,"witnesses",sum(len(f)==k for f in good),
              "upper mass",high[k-1],"/",E,"uncovered",missing)
        if k==3: assert not missing
    print("PASS")
if __name__=="__main__":
    main()
