"""Adaptive suffix machine attaining the exact one-bit post-read floor.

Static values: h = (1-2*theta)/3 and A = sqrt(1+h*h).
Stored answer for sign z: z*(1+A)*q_j/8.
Stored command for slope r: (1,r)/sqrt(1+r*r).
No numeric square root is evaluated in this certificate.
"""
import argparse
from collections import deque
from fractions import Fraction as F
import json


def depth(h):
    if not 0<h<=F(1,3):
        raise ValueError("This construction uses 0 < h <= 1/3.")
    n = 1
    while 8>h*4**n:
        n += 1
    return n


def run_length(w,n):
    ell = 0
    for c in reversed(w):
        if c!=w[-1] or ell==2*n:
            break
        ell += 1
    return ell


def trim(w,n):
    ell = run_length(w,n)
    return w[-(n+(ell+1)//2):]


def coords(w,n):
    c = F(0)
    for b in w:
        c = (c + (3 if b else -3))/4
    ell = run_length(w,n)
    radius = F(1,4**len(w)) if ell and len(w)==n+(ell+1)//2 else F(0)
    u = c if ell<2*n else F(1 if w[-1] else -1)
    return c-radius,c+radius,u


def normal_form(theta):
    if not F(0)<=theta<F(1,2):
        raise ValueError("Use 0 <= theta < 1/2. For theta = 1/2 one early name is exact.")
    h = (1-2*theta)/3
    n = depth(h)
    return h,n,6*2**n-5


def build(theta):
    h,n,total = normal_form(theta)
    indices = {():0}
    q = deque([()])
    rows = []
    while q:
        w = q.popleft()
        assert indices[w]==len(rows)
        lo,hi,u = coords(w,n)
        targets = []
        for b in (0,1):
            v = trim(w+(b,),n)
            if v not in indices:
                indices[v]=len(indices)
                q.append(v)
            targets.append(indices[v])
        rows.append({"suffix":"".join(map(str,w)),"range":[str(lo),str(hi)],
                     "slope":str(h*u),"step":targets})
    assert total==len(rows)
    return {"theta":str(theta),"h":str(h),"n":n,"A_squared":str(1+h*h),
            "initial":0,"pre":rows,"post":[-1,1],
            "command":"(1,slope)/sqrt(1+slope^2)",
            "estimate":"sign*(1+A)*(3/5,4/5)[query]/8",
            "worst_excess":"(A-1)^2/128"}


def passes(y,r,H):
    # For H = 1+h^2, test (1+y^2+sqrt(H))*sqrt(1+r^2)
    # <= (1+sqrt(H))*(1+y*r). All factors are positive on the domain.
    assert -F(1,3)<=y<=F(1,3) and -F(1,3)<=r<=F(1,3) and H>=1
    c = (1+H)*(1+y*r)**2-(1+r*r)*((1+y*y)**2+H)
    t = 2*(y-r)**2
    return c>=0 and c*c>=H*t*t


def verify(table):
    rows = table["pre"]
    H = F(table["A_squared"])
    h = F(table["h"])
    assert H==1+h*h
    assert rows[table["initial"]]["range"]==["0","0"]
    reachable = {table["initial"]}
    pending = list(reachable)
    while pending:
        a = pending.pop()
        for b in rows[a]["step"]:
            if b not in reachable:
                reachable.add(b)
                pending.append(b)
    assert reachable==set(range(len(rows)))
    exact_ends = set()
    n = table["n"]
    by_run = [0]*(2*n+1)
    for row in rows:
        lo,hi = map(F,row["range"])
        assert -1<=lo<=hi<=1
        r = F(row["slope"])
        w = tuple(map(int,row["suffix"]))
        ell = run_length(w,n)
        by_run[ell]+=1
        for x in lo,hi:
            assert passes(h*x,r,H)
            if x in (-1,0,1):
                assert r==h*x
                exact_ends.add(x)
        for b,j in enumerate(row["step"]):
            L,R = map(F,rows[j]["range"])
            t = (2*b-1)*3
            assert 4*L<=lo+t<=hi+t<=4*R
    assert exact_ends=={-1,0,1}
    assert by_run==[1]+[2**(n+1-ell//2) for ell in range(1,2*n+1)]
    return by_run


def check():
    results = []
    for h in (F(1,3),F(1,6),F(1,8),F(1,12),F(1,48),F(1,192),F(1,512),
              F(1,768),F(1,3072),F(1,12288)):
        table = build((1-3*h)/2)
        result = verify(table)
        results.append([str(h),table["n"],len(table["pre"]),max(len(t["suffix"])
                         for t in table["pre"]),result])
    return results


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--theta",type=F,default=F(1,4))
    p.add_argument("--sizes",action="store_true")
    args=p.parse_args()
    if args.sizes:
        h,n,total = normal_form(args.theta)
        ans={"h":str(h),"n":n,"pre_size":total,"A_squared":str(1+h*h),
             "post_size":2,"worst_excess":"(A-1)^2/128"}
    else:
        ans=build(args.theta)
        verify(ans)
    print(json.dumps(ans,sort_keys=True,indent=2))
