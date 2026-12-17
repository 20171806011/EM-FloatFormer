"""Exact three-task resource audit. No assumed correlation or Pareto profile shape."""
from fractions import Fraction as F
from itertools import product,combinations

X=list(product(range(2),repeat=2))
BITS=range(2)
E=F(1,8)
P=F(1,4)
W=(F(2,5),F(2,5),F(1,5))
UA=(0,0,1)
UB=(0,1,1)
ENC=list(product(BITS,repeat=4))
DECS=list(product(BITS,repeat=2))
A=1-F(1,2)
READ=1-P
BASE=F(1,2)

def noisy(p,record):
    return tuple(v^n for v,n in zip(record,p))

def prior_flip(pattern,p):
    return p**sum(pattern)*(1-p)**(len(pattern)-sum(pattern))

def mem_profile(f,decoders,world):
    out=[F(0)]*3
    for k,x in enumerate(X):
        z=f[k]
        for e in product(BITS,repeat=3):
            ys=noisy(e,tuple(x[j] for j in world))
            w=prior_flip(e,E)/4
            for i,t in enumerate(ys):
                if decoders[i][z]==t: out[i]+=w
    return tuple(out)

def mem_best(f,world):
    return tuple(max(mem_profile(f,[d]*3,world)[i] for d in DECS) for i in range(3))

def read_score(world,i,j,d):
    score=F(0)
    for x,e,r in product(X,product(BITS,repeat=3),BITS):
        ys=noisy(e,tuple(x[l] for l in world))
        score+=prior_flip(e,E)*prior_flip([r],P)*(d[ys[j]^r]==ys[i])/4
    return score

def dot(p,w):
    return sum(x*y for x,y in zip(p,w))

def frontier(points):
    return {p for p in points if not any(q!=p and all(x<=y for x,y in zip(p,q)) for q in points)}

def minimax2(points):
    # Convex combinations of all policies. The equal-risk line meets the polygon
    # boundary at an edge or a vertex, so all pairs are sufficient for this audit.
    allp=list(points)
    for a,b in combinations(points,2):
        da=a[0]-a[1]
        db=b[0]-b[1]
        if da!=db:
            t=db/(db-da)
            if 0<=t<=1: allp.append(tuple(t*x+(1-t)*y for x,y in zip(a,b)))
    return min(max(x) for x in allp)

def main():
    pa=[mem_best(f,UA) for f in ENC]
    pb=[mem_best(f,UB) for f in ENC]
    for g,out,memory in ((UA,pa,F(4,5)),(UB,pb,F(29,40))):
        assert max(sum(p)/3 for p in out)==F(3,4)
        assert max(dot(p,W) for p in out)==memory
        assert [max(p[i] for p in out) for i in range(3)]==[F(7,8)]*3
        assert all(max(read_score(g,i,j,d) for j,d in product(range(3),DECS))==READ
                   for i in range(3))
        same=[(i,j) for i in range(3) for j in range(3) if i!=j and g[i]==g[j]]
        assert all(max(read_score(g,i,j,d) for d in DECS)==F(41,64) for i,j in same)
        print('Pareto-maximal deterministic cache profiles',[[str(v) for v in p] for p in sorted(frontier(out))])
    ideal=(F(4,5),READ)
    best_either=[(ideal[0]-READ,0),(0,READ-F(29,40))]
    blind_assign=[(ideal[0]-dot(a,W),ideal[1]-dot(b,W)) for a,b in zip(pa,pb)]+[(ideal[0]-READ,0)]
    assert minimax2(best_either)==F(1,60)
    assert minimax2(blind_assign)==F(1,30)
    # This one shared decoder, not told the world, attains the needed U-code point.
    fu=tuple(x[0] for x in X)
    decoders=((0,1),(0,1),(0,0))
    assert dot(mem_profile(fu,decoders,UA),W)==F(4,5)
    assert dot(mem_profile(fu,decoders,UB),W)==F(13,20)
    print('16 deterministic shared encoders, 4 per-task decoders and all 3 read menus checked per world.')
    print('Uniform validation: baseline 1/2, cache 3/4, observation 3/4; every individual ceiling 7/8 vs 3/4.')
    print('Deployment (2/5,2/5,1/5): A cache 4/5 > read 3/4; B cache 29/40 < read 3/4.')
    print('Exact minimax regret: selector only 1/60; shared world-blind cache 1/30.')

if __name__=='__main__':
    main()
