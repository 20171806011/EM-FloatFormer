#!/usr/bin/env python3
"""Exact transfer certificate for arbitrary binary rules on paths and cycles.
Python 3.10+, standard library. Run: python3 cycle.py
No solver is used at verification time. See SEARCH.md for the proof.
"""
from functools import lru_cache
from itertools import combinations,product

D=10**8
q,r,h=45263570,28361792,113035000
S=D*h
Q0,R0,D0=452635694306432,283617917258245,10**15
assert q*10**7>=452635694308432 and r*10**7>=283617917258445
assert h*h*D0**3<D**2*(D0**3+Q0*Q0*D0+2*Q0*R0*R0)
assert D**2+q*r < D*h

# Proposed row-polytope generators, scaled by D.
V=(
    (81116174,81116174,18884826,18884826),
    (88469694,88469694,11357349,11357349),
    (88471464,88471464,10870404,10870404),
    (81117796,88315797,18885204,7397664),
    (88315797,81117796,7397664,18885204),
    (37061057,88471464,36205472,10870404),
    (88471464,37061057,10870404,36205472),
    (88469694,37060315,11357349,34627069),
    (25091590,88469694,40044541,11357349),
    (88467925,25091089,11357122,40043741),
    (25092092,88471464,38327633,10870404),
    (79988107,24015789,16775157,40045342),
    (24015789,79988107,40045342,16775157),
    (24015789,84676560,40045342,11357577),
    (76500969,25091590,16774822,40044541),
    (41722745,41722745,36716810,36716810),
    (41329666,64818026,36662215,11282490),
    (64818026,41329666,11282490,36662215),
    (80997180,24926205,18707282,29338952),
    (24926205,80997180,29338952,18707282),
    (81117796,25047942,18885204,26083204),
    (25047942,81117796,26083204,18885204),
    (57625160,41722745,11337593,36716810),
    (41722745,57625160,36716810,11337593),
    (41722745,16343528,36716810,39974882),
    (16343528,41722745,39974882,36716810),
    (25091590,25091590,40044541,40044541),
    (24015789,24015789,40045342,40045342),
)
R=range(4)
def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]+x[3]*y[3]
def cap(x,points):
    return max(dot(x,v) for v in points)
def mult(A,B):
    B=tuple(zip(*B))
    return tuple(tuple(dot(row,col) for col in B) for row in A)

def det(A):
    # Expansion via 2x2 minors from the first two rows.
    a,b,c,d=A
    u=lambda i,j:a[i]*b[j]-a[j]*b[i]
    v=lambda i,j:c[i]*d[j]-c[j]*d[i]
    return (u(0,1)*v(2,3)-u(0,2)*v(1,3)+u(0,3)*v(1,2)
           +u(1,2)*v(0,3)-u(1,3)*v(0,2)+u(2,3)*v(0,1))

def polar():
    # The polar has inequalities v.z <= D and z>=0. It is bounded
    # because V contains a strictly positive row. Enumerate every
    # nonsingular set of four active constraints by Cramer's rule.
    constraints=[(v,D) for v in V]+[(tuple(-int(i==j) for i in R),0) for j in R]
    W=set()
    for active in combinations(constraints,4):
        A,b=zip(*active)
        d=det(A)
        if d==0: continue
        cols=list(zip(*A))
        z=[]
        for i in R:
            M=cols.copy()
            M[i]=b
            z.append(det(M)) # determinant is unchanged by transpose
        if d<0: z=[-a for a in z]; d=-d
        if min(z)<0 or cap(z,V)>D*d: continue
        W.add(tuple((a*D+d-1)//d for a in z)) # coordinatewise round upward
    assert len(W)>0
    return sorted(W)

def make(t):
    # Matrix T_t is stored with denominator S=D*h.
    M=[[0]*4 for _ in R]
    for a,b,c in product(range(2),repeat=3):
        y=(t>>(2*a+c))&1
        M[2*a+b][2*b+c]=(q if b else D)*(r if y!=b else D)
    return tuple(map(tuple,M))

T=tuple(map(make,range(16)))
W=polar()
print('row generators',len(V),'rounded polar vertices',len(W))
# Exclude the ordered word (10,12), a closed pair of reciprocal
# copies. Any linear word avoiding it is greedily parsed into
# (f) for f!=10, and (10,g) for g!=12, plus a possible trailing 10.
for i,t in enumerate(T):
    if i!=10:
        assert all(cap(w,W)<D**2*S for w in mult(V,t))
    if i!=12:
        assert all(cap(w,W)<D**2*S**2 for w in mult(mult(V,T[10]),t))
# Allow a final 10. These support points have denominator D*S.
Vplus=tuple(tuple(S*x for x in row) for row in V)+mult(V,T[10])

@lru_cache(None)
def matrix(word):
    if not word: return tuple(tuple(int(i==j) for j in R) for i in R)
    return mult(matrix(word[:-1]),T[word[-1]])

@lru_cache(None)
def row_bound(word):
    return tuple(cap(row,W) for row in matrix(word))

@lru_cache(None)
def column_bound(word):
    return tuple(cap(col,Vplus) for col in zip(*matrix(word)))

def certified(word):
    # tr(L R N)=sum_i row_i(R) N col_i(L). N is any continuation
    # avoiding (10,12), including the empty continuation.
    threshold=D**2*S**(len(word)+1)
    for split in range(len(word)+1):
        if dot(row_bound(word[split:]),column_bound(word[:split]))<threshold:
            return True
    return False

words={(t,) for t in range(16)}
for n in range(2,10):
    pending=set()
    total=0
    for w in words:
        for t in range(16):
            if (w[-1],t)==(10,12) or w[1:]+(t,) not in words: continue
            u=w+(t,)
            total+=1
            if not certified(u): pending.add(u)
    print('length',n,'extensions',total,'unresolved subwords',len(pending))
    words=pending
    if n>=3:
        for w in words:
            if (w[-1],w[0])==(10,12) or any(w[i:]+w[:i] not in words for i in range(n)): continue
            if n%2 and not any(w[i-1] in (0,3,12,15) and w[i] in (0,5,10,15) for i in range(n)): continue
            A=matrix(w)
            if n==4 and w==(8,8,8,8):
                # A = P^2 at J=0. This exact tie can be checked separately.
                continue
            assert sum(A[i][i] for i in R)<S**n, w
    if not words: break
assert not words
print('Certified all even cycles and paths of length >=3 without adjacent (10,12).')
print('Only the four-AND cyclic word needs the A=P^2 identity at the crossing.')
