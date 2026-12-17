"""Exact finite shelf of crossover receipts; stdlib only; no meter or workload."""
from fractions import Fraction as F
from itertools import combinations

C = ((-1,1,0,0,0),(0,0,-1,1,0),(-1,0,0,1,0))
NAMES = ("common-A", "common-B", "sustained")
OPT = ((F(21,5),F(13,5)),(F(24,5),F(12,5)))

def transpose(x): return list(zip(*x))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(a,q): return tuple(q*x for x in a)
def dec(x): return tuple(b-a for a,b in zip(x,x[1:]))
def cumulative_weights(w): return (-w[0],*tuple(a-b for a,b in zip(w,w[1:])),w[-1])
def penalty(w): return sum(map(abs,cumulative_weights(w))),sum(map(abs,w))

def param_solve(A,b):
    M=[list(map(F,r))+[F(y)] for r,y in zip(A,b)]
    n=len(M[0])-1; L=len(M); ks=[]
    for j in range(n):
        p=next((i for i in range(len(ks),L) if M[i][j]),None)
        if p is None: continue
        i=len(ks); ks.append(j)
        M[i],M[p]=M[p],M[i]
        M[i]=[v/M[i][j] for v in M[i]]
        for k in range(L):
            if k!=i:
                M[k]=[u-M[k][j]*v for u,v in zip(M[k],M[i])]
    if any(not any(r[:n]) and r[n] for r in M):
        return None
    p=[F(0)]*n
    for i,j in enumerate(ks): p[j]=M[i][n]
    null=[]
    for k in set(range(n))-set(ks):
        q=[F(0)]*n; q[k]=F(1)
        for i,j in enumerate(ks): q[j]=-M[i][k]
        null.append(tuple(q))
    return tuple(p),null

def coefficient_lines(G,c):
    a,[b]=param_solve(transpose(G),c)
    vv=(*a,*cumulative_weights(a)); tt=(*b,*cumulative_weights(b))
    ks={-m/n for m,n in zip(vv,tt) if n}
    assert ks
    choices=[]
    for t in sorted(ks):
        w=add(a,scale(b,t))
        assert tuple(dot(row,w) for row in transpose(G))==tuple(c)
        choices.append((penalty(w),w))
    return choices

def gmat(s,p='A'):
    edges=list(zip(p+s,s))
    return [tuple(int(e==c) for c in [('A','A'),('A','B'),('B','A'),('B','B')])+(i,)
            for i,e in enumerate(edges)]

def orders(m):
    for b in combinations(range(2*m),m):
        yield ''.join('B' if i in b else 'A' for i in range(2*m))

def dominates_all(line, left, right, switch):
    a,b=line
    return a>=left[0] and b>=right[1] and a+switch*b>=left[0]+switch*left[1]

def exact_grid_fixture():
    # One three-contrast reference stays fixed; opposite exact hidden
    # parts plus cumulative and residual offsets quantize to one line.
    G=gmat('ABBBAA')
    target=C[1]
    cases=0
    for eta,rho in ((F(1,2),F(1)),(F(1,2),F(3)),(F(1),F(3)),(F(1),F(0))):
        if rho<=3*eta:
            x=-(2*eta+rho)/5
            e=(eta,-eta,-eta,x,eta,-eta,eta)
            r=(-rho,0,rho,rho,-rho,rho)
            radius=(21*eta+13*rho)/5
        else:
            v=(6*eta+3*rho)/5
            e=(eta,-eta,-eta,-eta,eta,-eta,eta)
            r=(-rho,0,v,rho,-rho,rho)
            radius=(24*eta+12*rho)/5
        assert max(map(abs,e))<=eta and max(map(abs,r))<=rho
        h,free=param_solve(G,add(dec(e),r))
        assert not free and dot(target,h)==radius
        # Scale interior for deterministic nearest (ties play no role).
        eta2=2*eta
        round_grid=lambda x: ((x/eta2+F(1,2)).numerator//(x/eta2+F(1,2)).denominator)*eta2
        M=20*eta2
        for k in (F(1,2),F(3,4),F(99,100)):
            for sign in [-1,1]:
                c=[sign*k*e[0]]
                for row,ri in zip(G,r):
                    c.append(c[-1]+M+sign*k*(dot(row,h)-ri))
                assert all(y>x for x,y in zip(c,c[1:]))
                assert list(map(round_grid,c))==[i*M for i in range(7)]
                assert abs(dot(target,scale(h,sign*k)))==k*radius
                cases+=1
    return cases

def main():
    tested=0
    print("six slots, preceding A: structurally feasible; target proving global competitive lower")
    for s in sorted(orders(3)):
        mat=gmat(s)
        if any(sum(row)==0 for row in transpose(mat)[:4]):
            assert any(param_solve(transpose(mat),t) is None for t in C)
            print(s,"not identified")
            continue
        alternatives=[coefficient_lines(mat,c) for c in C]
        valid=[]
        for j,c in enumerate(alternatives):
            tested+=len(c)
            if all(dominates_all(L,*OPT,3) for L,w in c):
                valid.append(NAMES[j])
        assert valid
        print(s,valid[0])
        if s=='ABBBAA':
            a,b,c=alternatives
            assert ((F(4),F(2)),tuple(map(F,(-F(4,5),1,0,0,0,-F(1,5))))) in a
            assert all(any(L==bound for L,w in b) for bound in OPT)
            assert ((F(3),F(2)),(-F(1,2),F(0),F(1,2),F(1,2),F(0),-F(1,2))) in c
            assert all(dominates_all(line,*OPT,3) for line,w in b)
    print("exact six-slot contrast breakpoints",tested)
    assert param_solve(transpose(gmat('AABBA')),C[2]) is not None
    assert all(param_solve(transpose(gmat('AABBA')),c) is not None for c in C)
    # All four-slot balanced orders from a certified reset to A at
    # each exposure. Same elapsed clock, two transition channels only.
    count=0
    for s in orders(2):
        G=[(1,i,int(a=='B')) for i,a in enumerate(s)]
        lines=coefficient_lines(G,(0,0,1))
        assert all(a>=3 and b>=2 for (a,b),w in lines)
        if s=='ABBA':
            assert ((F(3),F(2)),(-F(1,2),F(1,2),F(1,2),-F(1,2))) in lines
        count+=len(lines)
    print("exact four-reset-slot contrast breakpoints",count)
    # Four slots, no per-slot reset: exactly the same joules at every
    # time but both signs of conditional/sustained effects are possible.
    GG=gmat('ABBA')
    A=(100,98,100,98,0)
    for B in [(100,101,109,104,-3),(100,95,91,92,3)]:
        assert [dot(row,A) for row in GG]==[dot(row,B) for row in GG]==[100,98,98,100]
        assert dot(A,C[0])+dot(A,C[1])==dot(B,C[0])+dot(B,C[1])==-4
    assert dot((100,101,109,104,-3),C[0])==1
    assert dot((100,101,109,104,-3),C[2])==4
    print("actual fixed-grid synthetic shared-counter records",exact_grid_fixture())
    print("optimal uniform 6-slot radius min((21eta+13rho)/5,(24eta+12rho)/5)")
    print("reset ABBA common-state 3eta+2rho; no measured joules")

if __name__=="__main__":
    main()
