#!/usr/bin/env python3
"""Independent finite checks. No file access, imports outside stdlib or random sampling."""
from math import lcm
from itertools import product
from fractions import Fraction as F
from collections import Counter

def par(x): return x.bit_count() & 1
def pm(b): return 1-2*b
def zeta(s,x): return pm(par(s & x))
def bend(x,d): return par(x & (x>>1) & ((4**d-1)//3))
def check(x):
    if not x: raise AssertionError

def response(a,c,j,g,s,x,h):
    return c ^ h ^ par(s & x) ^ (g & ((a>>j)&1))

def joint_law(d,n,g,s):
    # Conditional U emission: signed correlation 1/2. Positive integer masses
    # before the common normalizer. Hold U fixed as part of every audit key.
    law = Counter()
    for a,c,blocks,j,y,u in product(range(2**n),range(2),product(range(8),repeat=d),
                                 range(n),range(2),range(2)):
        x = sum((v & 3) << (2*i) for i,v in enumerate(blocks))
        h = sum(v >> 2 for v in blocks) & 1
        f = y ^ response(a,c,j,g,s,x,h)
        law[(a,c),*blocks,(j,y),u] += 3 if u==f else 1
    return law

def project(law,i):
    return reduce_counter((k[:i]+k[i+1:],v) for k,v in law.items())

def reduce_counter(it):
    o=Counter()
    for k,v in it:o[k]+=v
    return o

def physical():
    for d in [1,2]:
        n=2; N=4**d
        laws=[joint_law(d,n,g,s) for g in [0,1] for s in range(N)]
        den=4*(2**n)*2*(8**d)*n*2
        check(all(sum(l.values())==den for l in laws))
        ref=[project(laws[0],k) for k in range(d+2)]
        check(all(project(l,k)==ref[k] for l in laws for k in range(d+2)))
        distinct=len(set(tuple(l.values()) for l in laws))
        check(distinct==2*N)
        # Pairwise disagreements for all masks/worlds in the uniform raw law.
        fns=[[response(a,c,j,g,s,x,h) for a,c,j,x,h in
              product(range(2**n),range(2),range(n),range(N),range(2))]
             for g in range(2) for s in range(N)]
        for i in range(2*N):
            for j in range(i):
                check(2*sum(a!=b for a,b in zip(fns[i],fns[j]))==len(fns[i]))
        print(f"d={d}: {distinct} distinct laws; {(d+2)*2*N} exact one-read deletions agree; "
              f"{len(laws[0])} U-side atoms/law; all canonical pairs differ on 1/2.")
    for d in range(1,6):
        # Conditional on all cues zero (by symmetry); all route plans.
        k=d+1; beta=F(3,4)**k
        quality=[]
        for a in range(1<<k):
            actual=sum(F(3**(k-w.bit_count()),4**k)*(F(3,4)-beta/8+F(a==w,8))
                       for w in range(1<<k))
            check(actual==F(3,4)-beta*(1-F(1,3**a.bit_count()))/8)
            quality.append(actual)
        check(quality[0]==F(3,4) and max(quality[1:])==F(3,4)-beta/12)
    print("V beacon kernel: explicit sums for 2..6 routes; unique cue-following optimum 3/4.")
    for n in [2,3,5]:
        for d in [1,3]:
            for g in range(2):
                for s in range(4**d):
                    states={(z,tuple(response(a,c,j,g,s,0,0) for j in range(n)))
                            for z,a,c in product(range(2),range(1<<n),range(2))}
                    expected=2*(2**n if g else 2)
                    check(len(states)==expected)
                    for i in range(d):
                        states={(z,tuple(v ^ h ^ par((s>>(2*i))&pair) for v in row))
                                for _,row in states for z,h,pair in product(range(2),range(2),range(4))}
                        check(len(states)==expected)
        print(f"n={n}: old and every preterminal layer; easy=4 hard={2**(n+1)} labels.")

def fwht(a):
    a=a[:]; h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for j in range(i,i+h): a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return a

def frame(d,T,full=False):
    # Distinct deterministic channel messages, no reliance on a bent formula.
    N=4**d
    cells={}
    for x,h in product(range(N),range(2)):
        o=T(x,h)
        if o not in cells: cells[o]=[0,[0]*N]
        cells[o][0]+=1; cells[o][1][x]+=pm(h)
    rows=[(n,fwht(v)) for n,v in cells.values()]
    L=lcm(*(n for n,_ in rows)); den=2*N*L
    diag=[sum((L//n)*v[s]*v[s] for n,v in rows) for s in range(N)]
    check(2*sum(diag)<=len(rows)*den)
    check(max(diag)<=den)
    if not full:return [F(e,den) for e in diag]
    G=[[sum((L//n)*v[s]*v[t] for n,v in rows) for t in range(N)] for s in range(N)]
    check(diag==[G[i][i] for i in range(N)])
    check(sum(z*z for r in G for z in r) <= sum(diag)*den)
    check(all(2*abs(G[i][j])<=diag[i]+diag[j] for i in range(N) for j in range(N)))
    return [[F(z,den) for z in r] for r in G]

def check_channel():
    best = F(0); count=0
    for truthtable in range(256):
        G=frame(1,lambda x,h:(truthtable>>(2*x+h))&1,True)
        m=min(G[i][i] for i in range(4))
        if m>best:best=m;count=0
        if m==best:count+=1
    check(best==F(1,4))
    print(f"All 256 one-bit channels at d=1: best minimum directional energy {best}; {count} optimizers.")
    for d in range(1,6):
        N=4**d; bent=fwht([pm(bend(x,d)) for x in range(N)])
        check(all(v==2**d*pm(bend(i,d)) for i,v in enumerate(bent)))
        for b in range(1,2*d+2):
            B=2**(b-1)
            def T(x,h):return (x%B,h ^ bend(x,d))
            energy=frame(d,T)
            check(all(e==F(B,N) for e in energy))
            if d<=3:
                covered=set()
                for tail in range(N//B):
                    def A(x,h):return (x%B,h ^ par(tail&(x//B)))
                    G=frame(d,A,True)
                    check(all(z==(i==j and i//B==tail) for i,r in enumerate(G) for j,z in enumerate(r)))
                    covered.update(i for i in range(N) if G[i][i])
                check(covered==set(range(N)))
                # Screen for the world by retaining p whole pairs and de-bending them.
                p=(b-1)//2; M=4**p
                for u in range(M):
                    contrasts=fwht([pm(T(x,0)[1]^bend(x%M,p)^par(u&x)) for x in range(N)])
                    for s,v in enumerate(contrasts):
                        check(F(v,N)==(F(pm(bend(s//M,d-p)),2**(d-p)) if s%M==u else 0))
        print(f"d={d}, N={N}: b=1..{2*d+1}, every mask at 2^(b-1)/N;"
              + (" every affine partition and classifier spike verified." if d<=3 else " exact Walsh replay."))

def mixture():
    # Directly integrate the two-trial likelihood product under fair U.
    # Compare the independent uncompressed lift against the retained-cell Gram.
    d=2; N=4**d
    channels=[lambda x,h:(h^bend(x,d),x%2),lambda x,h:(h^par(11&x),x%4),
              lambda x,h:(7*x*x+3*x+h*(2*x+1))%5]
    Gs=[frame(d,A,True) for A in channels]
    r=F(1,2); R=r*r
    for g in range(2):
        # Physical side information is held fixed at opposite address bits.
        tables=[]
        for t,A in enumerate(channels[:2]):
            groups={}
            for x,h in product(range(N),range(2)):
                groups.setdefault(A(x,h),[]).append((x,h))
            tab=[]
            for atoms in groups.values():
                mu=[F(sum(pm(h)*zeta(s,x) for x,h in atoms),len(atoms)) for s in range(N)]
                for ell in [1,-1]:
                    tab.append((F(len(atoms),4*N),[1+r*ell*pm(g&t)*e for e in mu]))
            tables.append(tab)
        for indices in [range(N),range(3,11),[2,9,11]]:
            w=F(1,len(indices))
            mass=sum(p*q*(w*sum(a[i]*b[i] for i in indices)-1)**2
                     for p,a in tables[0] for q,b in tables[1])
            calc=w*w*sum((1+R*Gs[0][i][j])*(1+R*Gs[1][i][j])-1 for i in indices for j in indices)
            check(mass==calc)
            print(f"world={g}, {len(indices)} light masks: chi-squared = {mass}.")
    # A skewed nonlinear message has negative off-diagonals: no diagonal shortcut.
    check(any(v<0 for row in Gs[2] for v in row))
    print("An asymmetric 5-message channel has negative Gram cross terms, as allowed.")

if __name__=='__main__':
    physical();check_channel();mixture()
    print('PASS: exact integer and rational finite audits only; no empirical or asymptotic inference.')
