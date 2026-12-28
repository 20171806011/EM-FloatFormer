#!/usr/bin/env python3
"""Independent abstract-graph/M1/M2 exact checks. Python 3 stdlib, no data or network."""
from itertools import combinations, permutations, product
from collections import Counter
from math import isqrt, prod, gcd
import csv, json, sys
from fractions import Fraction as Q

V=tuple(range(4)); E=tuple(combinations(V,2))
TRI=tuple(combinations(V,3))
QUAD=((0,1,2,3),(0,1,3,2),(0,2,1,3))
ALL=TRI+QUAD
ONE=(1,0); ZERO=(0,0); I=(0,1)
U=(ONE,I,(-1,0),(0,-1))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sc(n,x): return (n*x[0],n*x[1])
def cj(x): return (x[0],-x[1])
def n2(x): return x[0]**2+x[1]**2
def gprod(g):
    a=ONE
    for x in g: a=mul(a,x)
    return a
def gsum(g):
    a=ZERO
    for x in g: a=add(a,x)
    return a
def ip(x,y): return gsum(mul(cj(a),b) for a,b in zip(x,y))
def signed_cycles(c): return list(zip(c,c[1:]+c[:1]))
def edge(i,j): return tuple(sorted((i,j)))
def exists(edges,c): return all(edge(i,j) in edges for i,j in signed_cycles(c))
def phase(d,c,q): return sum((1 if i<j else -1)*d[edge(i,j)] for i,j in signed_cycles(c))%q
def perm_sign(p): return (-1)**sum(x>y for x,y in combinations(p,2))
def det(M):
    return gsum(sc(perm_sign(p),gprod(M[i][j] for i,j in enumerate(p))) for p in permutations(range(len(M))))
def principal(M,s): return [[M[i][j] for j in s] for i in s]
def pin(M,s): return [[add(v,ONE) if i==j and i in s else v for j,v in enumerate(row)] for i,row in enumerate(M)]
def W(M,c): return gprod(M[i][j] for i,j in signed_cycles(c))
def allsets(v): return [s for n in range(len(v)+1) for s in combinations(v,n)]
def gram_graph(edges,ph=None,diag=19,weighted=True):
    M=[[ZERO for j in V] for i in V]
    for i in V: M[i][i]=(diag,0)
    for i,j in edges:
        z=U[(i+2*j+1 if ph is None else ph[i,j])%4]
        M[i][j]=sc(1+(i+2*j)%3 if weighted else 1,z);M[j][i]=cj(M[i][j])
    return M
def forest_rank(edges):
    # connectivity by direct breadth expansion, independent of holonomy tests
    todo=set(V);c=0
    while todo:
        cur={todo.pop()}; seen=set(cur)
        while cur:
            new={j for i in cur for j in todo if edge(i,j) in edges}
            todo-=new;seen|=new;cur=new
        c+=1
    return len(edges)-4+c
def adj(M):
    n=len(M)
    return [[sc((-1)**(i+j),det([[M[r][k] for k in range(n) if k!=i]
                      for r in range(n) if r!=j])) for j in range(n)] for i in range(n)]
def real(z): assert z[1]==0; return z[0]
def pin_reconstruct(M):
    L=real(det(M)); assert L>0
    ls={i:real(det(pin(M,[i]))) for i in V}
    C=[[0 for i in V] for j in V] # integer C = L * |G^{-1}|
    for i in V: C[i][i]=ls[i]-L
    for i,j in E:
        x=ls[i]*ls[j]-L*real(det(pin(M,[i,j])))
        a=isqrt(x);assert a*a==x; C[i][j]=C[j][i]=a
    A=[[(x,0) for x in row] for row in C]
    d=real(det(A));co=adj(A)
    for i in V:
        for j in V:
            b=Q(real(co[i][j])*L,d)
            assert b*b==n2(M[i][j]) and (b<0 if (i!=j and M[i][j]!=ZERO) else b>=0)
def audit():
    counts=Counter(); table=[]; groups=Counter()
    for mask in range(64):
        es=tuple(e for k,e in enumerate(E) if (mask>>k)&1)
        beta=forest_rank(es); tr=tuple(c for c in TRI if exists(es,c));qs=tuple(c for c in QUAD if exists(es,c))
        rings=tr+qs; fibers={}
        for z in product(range(4),repeat=len(es)):
            d=dict(zip(es,z));t=tuple(phase(d,c,4) for c in tr)
            allv=tuple(phase(d,c,4) for c in rings)
            fibers.setdefault(t,set()).add(allv);counts['edge_phase_assignments_q4']+=1
        allorbits=sum(map(len,fibers.values())); assert allorbits==4**beta
        maximal=max(map(len,fibers.values()))
        kind='forest' if not beta else ('triangle' if maximal==1 else 'hole')
        groups[kind]+=1
        if kind=='hole': assert len(qs)==1 and len(tr)==0 and maximal==4
        if kind=='triangle': assert tr and maximal==1
        table.append((mask,len(es),beta,len(tr),len(qs),allorbits,len(fibers),maximal,kind))
        M=gram_graph(es);L=real(det(M));assert L>0
        if not beta: pin_reconstruct(M);counts['forests_pin_inverse']+=1
        D=[row[:] for row in M]
        for i in V: D[i][i]=ONE
        F=sum((-1)**(4-len(s))*real(det(principal(D,s))) for s in allsets(V))
        match=sum(n2(M[0][a])*n2(M[b][c]) for a,b,c in ((1,2,3),(2,1,3),(3,1,2)))
        assert F==match-2*sum(W(M,c)[0] for c in QUAD);counts['quartic_identities']+=1
        for u in TRI:
            D3=principal(D,u)
            f=sum((-1)**(3-len(s))*real(det(principal(D3,s))) for s in allsets(tuple(range(3))))
            assert f==2*W(M,u)[0];counts['cubic_identities']+=1
        # Identity change of vertex names and gauge together, in original slot orientation.
        h=[U[i] for i in V]
        for p in permutations(V):
            N=[[mul(cj(h[p[i]]),mul(M[p[i]][p[j]],h[p[j]])) for j in V] for i in V]
            ep=tuple(e for e in E if N[e[0]][e[1]]!=ZERO)
            assert forest_rank(ep)==beta
            for c in ALL:
                t=tuple(p[i] for i in c); assert W(N,c)==W(M,t)
                assert W(N,c[::-1])==cj(W(N,c))
                counts['oriented_cycle_permutation_checks']+=1
            counts['mask_permutations']+=1
    assert dict(groups)=={'forest':38,'triangle':23,'hole':3}
    # K4: three Hamiltonian cycles have index 2 rather than 1.
    sectors={}
    for x in product(range(4),repeat=3):
        d={e:0 for e in E};d.update(zip(((1,2),(1,3),(2,3)),x))
        sectors.setdefault(tuple(phase(d,c,4) for c in QUAD),set()).add(tuple(phase(d,c,4) for c in TRI))
    assert len(sectors)==32 and set(map(len,sectors.values()))=={2}
    # Exact rank-3 pair with TRUE zero chords, opposite imaginary holonomies.
    # Scale Schur example by 21 so that purely integer determinants suffice.
    X=[[ (63,0),(21,0),ZERO,(0,21)],[(21,0),(63,0),(21,0),ZERO],
       [ZERO,(21,0),(63,0),(21,0)],[(0,-21),ZERO,(21,0),(16,0)]]
    assert det(X)==ZERO and real(det(principal(X,(0,1,2))))>0
    assert all(real(det(principal(X,s)))>=0 for s in allsets(V))
    assert W(X,QUAD[0])==(0,-21**4)
    # Rank<=2 pair with MISSING rather than zero chords.
    vs=[(ONE,ZERO),(ONE,ONE),(ONE,I),(ONE,(2,0))]
    Y=[[ip(x,y) for y in vs] for x in vs]
    assert W(Y,QUAD[0])==(3,-1) and Y[0][2]!=ZERO and Y[1][3]!=ZERO
    assert real(det(principal(Y,(0,1))))>0
    for M in [X,Y]:
        for s in allsets(V):
            assert det(principal(M,s))==det([[cj(z) for z in row] for row in principal(M,s)])
            counts['conjugate_minor_equalities']+=1
    # Two triangles glued at vertex zero, independently conjugate only one.
    n=5;M=[[ (6,0) if i==j else ZERO for j in range(n)] for i in range(n)]
    T=((0,1,2),(0,3,4))
    for c in T:
        for k,(i,j) in enumerate(signed_cycles(c)):
            z=I if k==0 else ONE;M[i][j]=z;M[j][i]=cj(z)
    C=[r[:] for r in M]; C[0][1],C[1][0]=C[1][0],C[0][1]
    assert [W(M,c) for c in T]==[I,I] and [W(C,c) for c in T]==[cj(I),I]
    for s in allsets(tuple(range(n))):
        assert det(principal(M,s))==det(principal(C,s));counts['cactus_minor_checks']+=1
    # Finite-precision torsion count with simultaneous queries in all small q.
    for q in range(2,13):
        f=Counter(((a+c)%q,(b-c)%q,(-a+b)%q) for a,b,c in product(range(q),repeat=3))
        assert len(f)==q**3//gcd(q,2) and set(f.values())=={gcd(q,2)}
        counts['coefficient_orders']+=1
    return {'mask_classes':dict(groups),'checks':dict(counts),'K4_q4_hamilton_triples':len(sectors),
            'K4_q4_fibers':2,'rank3_true_zero_W_scaled':[0,-21**4],
            'rank2_masked_W':[3,-1]},table
if __name__=='__main__':
    r,t=audit()
    if len(sys.argv)>1 and sys.argv[1]=='--table':
        w=csv.writer(sys.stdout,lineterminator='\n');w.writerow('mask,m,beta,triangles,hamilton_cycles,gauge_orbits_q4,triangle_outputs_q4,max_fiber,class'.split(','));w.writerows(t)
    else: print(json.dumps(r,indent=2,sort_keys=True))

