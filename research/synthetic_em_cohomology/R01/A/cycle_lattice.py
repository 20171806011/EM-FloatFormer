#!/usr/bin/env python3
"""Integral U(1) cycle-sufficiency certificate on small graphs. No numerical rank tests.
Sample runs are on abstract labelled graphs, not physical observations."""
from itertools import combinations
from math import gcd
from collections import deque
import json

def ed(i,j): return (min(i,j),max(i,j))
def forest(n,edges):
    e=sorted({ed(*k) for k in edges})
    if any(i==j or not (0<=i<j<n) for i,j in e): raise ValueError('bad edge')
    p=list(range(n))
    def root(i):
        while p[i]!=i: i=p[i]
        return i
    adj=[[] for _ in p]; chords=[]
    for i,j in e:
        a,b=root(i),root(j)
        if a==b: chords.append((i,j))
        else: p[a]=b;adj[i].append(j);adj[j].append(i)
    cs=[]
    for i,j in chords:
        # canonical chord i->j followed by the tree path j->i
        q=deque([j]);par={j:None}
        while q and i not in par:
            a=q.popleft()
            for b in adj[a]:
                if b not in par:par[b]=a;q.append(b)
        tail=[i]
        while tail[-1]!=j:tail.append(par[tail[-1]])
        cs.append(tuple([i]+tail[:0:-1]))
    return chords,cs

def coords(c,chords,es):
    d=dict.fromkeys(chords,0)
    for a,b in zip(c,c[1:]+c[:1]):
        e=ed(a,b)
        if e not in es: raise ValueError('absent edge in walk')
        if e in d:d[e]+=1 if a<b else -1
    return tuple(d.values())

def det_int(rows):
    A=[list(x) for x in rows];n=len(A)
    if not n:return 1
    s=1;denom=1
    for k in range(n-1):
        r=next((r for r in range(k,n) if A[r][k]),None)
        if r is None:return 0
        if r!=k:A[r],A[k]=A[k],A[r];s=-s
        pivot=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                t=A[i][j]*pivot-A[i][k]*A[k][j]
                assert t%denom==0
                A[i][j]=t//denom
        denom=pivot
    return s*A[-1][-1]

def index(b,rows):
    """Zero = missing free rank; positive = exact remaining index; one = complete."""
    if not b:return 1
    g=0
    for rs in combinations(rows,b):
        g=gcd(g,abs(det_int(rs)))
        if g==1:return 1
    return g

def sample_checks():
    out=[]
    for n in range(5,9):
        G={ed(i,(i+1)%n) for i in range(n)}|{(0,i) for i in range(2,n-1)}
        # triangulated n-gon with an outer spanning cycle
        ch,cs=forest(n,G);b=len(ch)
        I=[coords(c,ch,G) for c in cs];tri=[(0,i,i+1) for i in range(1,n-1)]
        H=[coords(c,ch,G) for c in tri]
        assert I==[tuple(int(i==j) for j in range(b)) for i in range(b)]
        assert index(b,H)==1
        # Reversals generate the negative class; reversed walk split uses same zero vertex
        assert all(coords(c[::-1],ch,G)==tuple(-a for a in coords(c,ch,G)) for c in cs+tri)
        assert index(b,H[:-1])==0
        out.append({'n':n,'edges':len(G),'beta':b,'triangular_index':index(b,H),'one_missing':index(b,H[:-1])})
    G=set(combinations(range(4),2));ch,_=forest(4,G)
    C=((0,1,2,3),(0,1,3,2),(0,2,1,3));M=[coords(c,ch,G) for c in C]
    assert abs(det_int(M))==index(3,M)==2
    assert index(3,M+[coords((0,1,2),ch,G)])==1
    return {'fan_graphs':out,'K4_basis_rows':M,'K4_index':2,'K4_with_one_triangle':1}
if __name__=='__main__': print(json.dumps(sample_checks(),indent=2))

