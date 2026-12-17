#!/usr/bin/env python3
"""Exact finite checks for saturated memories and external metadata."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,product
from math import factorial
import json

def check(a,*why):
    if not a:raise AssertionError(why)

@lru_cache(None)
def rank_cols(d):
    z={}
    for v in d:
        while v:
            h=v.bit_length()
            if h not in z:z[h]=v;break
            v^=z[h]
    return len(z)

def ctr_partition(items,counts,s):
    if not items:
        yield ()
        return
    root=items[0];others=items[1:]
    for i in range(min(s,len(others)+1)):
        for x in combinations(others,i):
            g=(root,*x)
            if sum(counts[t] for t in g)==s:
                rem=tuple(u for u in others if u not in g)
                for r in ctr_partition(rem,counts,s):
                    yield (g,*r)

def direct(H,s):
    r=len(H)//s; c=Counter(H)
    if not H:return [()]
    if 0 in c or max(c.values())>s:return []
    same={v:tuple(i for i,u in enumerate(H) if u==v) for v in c}
    out=[]
    for p in ctr_partition(tuple(c),c,s):
        if all(rank_cols(tuple(sorted(t)))==r for t in product(*p)):
            out.append(tuple(sorted(tuple(sorted(i for v in g for i in same[v])) for g in p)))
    return out

def forced_quotient(H,s):
    remain=dict(enumerate(H))
    groups=[]
    while remain:
        c=Counter(remain.values())
        if 0 in c or max(c.values())>s:return None
        v=next((v for v in sorted(c) if c[v]==s),None)
        if v is None:return None
        g=tuple(i for i,z in remain.items() if z==v)
        groups.append(g)
        pivot=v.bit_length()-1; mask=(1<<pivot)-1
        vals={}
        for j,u in remain.items():
            if j in g:continue
            if u>>pivot&1:u^=v
            vals[j]=(u&mask)|((u>>1)&~mask)
        remain=vals
    return tuple(sorted(groups))

def linear_classes():
    acc={}
    for q,ws in [(2,product(range(4),repeat=4)),
                 (3,combinations_with_replacement(range(1,8),9))]:
        t=g=0
        for H in ws:
            want=direct(H,q); have=forced_quotient(H,q)
            check(len(want)<=1 and want==([] if have is None else [have]),q,H,want,have)
            t+=1;g+=bool(want)
        acc[q]={"matrices_or_types":t,"valid":g}
    return acc

def small_truth_tables(m):
    u=1<<(m-2)
    N=1<<m
    idx=[[sum((x>>j&1)<<a for a,j in enumerate([u for u in range(m) if u not in (i,(i+1)%m)]))
          for x in range(N)] for i in range(m)]
    opts=[]
    for i in range(m):
        # By translating each output, its g_i may be normalised at zero.
        row=[]
        for b in range(0,1<<u,2):
            row.append([(((x>>i)^(x>>((i+1)%m)))&1)^(b>>idx[i][x]&1)
                        for x in range(N)])
        opts.append(row)
    counts=Counter()
    for T in product(*opts):
        out=[sum(T[i][x]<<i for i in range(m)) for x in range(N)]
        bad=None
        for d in sorted(range(1,N),key=int.bit_count):
            if any(((out[x]^out[x^d])&d)==0 for x in range(N) if x<(x^d)):
                bad=d.bit_count();break
        check(bad is not None)
        counts[bad]+=1
    return {"m":m,"normalised_functions_tested":sum(counts.values()),
            "minimal_principal_failure_dimensions":dict(sorted(counts.items()))}

class DSU:
    def __init__(self,n):
        self.p=list(range(n));self.r=[0]*n;self.z=[0]*n
    def copy(self):
        t=DSU(0);t.p=self.p[:];t.r=self.r[:];t.z=self.z[:];return t
    def get(self,i):
        if self.p[i]==i:return i,0
        u,p=self.get(self.p[i])
        self.z[i]^=p;self.p[i]=u
        return u,self.z[i]
    def add(self,i,j,h):
        a,x=self.get(i);b,y=self.get(j);d=x^y^h
        if a==b:return d==0
        if self.r[a]<self.r[b]:a,b=b,a
        self.p[b]=a;self.z[b]=d
        if self.r[a]==self.r[b]:self.r[a]+=1
        return True

def ring_parity_solver(m,limit=5000):
    # Independent pair-restriction encoding, not using the shortening proof.
    # An option (i,j,p) specifies Boolean g-variable_i XOR g-variable_j=p.
    N=1<<m;K=1<<(m-2)
    ix=[[i*K+sum((x>>j&1)<<a for a,j in enumerate([u for u in range(m) if u not in (i,(i+1)%m)]))
         for x in range(N)] for i in range(m)]
    clauses=[]
    for x,y in combinations(range(N),2):
        d=x^y;done=False;op=set()
        for i in range(m):
            if not(d>>i&1):continue
            a,b=sorted((ix[i][x],ix[i][y]))
            p=(d>>((i+1)%m))&1
            if a==b:
                if not p:done=True;break
            else:op.add((a,b,p))
        if not done:clauses.append(tuple(sorted(op)))
    clauses=tuple(sorted(set(clauses),key=lambda c:(len(c),c)))
    d=DSU(m*K+1)
    for i in range(m):check(d.add(i*K,m*K,0))
    branches=units=0
    def solve(C,S):
        nonlocal branches,units
        branches+=1
        if branches>limit:return None
        used=True
        while used:
            last=[];used=False
            for K in C:
                out=set();satisfied=False
                for i,j,h in K:
                    a,x=S.get(i);b,y=S.get(j);v=h^x^y
                    if a==b:
                        if v==0:satisfied=True;break
                        continue
                    if a>b:a,b=b,a
                    if (a,b,1^v) in out:satisfied=True;break
                    out.add((a,b,v))
                if satisfied:continue
                if not out:return False
                if len(out)==1:
                    i,j,h=next(iter(out));units+=1
                    if not S.add(i,j,h):return False
                    used=True
                else:last.append(tuple(sorted(out)))
            C=last
        if not C:return True
        opt=min(C,key=lambda c:(len(c),c))[0]
        a,b,h=opt
        s0=S.copy();s1=S.copy()
        r0=solve(C,s0) if s0.add(a,b,h) else False
        if r0 is not False:return r0
        return solve(C,s1) if s1.add(a,b,1^h) else False
    r=solve(clauses,d)
    check(r is not True,"potential nonlinear counterexample, materialise and verify",m)
    return {"m":m,"base_pair_clauses":len(clauses),"branch_visits":branches,"units":units,
            "result":"unsat" if r is False else "inconclusive"}

def metadata_fixture():
    k=9;q=3;F=(0,1,2);rest=set(range(3,k));keymaps=set();checks=0
    for U in combinations(sorted(rest),2):
        for V in combinations(sorted(rest-set(U)),2):
            W=tuple(sorted(rest-set(U)-set(V)))
            G=((0,*U),(1,*V),(2,*W))
            # Shared label is the ordinal of this map in a public enumeration.
            # The complete late decoder tuple characterises all three groups.
            z=tuple(sum(1<<i for i in g if i not in F) for g in G)
            check(z not in keymaps)
            keymaps.add(z)
            for x in range(1<<k):
                M=[sum(x>>u&1 for u in g)&1 for g in G]
                for i in F:
                    ans=M[i]^sum((x>>u)&1 for u in G[i] if u!=i)%2
                    check(ans==x>>i&1)
                    checks+=1
    L=factorial(k-q)//factorial(q-1)**q
    check(L==len(keymaps)==90)
    return {"common_late_f0":F,"partitions":L,"metadata_bits_exact":(L-1).bit_length(),
            "target_recoveries":checks,"truth_bypass_bits_if_not_forbidden":1}

def parseval():
    n=3;N=1<<n
    P=[[1-2*((i&j).bit_count()&1) for j in range(N)] for i in range(N)]
    for a,b in combinations(range(N),2):check(sum(x*y for x,y in zip(P[a],P[b]))==0)
    profiles=types=0
    maxlist={4:0,2:0}
    for z in product((-1,0,1),repeat=N):
        a=[sum(x*y for x,y in zip(p,z)) for p in P]
        check(sum(v*v for v in a)==N*sum(v*v for v in z)<=N*N)
        for thresh in maxlist:
            u=sum(v>=thresh for v in a)
            check(u*thresh*thresh<=N*N)
            maxlist[thresh]=max(maxlist[thresh],u)
        profiles+=1
    return {"profiles":profiles,"max_list_threshold_one_half":maxlist[4],
            "max_list_threshold_one_fourth":maxlist[2]}

if __name__=="__main__":
    print(json.dumps({"linear":linear_classes(),
           "nonlinear_full_tables":[small_truth_tables(m) for m in (2,3,4)],
           "nonlinear_parity_solver":[ring_parity_solver(m) for m in (5,6,7)],
           "metadata":metadata_fixture(),"fourier":parseval()},indent=2,sort_keys=True))

