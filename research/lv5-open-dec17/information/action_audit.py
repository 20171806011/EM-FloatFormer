#!/usr/bin/env python3
"""Finite exact read/query/width tradeoffs for a structural support oracle."""
from functools import lru_cache
from itertools import combinations
from math import comb,ceil
import json

INF=10**6
def check(x,*why):
    if not x:raise AssertionError(why)
def submasks(N,g):
    return [sum(1<<j for j in I) for I in combinations(range(N),g)]
def formula(N,g,r):
    if r<g:return INF
    if r>=N:return N//2
    return N-1-(r-g)//2

def symmetric(N,g):
    @lru_cache(None)
    def f(p,a,b,c,d,r):
        # p: confirmed member unread. a,b: live parity read in unresolved
        # membership. c: unresolved membership and unread x. d: unresolved
        # member count. Confirmed nonmember values and accumulated parity
        # are irrelevant for determining whether future answers suffice.
        n=a+b+c
        if not p and (d==0 or not c and (d==n or not a or not b)):return 0
        if r<p+min(d,c):return INF
        z=INF
        if p and r:z=min(z,f(p-1,a,b,c,d,r-1))
        if c and d and r:z=min(z,max(f(p,a+1,b,c-1,d,r-1),f(p,a,b+1,c-1,d,r-1)))
        if 0<d<n:
            for i,u in enumerate((a,b,c)):
                if not u:continue
                v=[a,b,c];v[i]-=1
                z=min(z,1+max(f(p,*v,d,r),f(p+(i==2),*v,d-1,r)))
        return z
    r=[f(0,0,0,N,g,r) for r in range(g,N+1)]
    check(r==[formula(N,g,i) for i in range(g,N+1)],N,g,r)
    return r

def literal_solver(N,g,L,with_witness=False):
    R=(1<<N)-1;S=submasks(N,g);F=(1<<len(S))-1
    masks=[(sum(1<<i for i,s in enumerate(S) if (s&a).bit_count()%2),a.bit_count())
           for z in range(1,L+1) for a in submasks(N,z)]
    @lru_cache(None)
    def members(C):
        ret=[]
        while C:
            b=C&-C;ret.append(S[b.bit_length()-1]);C^=b
        return tuple(ret)
    @lru_cache(None)
    def target(C,K,X):
        U=0;pat=set()
        for s in members(C):
            U|=s
            pat.add((s&X).bit_count()%2)
        return U, U&~K==0 and len(pat)==1
    @lru_cache(None)
    def f(C,K,X,r,addr=False):
        U,done=target(C,K,X)
        if done:return 0
        if max((s&~K).bit_count() for s in members(C))>r:return INF
        z=INF
        todo=U&~K
        if r:
            while todo:
                b=todo&-todo;todo^=b
                z=min(z,max(f(C,K|b,X,r-1,addr),f(C,K|b,X|b,r-1,addr)))
        sats={}
        for M,a in masks:
            T=C&M
            if not T or C==T:continue
            hi=min(T,T^C)
            a=a if addr else 1
            if hi not in sats or sats[hi]>a:sats[hi]=a
        for T,a in sats.items():
            z=min(z,a+max(f(T,K,X,r,addr),f(C^T,K,X,r,addr)))
        return z
    @lru_cache(None)
    def walk(C,K,X,r,Q,A):
        U,done=target(C,K,X)
        if done:return True
        if max((s&~K).bit_count() for s in members(C))>r:return False
        todo=U&~K
        if r:
            while todo:
                bit=todo&-todo;todo^=bit
                if walk(C,K|bit,X,r-1,Q,A) and walk(C,K|bit,X|bit,r-1,Q,A):return True
        if Q>0 and A>0:
            for M,a in masks:
                T=C&M
                if a<=A and T and T!=C:
                    if walk(T,K,X,r,Q-1,A-a) and walk(C^T,K,X,r,Q-1,A-a):return True
        return False
    def plan(C,K,X,r,Q,A):
        check(walk(C,K,X,r,Q,A))
        U,done=target(C,K,X)
        if done:return ("end",(members(C)[0]&X).bit_count()%2)
        for j in range(N):
            bit=1<<j
            if r and U&~K&bit and walk(C,K|bit,X,r-1,Q,A) and walk(C,K|bit,X|bit,r-1,Q,A):
                return ("read",bit,plan(C,K|bit,X,r-1,Q,A),plan(C,K|bit,X|bit,r-1,Q,A))
        for L0 in range(1,min(L,A)+1):
            for z in submasks(N,L0):
                T=sum(1<<i for i,s in enumerate(S) if (s&z).bit_count()%2)&C
                if Q and T not in (0,C) and walk(C^T,K,X,r,Q-1,A-L0) and walk(T,K,X,r,Q-1,A-L0):
                    return ("ask",z,plan(C^T,K,X,r,Q-1,A-L0),plan(T,K,X,r,Q-1,A-L0))
        raise AssertionError("no feasible continuation")
    pair=(lambda r,addr=False:f(F,0,0,r,addr),
          lambda X,addr=False:f(F,R,X,0,addr),
          lambda r,Q,A:walk(F,0,0,r,Q,A))
    if with_witness:
        return (*pair,lambda r,Q,A:plan(F,0,0,r,Q,A))
    return pair

def objective():
    m=[];full=[];joint=[];intm=[]
    for N in range(2,7):
        for g in range(1,N//2+1):
            Q=symmetric(N,g)
            f,_,_=literal_solver(N,g,1)
            z=[f(r) for r in range(g,N+1)]
            check(z==Q and f(g-1)>=INF,N,g,z,Q)
            m.append({"N":N,"g":g,"opt_by_read_cap":z})
    for q in (2,3,4,5):
        N=q*(q-1);g=q-1
        m.append({"q":q,"N":N,"g":g,"opt_by_read_cap":symmetric(N,g)})
    for N in range(2,6):
        for g in range(1,N//2+1):
            for L in range(1,N+1):
                _,f,_=literal_solver(N,g,L)
                Q=max(f(x) for x in range(1<<N));A=max(f(x,True) for x in range(1<<N))
                check(Q==ceil((N//2)/L) and A==N//2,N,g,L,Q,A)
                full.append({"N":N,"g":g,"L":L,"Q":Q,"addresses":A})
    for N,g,L in ((4,2,2),(5,2,2),(6,2,2),(6,2,3)):
        f,_,b=literal_solver(N,g,L)
        t=[]
        for r in range(g,N+1):
            Q=f(r);A=f(r,True)
            check(Q>=0 and A>=Q)
            # Each Q-limited state must have some A<=LQ. Check where both
            # separate minima can or cannot be reached in the same policy.
            Aq=next(a for a in range(A,L*Q+1) if b(r,Q,a))
            check(b(r,Q,Aq) and (Aq==0 or not b(r,Q,Aq-1)))
            if r<N:
                check(A==formula(N,g,r))
            else:check((Q,A)==(ceil((N//2)/L),N//2))
            t.append({"r":r,"Q_min":Q,"A_min":A,"A_at_Q_min":Aq,"simultaneous":Aq==A})
        intm.append({"N":N,"g":g,"L":L,"rates":t})
    return {"membership":m,"full_parity_width":full,"intermediate_parity_exact":intm}
def cover(N,g,r):
    S=submasks(N,g);R=submasks(N,r)
    M=[sum(1<<i for i,u in enumerate(S) if u&~v==0) for v in R]
    col=[tuple(j for j,v in enumerate(M) if v>>i&1) for i in range(len(S))]
    @lru_cache(None)
    def f(U):
        if not U:return 0,()
        a=(U&-U).bit_length()-1
        z=min((lambda t,j:(1+t[0],(j,*t[1])))(f(U&~M[j]),j) for j in col[a])
        return z
    K,js=f((1<<len(S))-1);Z=tuple(R[j] for j in js)
    n=0
    for s in S:
        R=next(r for r in Z if not(s&~r))
        for x in range(1<<N):
            read=x&R
            a=read.bit_count();k=(s&x).bit_count()%2
            b=(s&read).bit_count()%2
            check(b==k)
            n+=1
    return {"N":N,"g":g,"r":r,"cover_number":K,"decoder_witness_calls":n,
            "arbitrary_predicates_upper_queries":(K-1).bit_length()+(r>g),
            "cover_witness_masks":Z}

def one_upload():
    a=[]
    for N in range(2,9):
        for g in range(1,N):
            W=submasks(N,g);p=[]
            for x in range(1<<N):
                c=sum(((x&s).bit_count()%2)<<i for i,s in enumerate(W))
                p.append(c)
            U=(1<<len(W))-1
            classes={min(d,d^U) for d in p if d not in (0,U)}
            check(len(classes)==(1<<(N-1))-1)
            a.append({"N":N,"g":g,"nonconstant_up_to_complement":len(classes),
                      "upload_bits":(len(classes)-1).bit_length()})
    return a
def witness_check():
    N,g,L,r,Q,A=6,2,2,4,3,6
    _,_,feasible,get=literal_solver(N,g,L,True)
    check(not feasible(r,Q,5) and feasible(r,Q,A))
    tree=get(r,Q,A)
    out=set()
    for S in submasks(N,g):
        for x in range(1<<N):
            move=tree;q=a=b=0
            while move[0]!="end":
                t,z,l,h=move
                if t=="read":b+=1; ans=(x&z).bit_count()%2
                else:q+=1;a+=z.bit_count();ans=(S&z).bit_count()%2
                move=h if ans else l
            check(move[1]==(S&x).bit_count()%2 and q<=Q and a<=A and b<=r)
            out.add((q,a,b))
    return {"N":N,"g":g,"L":L,"exact_input_checks":len(submasks(N,g))*(1<<N),
            "found_Q_A_r_paths":sorted(out),"controller_tree":tree}
if __name__=="__main__":
    result=objective()
    result["cover"]=[cover(N,g,r) for N,g,r in ((2,1,1),(4,2,3),(5,2,3),(6,2,3),(6,2,4),(7,2,5))]
    result["one_return_upload"]=one_upload()
    result["read_reply_upload_pareto_witness"]=witness_check()
    print(json.dumps(result,indent=2,sort_keys=True))

