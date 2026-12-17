"""Rational checks for COMPOSE.md, Python 3.10+, standalone standard library."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from functools import lru_cache
import json

def ln(y):
    y=Q(y);assert 1<=y<=2
    z=(y-1)/(y+1)
    l=2*sum(z**(2*i+1)/(2*i+1) for i in range(32))
    return l,l+2*z**65/(65*(1-z*z))

@lru_cache(None)
def lg(x):
    x=Q(x);assert x>0
    k=0
    while x<1:x*=2;k-=1
    while x>2:x/=2;k+=1
    lo,hi=ln(x);a,b=ln(2)
    return k+lo/b,k+hi/a

def f(x):
    return tuple(1+x*a+(1-x)*b for a,b in zip(lg(x),lg(1-x)))

def bounds():
    d0=Q('.00401790169748'); d1=Q('.00401790169749')
    assert 256*d0*(1-d0)**7<1<256*d1*(1-d1)**7
    p0=Q('.110027864438');p1=Q('.110027864439');R=Q(1,2);lam=Q(1,8)
    assert f(p0)[0]>R>f(p1)[1] and p1<lam
    r0=f(d1)[0];r1=f(d0)[1];assert r0>R
    sl0=lg((1-d1)/d1)[0];sl1=lg((1-d0)/d0)[1]
    j0=lam-R/sl0;j1=lam-R/sl1
    assert Q('.06213486')<j0<j1<Q('.06213487')<Q(1,16)<p0
    return dict(d_star=[float(d0),float(d1)],q_star=[float(R/r1),float(R/r0)],
                hidden_optimum=[float(j0),float(j1)],
                posterior_independent_optimum=[float(p0),float(p1)],
                exposed='1/8')

def write(x,b,n=8):
    return (b<<4)|sum(((x>>(2*i+b))&1)<<i for i in range(n//2))

def first(label,j,x):
    # Only spend when the queried item was not retained.
    offset=label>>4
    if (j&1)==offset:return (label>>(j//2))&1,1
    return (x>>j)&1,0

def second(credit,k,y,g):
    if credit:return (y>>k)&1,0
    return g,0

def two_deadlines():
    runs=tests=0
    for x,j,y,k in product(range(256),range(8),range(16),range(4)):
        loss=0
        for b,g in product(range(2),repeat=2):
            label=write(x,b);assert label<32
            ans,c=first(label,j,x); assert ans==(x>>j)&1
            out,remaining=second(c,k,y,g)
            assert 0<=remaining<=c<=1
            loss+=int(out!=((y>>k)&1));runs+=1
        assert loss==1 # one failure over 4 equiprobable paths; loss weight 1/4
        tests+=1
    return dict(first_data_bits=4,first_offset_bits=1,credit_bits=1,
                input_query_cases=tests,paths=runs,weighted_loss='1/16')

def learned():
    # Enumerate every 1/8-grid mixture of (port,fallback).
    readers=list(product([0,1],repeat=2))
    mixtures=[w for w in product(range(9),repeat=4) if sum(w)==8]
    vals={}
    for alpha in [Q(0),Q(1,5),Q(1,2)]:
        for c in [0,1]:
            best=Q(1)
            for w in mixtures:
                r=Q(0)
                for h in [0,1]:
                    mass=alpha if h!=c else 1-alpha
                    worst=max(sum(a for (port,guess),a in zip(readers,w)
                                  if port!=h and guess!=x) for x in [0,1])
                    r+=mass*worst/8
                best=min(best,r)
            assert best==alpha/2
        vals[str(alpha)]=str(best)
    # Immediate marginal costs and modes match, but hard violation differs.
    laws=[]
    for inverse in [1,0]:
        cases=[(h,h^inverse) for h in [0,1]]
        assert sum(x for x,_ in cases)==sum(y for _,y in cases)==1
        laws.append(str(Q(sum(h+k>1 for h,k in cases),2)))
    assert laws==['0','1/2']
    return dict(mixtures=len(mixtures),costs=vals,hard_violation=laws)

def forward():
    # Independent state transitions on (hidden mode, learned context).
    # A different convex combination at each deadline. Exact equality of
    # recursion, full tree enumeration, and mixture of vertex-array budgets.
    rng=Random(173)
    states=list(product([0,1],repeat=2));tests=0
    T=3
    def act(h,c,a,x):
        # Branches encode both the observed result and mode evolution.
        hit=(a==h)
        loss=Q(int((not hit) and x!=c),1)
        nxt=[((h^a,c^int(hit)),Q(1,3)),((1-h,x^a),Q(2,3))]
        return loss,nxt
    for _ in range(12):
        menu=[[[[Q(rng.randrange(5),4) for x in range(2)] for c in range(2)]
                    for v in range(2)] for t in range(T)]
        coeff=[Q(rng.randrange(1,5),5) for _ in range(T)]
        def chance(t,c,x,v):
            if v is not None:return menu[t][v][c][x]
            return (1-coeff[t])*menu[t][0][c][x]+coeff[t]*menu[t][1][c][x]
        for raw in product([0,1],repeat=T):
            def value(vs):
                p={(0,0):Q(1,2),(1,0):Q(1,2)};tot=0
                for t,x in enumerate(raw):
                    q={s:Q(0) for s in states}
                    for (h,c),w in p.items():
                        z=chance(t,c,x,vs[t])
                        for a,pa in [(1,z),(0,1-z)]:
                            r,rows=act(h,c,a,x);tot+=w*pa*r
                            for s,ps in rows:q[s]+=w*pa*ps
                    p=q;assert sum(p.values())==1
                return tot
            def tree(t,h,c):
                if t==T:return 0
                x=raw[t];pr=chance(t,c,x,None);res=0
                for a,pa in [(1,pr),(0,1-pr)]:
                    r,rows=act(h,c,a,x)
                    res+=pa*(r+sum(w*tree(t+1,*s) for s,w in rows))
                return res
            mix=0
            for vs in product([0,1],repeat=T):
                w=Q(1)
                for t,v in enumerate(vs):w*=coeff[t] if v else 1-coeff[t]
                mix+=w*value(vs)
            assert mix==value([None]*T)==(tree(0,0,0)+tree(0,1,0))/2
            tests+=1
    return tests

if __name__=='__main__':
    print(json.dumps(dict(intervals=bounds(),toy=two_deadlines(),learned=learned(),
                          forward_cases=forward()),indent=2))
