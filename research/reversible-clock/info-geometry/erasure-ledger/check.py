#!/usr/bin/env python3
"""Finite probability identities via exact prime-log vectors. No floating comparisons."""
from itertools import product, permutations
from fractions import Fraction as Q
from collections import Counter, defaultdict
from functools import lru_cache

@lru_cache(None)
def factors(n):
    z={}; p=2
    while p*p<=n:
        c=0
        while n%p==0:
            n//=p;c+=1
        if c:z[p]=c
        p+=1
    if n>1:z[n]=1
    return z

def op(*terms):
    out=defaultdict(Q)
    for weight,vec in terms:
        for p,c in vec.items():out[p]+=weight*c
    return {p:c for p,c in sorted(out.items()) if c}

def log(q):return op((1,factors(q.numerator)),(-1,factors(q.denominator)))
def prob(counts):
    total=sum(counts.values())
    return {k:Q(v,total) for k,v in counts.items() if v}
def marg(dist,idx):
    d=defaultdict(Q)
    for x,w in dist.items():d[tuple(x[i] for i in idx)]+=w
    return dict(d)
def H(dist,idx):
    return op(*[(-w,log(w)) for w in marg(dist,idx).values()])
def cond(dist,which,by):return op((1,H(dist,by+which)),(-1,H(dist,by)))
def mi(dist,a,b,c=()):
    return op((1,cond(dist,a,c)),(-1,cond(dist,a,c+b)))
def kl(dist,idx,g):
    return op(*[(w,log(w/g[x])) for x,w in marg(dist,idx).items()])
def append_access(d,code):
    return {(a,b,code[b]):w for (a,b),w in d.items()}
def types(d,buckets):
    out={}; ds=marg(d,(1,))
    for b in buckets:out[b]=d.get((1,b),Q(0))/ds[(b,)]
    return out
def direct_heat(d0,d1,b,g):
    # beta E(e) = -log gamma(e), additive constant cancels
    return op(*[(w,log(g[x])) for x,w in marg(d0,(b,)).items()],
              *[(-w,log(g[x])) for x,w in marg(d1,(b,)).items()])
def mat(d):
    return {k:v for k,v in d.items() if v}
def show(vec):return " + ".join(f"{c} ln {p}" for p,c in vec.items()) or "0"

def exact_resets():
    tests=0; tables=0; random_support=0
    B=range(3); cells=list(product(range(2),B)); size=3
    codes=list(product(range(size),repeat=len(B)))
    supports=[frozenset(i for i in range(size) if s>>i&1) for s in range(1,2**size)]
    for weights in product(range(3),repeat=len(cells)):
        if any(weights[b]+weights[3+b]==0 for b in B):continue
        d=prob(dict(zip(cells,weights))); typ=types(d,B); needed=len(set(typ.values()))
        minimum=4
        for code in codes:
            v=append_access(d,code)
            rst={(0,b,c):w for (b,c),w in marg(v,(1,2)).items()}
            endpoint=op((1,H(v,(0,1))),(-1,H(rst,(0,1))))
            charge=cond(v,(0,),(2,))
            direct_i=op(*[(w,log(typ[b]/(marg(v,(0,2))[(a,c)]/marg(v,(2,))[(c,)])))
                for (a,b,c),w in v.items() if a==1],
                *[(w,log((1-typ[b])/(marg(v,(0,2))[(a,c)]/marg(v,(2,))[(c,)])))
                for (a,b,c),w in v.items() if a==0])
            assert charge==op((1,endpoint),(1,direct_i))
            enough=all(code[b]!=code[t] or typ[b]==typ[t] for b,t in product(B,repeat=2))
            assert (not direct_i)==enough
            if enough: minimum=min(minimum,len(set(code)))
            tests+=1
        assert minimum==needed
        tables+=1
        # All stochastic support types on first 30 varied joint distributions.
        if tables<=30:
            for sp in product(supports,repeat=3):
                lawful=all(not(sp[b]&sp[t]) or typ[b]==typ[t] for b,t in product(B,repeat=2))
                if lawful: assert len(sp[0]|sp[1]|sp[2])>=needed
                random_support+=1
    print("reset charge and deterministic address",tests,"joint tables",tables,
          "randomized support screens",random_support)

def noisy():
    # Variables A,R,C,E in this order; C is either full R or the empty address.
    tests=0; checked_reuse=0
    perm=list(permutations(list(product(range(2),repeat=2))))
    for ar in [(1,0,0,1),(2,1,1,2),(0,3,1,0),(1,1,1,1),(0,0,2,1)]:
        joint=prob(dict(zip(product(range(2),repeat=2),ar)))
        for amp in [Q(1,2),Q(1,3),Q(1,5)]:
            g={(0,):1-amp,(1,):amp}
            for control in [False,True]:
                d0={(a,r,(r if control else 0),e):w*g[(e,)] for (a,r),w in joint.items() for e in range(2)}
                for p,q in (product(perm,repeat=2) if control else ((p,p) for p in perm)):
                    d1={}
                    for (a,r,c,e),w in d0.items():
                        aa,ee=(p if c==0 else q)[2*a+e]
                        d1[(aa,r,c,ee)]=w
                    delta=op((1,H(d0,(0,1))),(-1,H(d1,(0,1))))
                    access=op((1,mi(d0,(0,),(1,),(2,))),(-1,mi(d1,(0,),(1,),(2,))))
                    assert access==mi(d1,(1,),(3,),(0,2))
                    dcond=op(*[(w,log(w/(marg(d1,(2,))[(c,)]*g[(e,)]))) for (c,e),w in marg(d1,(2,3)).items()])
                    beta=direct_heat(d0,d1,3,g)
                    assert beta==op((1,delta),(1,access),(1,mi(d1,(0,),(3,),(2,))),(1,dcond))
                    assert beta==op((1,delta),(1,mi(d1,(0,1),(3,))),(1,kl(d1,(3,),g)))
                    # Re-use the spent bath as-is. This time it need not be Gibbs or independent.
                    d2={(a^e,r,c,e^1):w for (a,r,c,e),w in d1.items()}
                    dt=op((1,H(d1,(0,1))),(-1,H(d2,(0,1))))
                    finite=op((1,dt),(1,mi(d2,(0,1),(3,))),(-1,mi(d1,(0,1),(3,))),
                              (1,kl(d2,(3,),g)),(-1,kl(d1,(3,),g)))
                    q12=direct_heat(d1,d2,3,g)
                    assert q12==finite
                    assert direct_heat(d0,d2,3,g)==op((1,beta),(1,q12))
                    tests+=1;checked_reuse+=1
    print("fresh Gibbs and controlled access exact ledgers",tests,"reused bath",checked_reuse)

def witnesses():
    g={(0,):Q(3,4),(1,):Q(1,4)}
    d={(r,r,e):Q(1,2)*g[(e,)] for r in range(2) for e in range(2)}
    blind={(e,r,a):w for (a,r,e),w in d.items()}
    known={(e,r,a^r):w for (a,r,e),w in d.items()}
    assert marg(blind,(0,1))==marg(known,(0,1))
    assert direct_heat(d,blind,2,g)=={3:Q(1,4)}
    assert direct_heat(d,known,2,g)=={3:Q(-1,4)}
    print("same retained joint distribution: beta Q",show(direct_heat(d,blind,2,g)),"(blind),",
          show(direct_heat(d,known,2,g)),"(using retained bit)")
    # B=(R1,R2) uniform and the two prospective erasures A1=R1 and A2=R2.
    # 2*nondeterministic scores are not used: wrap equivalence tests in exact profiles.
    source={(x,y,int(x^y)):Q(1,4) for x,y in product(range(2),repeat=2)}
    q=op((1,cond(source,(0,),(2,))),(1,cond(source,(1,),(2,))))
    assert q=={2:Q(2)}
    r=op((1,cond(source,(0,),(0,))),(1,cond(source,(1,),(0,))))
    assert r=={2:Q(1)}
    print("parity address charge",show(q),"coordinate address charge",show(r))
if __name__=="__main__":exact_resets();noisy();witnesses()

