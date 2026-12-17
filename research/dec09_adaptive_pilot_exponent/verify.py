"""Exact rational checks for the two-pilot adaptive reference policy."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, log, sqrt

U=range(6)
B=range(2)
Eta=F(1,16)
P=F(1,4)

def near(y,c):
    return (y-c+1)%6<=2

def pmass(y,a,g,h):
    group=y%2
    cue=1-Eta if g==group else Eta
    if a!=group:
        signal=F(1,2)
    else:
        signal=1-P if (y<2)==bool(h) else P
    return cue*signal

@lru_cache(None)
def tau(q,p):
    return sum((1 if 2*j>q else F(1,2) if 2*j==q else 0)*comb(q,j)*
               p**j*(1-p)**(q-j) for j in range(q+1))

def guess(k,n):
    return F(1) if 2*k>n else F(0) if 2*k<n else F(1,2)

def details(q):
    # group zero; wrong pilot selects action one. State (wrong G, wrong pilots, last wrong).
    w={(0,0,0):1}
    for t in range(1,q+1):
        w1=defaultdict(int)
        for (ones,misses,last),s in w.items():
            wrong=int(2*guess(ones,t-1))
            for (act,va),(z,vz) in product(((0,2-wrong),(1,wrong)),((0,15),(1,1))):
                if va: w1[(ones+z,misses+act,t if act else last)]+=s*va*vz
        w=w1
    den=32**q
    assert sum(w.values())==den
    for k in range(1,q+1):
        last_mass=sum(v for (_,_,ll),v in w.items() if ll>=k)
        miss_mass=sum(v for (_,mm,_),v in w.items() if mm>=k)
        assert miss_mass<=last_mass
        assert F(last_mass,den)<=sum(tau(t-1,Eta) for t in range(k,q+1))
    e=F(0)
    for (s,m,_),v in w.items():
        f=guess(s,q)
        e+=F(v,den)*((1-f)*tau(q-m,P)+f/2)
    return e,len(w)

def brute_rec(q,y):
    def walk(g_list,h_list,action_list,mass):
        t=len(g_list)
        fail=F(0)
        if t==q:
            pos=guess(sum(g_list),q)
            for a,pa in ((0,1-pos),(1,pos)):
                hh=[h for h,b in zip(h_list,action_list) if a==b]
                rep=guess(sum(hh),len(hh))
                fail+=mass*pa*((1-rep)*(not near(y,a+3))+rep*(not near(y,a)))
            return fail
        pos=guess(sum(g_list),t)
        for a,pa in ((0,1-pos),(1,pos)):
            if pa:
                for g,h in product(B,repeat=2):
                    fail+=walk(g_list+(g,),h_list+(h,),action_list+(a,),
                               mass*pa*pmass(y,a,g,h))
        return fail
    return walk((),(),(),F(1))

def main():
    for y,a in product(U,B):
        ws=[pmass(y,a,g,h) for g,h in product(B,repeat=2)]
        assert min(ws)>0 and sum(ws)==1
    for a,g,h in product(B,repeat=3):
        assert pmass(2,a,g,h)==pmass(4,a,g,h)
        assert pmass(3,a,g,h)==pmass(5,a,g,h)
    for c in U:
        for g in B:
            assert any(not near(y,c) for y in range(g,6,2))
    checks=0
    for q in (1,2,3,4,6,8,12,16,24,32,48):
        active,n=details(q); checks+=n
        if q<=4: assert all(active==brute_rec(q,y) for y in U)
        static=(1-tau(q,Eta))*tau(q//2,P)+tau(q,Eta)/2
        print(f'q={q:2d}: active policy risk {float(active):.10f}; balanced preselected policy worst risk {float(static):.10f}')
    c=log(2/sqrt(3))
    gamma=log(8/sqrt(15))
    print(f'{checks:,} exact cue-history terminal states, all six truths explicitly through q=4, wrong-count and last-error tails checked.')
    print(f'Exact asymptotic optima (nats/read): nonadaptive {c/2:.12f}, adaptive {c:.12f}; cue exponent {gamma:.12f}.')

if __name__=='__main__':
    main()
