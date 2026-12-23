#!/usr/bin/env python3
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
from json import dumps

def ticking(L,r,D,t):
    n=Counter()
    for i in range(1,t+1):
        v=max((a for a in D if t<=a and i<=a<=i+L-1),default=0)
        if v:n[v]+=1
    return sum(min(r,s) for s in n.values())

def circular(L,r,D):
    g=[b-a for a,b in zip(D,D[1:])]+[L+D[0]-D[-1]]
    assert sum(g)==L and min(g)>=1
    return sum(min(r,x) for x in g)

def pk(L,r,D):return max(ticking(L,r,D,t) for t in range(1,max(D)+1))

def subsets(x):
    for n in range(1,len(x)+1): yield from combinations(x,n)

def parts(arr):
    if not arr: yield (); return
    t,*rest=arr
    for p in parts(rest):
        yield ((t,),)+p
        for i,c in enumerate(p):
            yield p[:i]+((t,)+c,)+p[i+1:]

def all_supports():
    n=0
    for L in range(1,9):
        for D in subsets(tuple(range(L,2*L))):
            for r in range(1,L+1):
                c=circular(L,r,D)
                assert pk(L,r,D)==c
                assert c>=min(L,len(D)+r-1)
                n+=1
    return n

def optimize():
    c=opt=delay=0
    for L in range(1,7):
        dates=tuple(range(L,2*L))
        ps=list(parts(dates))
        for r in range(1,L+1):
            pck=[(len(p),max(circular(L,r,D) for D in p)) for p in ps]
            c+=len(pck)
            for b in range(4):
                expected=min(L,r-1+(L+(1<<b)-1)//(1<<b))
                assert min(w for nc,w in pck if nc<=1<<b)==expected
                opt+=1
                n=min(L,1<<b)
                D=[dates[j*L//n:(j+1)*L//n] for j in range(n)]
                assert max(circular(L,r,d) for d in D)==expected
                for d in range(2*L):
                    landed=[]
                    for cell in D:
                        for actual in cell:
                            widths=[ticking(L,r,dates if t<=d else cell,t) for t in range(1,actual+1)]
                            if d<=actual and d>0:
                                widths.append(ticking(L,r,cell,d))
                            landed.append(max(widths))
                    assert max(landed)==max(min(d,L),expected)
                    delay+=1
    return c,opt,delay

def noise():
    m=3; L=2**m; p=F(1,3); ans={}
    for b in range(6):
        exp=F(0)
        for flags in product((0,1),repeat=b):
            n=sum(flags)
            cells=Counter()
            for a in range(L):
                u=tuple((a>>i)&1 for i in reversed(range(m)))[:min(n,m)]
                cells[u]+=1
            width=F(sum(s*s for s in cells.values()),L)
            assert width==F(L,2**min(n,m))
            exp+=width*p**(b-n)*(1-p)**n
        if b<=m: assert exp==L*((1+p)/2)**b
        ans[b]=str(exp)
    def ask(a,j,previous):
        return ((a+(j+1)*sum(previous))>>(j%m))&1
    supports={}
    for b in range(5):
        for answers in product((0,1),repeat=b):
            valid=[]
            for a in range(L):
                flips=[z^ask(a,j,answers[:j]) for j,z in enumerate(answers)]
                prob=p**sum(flips)*(1-p)**(b-sum(flips))
                if prob>0: valid.append(a)
            assert len(valid)==L
        supports[b]=2**b
    return ans,supports

if __name__=="__main__":
    c,o,d=optimize()
    e,b=noise()
    print(dumps({"exact_circular_support_checks":all_supports(),"partition_r_candidates":c,
        "noiseless_optima":o,"delayed_hint_checks":d,"erasure_expected_widths_L8_p_1_3":e,
        "full_support_bitflip_transcript_counts":b},indent=2))
