"""Exact integer verification for subset probes, with no Monte Carlo or solver."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from functools import lru_cache
import json

if not __debug__:
    raise RuntimeError("Assertions disabled")


def intervals():
    # Entries are (l,h,c) in ten-thousandths.
    cases=[]
    for i,j,k in [(9895,9905,5000),(9905,9920,5400),
                  (9920,9950,5980),(9950,10000,7200)]:
        l,h,c=Q(i,10000),Q(j,10000),Q(k,10000)
        assert 0<=l<h<=1 and 0<=c<=l**64 and 64*13==832
        upper=h-(1+831*(1-h))*c**13
        assert upper<Q(1979,2000)<Q(99,100)
        if cases: assert str(l)==cases[-1]['right']
        cases.append(dict(left=str(l),right=str(h),c=str(c),ceiling=str(upper)))
    return cases


def examples():
    results=[]
    x=Q(9913,10000)
    assert (1-x**760)*x>Q(99,100)
    for M in [11637,92349,184698]:
        N,m,r=1661,7,2*M
        L=N*M
        n=r+3
        J=m+L
        T=J+n
        assert M>=m+m*N+3 and J<=831*n and 760*(n+1)<=L-1
        assert 831*87*100<8*9913*99
        results.append(dict(M=M,N=N,m=m,L=L,r_window=r,n=n,J=J,T=T,
             width_base=m*L+2,mean_gt=str(Q(99,100*J)),broadcast_mean_le=str(Q(87,9913*(n+1)))))
    return results


def machine(d,m,L,n):
    """Absolute-coordinate clocked reference vs stationary rotating machine.
    Pair sets include the entire binary word tree for each common mask prefix."""
    N=(m+L+n)*d
    J=m+L
    A=m*L
    colors=[1,1,0,1,1,1,1]  # m=2,L=3: toy, not a saturation claim.
    assert (m,L)==(2,3)
    all_lanes=(1<<d)-1
    masks=list(range(1<<d))
    cells=list(product(range(A+1),repeat=d))
    def advance(z,b):
        if z==A: return A
        lane,t=divmod(z,L)
        if not b: return lane*L+(t+1)%L
        if t<m-1: return ((lane+1)%m)*L+t+1
        if t==m-1: return A
        return z
    def put(v,i,z): return v[:i]+(z,)+v[i+1:]
    def truth(v,k,b):
        if v is None or (k//d==m-1 and b): return None
        i=k%d
        return put(v,i,advance(v[i],b))
    def step(v,mask,b):
        if v is None or any(mask>>i & 1 and z==A for i,z in enumerate(v)): return None
        return v[1:]+(advance(v[0],b),)
    tables={(v,mask,b):step(v,mask,b) for v in [None]+cells for mask in masks for b in (0,1)}
    def accepts(v): return v is not None and all(colors[z] for z in v)
    def matched(pairs): return all(accepts(ref)==accepts(actual) for ref,actual in pairs)
    # Exact integer masses including every uniform peak cap, uneven masks,
    # a head pulse and an entire-queue pulse, both of probability 1/5.
    laws={f'card_le_{r}':[int(s.bit_count()<=r) for s in masks] for r in range(d+1)}
    laws['uneven']=[29 if s==0 else 1+((17*s+5*d)%7) for s in masks]
    laws['one_head']=[4 if not s else int(s==1) for s in masks]
    laws['broadcast']=[4 if not s else int(s==all_lanes) for s in masks]
    # Completely separate coverage calculation: absolute lane queue indices.
    windows=[]
    for k in range(N):
        row,head=divmod(k,d)
        labels=[]
        for s in masks:
            hit=0; dirty=False
            for offset in range(d):
                if not (s>>offset)&1: continue
                i=(head+offset)%d
                visits=row+int(i<head)
                if visits>=J: dirty=True
                elif visits>=m: hit|=1<<i
            labels.append((hit,dirty))
        windows.append(labels)
    q0=(0,)*d
    seed=frozenset([(q0,q0)])
    weights=[tuple(law[s] for law in laws.values()) for s in masks]
    frontier={(seed,0,False):[1]*len(laws)}
    max_classes=max_pairs=0
    for k in range(N):
        @lru_cache(None)
        def both(pairs,s):
            return frozenset((truth(x,k,b),tables[y,s,b]) for x,y in pairs for b in (0,1))
        nxt=defaultdict(lambda:[0]*len(laws))
        for (pairs,seen,late),mass in frontier.items():
            for s,(hit,dirty) in enumerate(windows[k]):
                image=both(pairs,s)
                acc=nxt[(image,seen|hit,late or dirty)]
                for a,(x,y) in enumerate(zip(mass,weights[s])): acc[a]+=x*y
        frontier=nxt
        max_classes=max(max_classes,len(frontier))
        max_pairs=max(max_pairs,max(len(pairs) for pairs,_,_ in frontier))
    win=[0]*len(laws)
    total=[0]*len(laws)
    for (pairs,seen,late),mass in frontier.items():
        verdict=matched(pairs)
        assert verdict==((seen==all_lanes) and not late)
        for a,x in enumerate(mass):
            total[a]+=x
            if verdict: win[a]+=x
    reports={}
    for a,(name,law) in enumerate(laws.items()):
        norm=sum(law)
        assert total[a]==norm**N
        # Separate inclusion/exclusion using only the lane windows.
        count=0
        for missing in range(1<<d):
            v=1
            for row in windows:
                v*=sum(law[s] for s,(hit,dirty) in enumerate(row) if not dirty and not hit&missing)
            count+=(-1)**missing.bit_count()*v
        assert count==win[a]
        r=max(s.bit_count() for s in masks if law[s])
        mu=Q(sum(s.bit_count()*mass for s,mass in enumerate(law)),norm)
        p=Q(count,total[a])
        assert p<=J*mu
        if r<d:
            q=Q(law[0],norm)
            z=J*d
            assert p<=(1-q**z-z*(1-q)*q**(z-1))*q**(n*d)
        reports[name]=str(p)
    q=Q(4,5)
    assert Q(reports['one_head'])==((1-q**L)*q**n)**d
    assert Q(reports['broadcast'])==(1-q**(d*(L-1)+1))*q**(d*(n+1)-1)
    # Nonstationary mask schedule; a counter-control, not an admissible iid law.
    ref=seed
    for k in range(N):
        s=int(m*d<=k<(m+1)*d)
        ref=frozenset((truth(x,k,b),tables[y,s,b]) for x,y in ref for b in (0,1))
    assert matched(ref)
    return dict(d=d,m=m,L=L,n=n,length=N,width=len(cells)+1,
                input_words=1<<N,mask_tapes=(1<<d)**N,word_tape_pairs=(1<<(d+1))**N,
                largest_classes=max_classes,largest_pair_set=max_pairs,all_global_masses=reports,
                clocked_head_control=True)


if __name__=='__main__':
    print(json.dumps(dict(intervals=intervals(),examples=examples(),
                         tests=[machine(d,2,3,1) for d in (1,2,3)]),sort_keys=True,indent=2))
