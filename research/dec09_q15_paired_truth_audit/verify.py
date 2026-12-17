"""Exact synthetic session-label tables and independent audit-cost oracles."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from random import Random


def bits(n, k):
    return [sum(1<<i for i in ids) for ids in combinations(range(n),k)]


def cost_of(mask,weights):
    return sum(w for i,w in enumerate(weights) if mask>>i&1)


def paired_labels(weights, masks, known_delta):
    W=sum(weights)
    gain=lambda m: known_delta+2*cost_of(m,weights)-W
    return {m:(gain(m)>0)-(gain(m)<0) for m in masks}


def fixed_cost(labels,costs):
    n=len(costs)
    best=sum(costs)
    for m in range(1<<n):
        c=cost_of(m,costs)
        if c>=best: continue
        view={}
        for x,v in labels.items():
            q=m&x
            if q in view and view[q]!=v: break
            view[q]=v
        else:
            best=c
    return best


def adaptive_cost(labels,costs):
    records=list(labels)
    n=len(costs)
    s=(1<<len(records))-1
    masks=[sum(1<<j for j,x in enumerate(records) if x>>i&1) for i in range(n)]
    fibers=[sum(1<<j for j,x in enumerate(records) if labels[x]==t)
            for t in set(labels.values())]

    @lru_cache(None)
    def solve(S):
        if not S or any(S&f==S for f in fibers):return 0
        return min(c+max(solve(T),solve(S^T)) for c,f in zip(costs,masks)
                   if (T:=S&f)!=0 and T!=S)
    return solve(s)


def swap(x,i,j):
    return x if (x>>i&1)==(x>>j&1) else x^(1<<i)^(1<<j)


def classes_and_price(labels,costs,blocks):
    total=0; allclasses=[]
    for block in blocks:
        no_effect = {(i,j):all(v==labels[swap(x,i,j)] for x,v in labels.items())
                     for i,j in product(block,repeat=2)}
        pending=set(block); classes=[]
        while pending:
            i=min(pending)
            C={j for j in pending if no_effect[i,j]}
            classes.append(C);pending-=C
        for C in classes:
            for i,j in product(C,block):
                assert no_effect[i,j]==(j in C)
        total+=sum(costs[i] for i in block)-max(sum(costs[i] for i in C) for C in classes)
        allclasses.append(classes)
    return total,allclasses


def threshold_swap_classes(weights,k,known):
    """Test equivalent pair swaps by reachable exact (k-1)-item sums."""
    n=len(weights)
    W=sum(weights)
    sgn=lambda s:(2*s+known-W>0)-(2*s+known-W<0)
    equiv={}
    for i,j in combinations(range(n),2):
        imp=False
        if 1<=k<n:
            reach=[1]+[0]*(k-1)
            for z,w in enumerate(weights):
                if z in (i,j):continue
                for t in range(k-1,0,-1):
                    reach[t]|=reach[t-1]<<w
            feas=reach[-1]
            while feas:
                lo=feas&-feas;s=lo.bit_length()-1;feas^=lo
                if sgn(s+weights[i])!=sgn(s+weights[j]):
                    imp=True;break
        equiv[i,j]=equiv[j,i]=not imp
    return [set(j for j in range(n) if i==j or equiv[i,j]) for i in range(n)]


def actual_policy(x,L,H,P,costs):
    first=x>>P&1
    cost=costs[P]
    for i in L if first else H:
        cost+=costs[i]
        if x>>i&1:return (-1 if first else 1),cost
    return (1 if first else -1),cost


def groups(l,m,h):
    W=[1]*l+[2]*m+[3]+[4]*h
    L=list(range(l)); M=list(range(l,l+m)); P=l+m; H=list(range(P+1,len(W)))
    return W,L,M,P,H


def main():
    W,L,M,P,H=groups(1,2,1)
    c=[1]*len(W)
    five=paired_labels(W,bits(len(W),2),sum(W)-9)
    assert sorted(five.values())==[-1]*4+[1]*6
    f=classes_and_price(five,c,[list(range(len(W)))])
    assert f[0]==fixed_cost(five,c)==3
    assert adaptive_cost(five,c)==2
    assert all(actual_policy(x,L,H,P,c)[0]==s for x,s in five.items())
    full=paired_labels(W,range(1<<len(W)),sum(W)-9)
    assert fixed_cost(full,c)==adaptive_cost(full,c)==5
    rivals=0
    for mask in range(1<<5):
        if mask.bit_count()>2:continue
        assert any((a&mask)==(b&mask) for a in five for b in five if five[a]<five[b])
        rivals+=1

    rng=Random(1977)
    quota_checks=0; weighted_cube=0; four=0
    for n in range(1,5):
        for w in combinations_with_replacement(range(1,5),n):
            for k in range(n+1):
                for T in range(1,sum(w)+1):
                    targets=paired_labels(w,bits(n,k),sum(w)-2*T+1)
                    c=[1]*n
                    assert fixed_cost(targets,c)==adaptive_cost(targets,c)
                    four+=1
    for n in range(2,8):
        for _ in range(25):
            w=[rng.randint(1,8) for _ in range(n)]
            c=[rng.randint(1,10) for _ in range(n)]
            k=rng.randrange(n+1)
            D=rng.randrange(-sum(w),sum(w)+1)
            L=paired_labels(w,bits(n,k),D)
            a,cls=classes_and_price(L,c,[list(range(n))])
            assert a==fixed_cost(L,c)
            reach=threshold_swap_classes(w,k,D)
            assert {frozenset(x) for x in reach}=={frozenset(z) for z in cls[0]}
            quota_checks+=1

            T=paired_labels(w,range(1<<n),D)
            essential=[i for i in range(n) if any(T[x]!=T[x^(1<<i)] for x in T)]
            assert fixed_cost(T,c)==adaptive_cost(T,c)==sum(c[i] for i in essential)
            weighted_cube+=1

    structured=0
    for n in range(3,9):
        for _ in range(15):
            ib=rng.randint(1,n-1)
            H1=list(range(ib));H2=list(range(ib,n))
            b1=rng.randrange(len(H1)+1);b2=rng.randrange(len(H2)+1)
            dom=[x|(y<<ib) for x,y in product(bits(ib,b1),bits(n-ib,b2))]
            targets={x:rng.choice((-1,0,1)) for x in dom}
            costs=[rng.randint(1,7) for _ in range(n)]
            val,_=classes_and_price(targets,costs,[H1,H2])
            assert val==fixed_cost(targets,costs)
            structured+=1

    scalable=0; zero_prefixes=0
    for k in range(1,15):
        for l,h in ((k,k),(max(1,k//2),k),(k,max(1,k//2))):
            W,L,M,P,H=groups(l,max(l,h)+2,h)
            c=[1]*len(W)
            labels=paired_labels(W,bits(len(W),2),sum(W)-9)
            Z=threshold_swap_classes(W,2,sum(W)-9)
            assert sorted(map(len,{frozenset(k) for k in Z}))==sorted((l,h,len(M),1))
            assert len(W)-max(map(len,Z))==l+h+1
            tests=[actual_policy(x,L,H,P,c) for x in labels]
            assert all(a==b for (a,_),b in zip(tests,labels.values()))
            assert max(z for _,z in tests)==1+max(l,h)
            scalable+=len(labels)
            if k<=4:
                R=max(l,h)
                for nseen in range(R+1):
                    for m in bits(len(W),nseen):
                        # Follow zeros outside P, and take P positive iff the longer route is L.
                        tape=(1<<P)&m if l>=h else 0
                        possible={s for x,s in labels.items() if (x&m)==tape}
                        assert possible=={-1,1}
                        zero_prefixes+=1

    W,L,M,P,H=groups(3,2,2)
    costs=[1,3,4,20,21,2,2,5]  # known costs, includes two expensive middle setups
    labels=paired_labels(W,bits(len(W),2),sum(W)-9)
    assert fixed_cost(labels,costs)==17 and adaptive_cost(labels,costs)==10

    print("Synthetic only. Five groups: known quota two => adaptive 2 / fixed 3; "
          "same gain without quota => 5 / 5.")
    print(f"Opposite-sign witnesses on every <=2 fixed mask: {rivals}. "
          f"Smallest-case unit checks: {four}.")
    print(f"Quota exchange classes and threshold DP: {quota_checks}; "
          f"independent-cube cost checks: {weighted_cube}; block-quota arbitrary labels: {structured}.")
    print(f"Scalable router truth/cost comparisons: {scalable}; "
          f"all-zero-prefix opposite-sign certificates: {zero_prefixes}.")
    print("Exact unequal setup-price companion: adaptive 10 / fixed 17; "
          "all guarantees conditional on endorsed quotas and homogeneous session truth.")
    print("No RF data, independent reference acquisition, or empirical release claim.")


if __name__=="__main__":
    main()
