"""Exhaust all finite couplings on tiny exact frames; Python 3.10+."""
import itertools as it
import json
from functools import lru_cache

def subset(a,b): return a&b==a
def margin(table, n):
    mu=[0]*n;nu=[0]*n
    for i,j in table:mu[i]+=1;nu[j]+=1
    return tuple(mu),tuple(nu)

@lru_cache(None)
def ups(n):
    return tuple(tuple(i for i in range(n) if m>>i&1) for m in range(1<<n)
        if all((m>>j)&1 for i in range(n) if m>>i&1 for j in range(n) if subset(i,j)))

def interval(mu,nu):
    n=len(mu);N=sum(mu)
    lo=max(sum(mu[i]-nu[i] for i in up) for up in ups(n))
    hi=N-max(sum(mu[b] for b in range(n) if subset(b,k))+
             sum(nu[c] for c in range(n) if subset(k,c))-N for k in range(n))
    return lo,hi

def enumerate_couplings(n,N):
    examples={}
    rows=0
    for tab in it.combinations_with_replacement(list(it.product(range(n),repeat=2)),N):
        rows+=1
        key=margin(tab,n);h=sum(not subset(b,c) for b,c in tab)
        rr=examples.get(key)
        if rr is None:examples[key]=[h,h]
        else:
            rr[0]=min(rr[0],h)
            rr[1]=max(rr[1],h)
    for (mu,nu),ab in examples.items():
        assert tuple(ab)==interval(mu,nu)
    return dict(tasks=n.bit_length()-1,mass=N,couplings=rows,marginal_pairs=len(examples))

def complete_logger_law(tab,numerator=3,denominator=8):
    # Truth is two independent fair bits; a receiving arm prints it with
    # bit flips precisely off the success subset. Logger reveals only
    # selected arm, both task responses and sealed truth.
    h={}
    for vals,t in it.product(tab,range(4)):
        for arm in (0,1):
            ans=t^(3^vals[arm]);key=arm,ans,t
            h[key]=h.get(key,0)+(numerator if arm else denominator-numerator)
    return h

if __name__=='__main__':
    results=[enumerate_couplings(4,n) for n in range(1,7)]
    results += [enumerate_couplings(8,n) for n in (1,2,3)]
    no_harm=[(0,2),(1,3)]
    high_harm=[(0,3),(1,2)]
    assert interval(*margin(no_harm,4))==(0,1)
    assert complete_logger_law(no_harm)==complete_logger_law(high_harm)
    assert sum(c.bit_count()-b.bit_count() for b,c in no_harm)==2
    best=[(0,1),(0,2),(0,2),(0,2),(3,1),(3,1),(3,3),(3,3)]
    worst=[(0,1),(0,1),(0,3),(0,3),(3,1),(3,2),(3,2),(3,2)]
    assert margin(best,4)==margin(worst,4)==((4,0,0,4),(0,3,3,2))
    assert interval(*margin(best,4))==(2,4)
    assert [sum(not subset(b,c) for b,c in tab) for tab in (best,worst)]==[2,4]
    assert complete_logger_law(best)==complete_logger_law(worst)
    both_up0=[(0,0),(0,3),(1,3)]
    both_up1=[(0,3),(0,3),(1,0)]
    assert complete_logger_law(both_up0)==complete_logger_law(both_up1)
    assert interval(*margin(both_up0,4))==(0,1)
    assert interval((3,0,0,0),(0,1,1,1))==(0,0)
    assert interval((0,0,0,3),(0,0,0,3))==(0,0)
    assert interval((0,3,0,0),(0,0,3,0))==(3,3)
    print(json.dumps(dict(exhaustive=results, forced_positive_harm_eighths=[2,4],
         two_types_same_complete_selected_law=True, both_tasks_gain_three_types=True,
         sampled_probability_fixture='3/8 for challenger, 5/8 for baseline'),sort_keys=True,indent=2))
