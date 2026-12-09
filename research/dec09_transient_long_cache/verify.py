"""Independent exact Q5 check: no model, generated RF, or recorded RF."""
from collections import Counter
from itertools import product

def modulated(n,j,k,z):
    # Three orthogonal channels scaled by 8; real +/- phases are coherent.
    return [(32 if t==0 else 0, (-8 if (t>=k)^bool(z) else 8),
             int(t==j)) for t in range(n)]

def rel(s,g):
    return tuple(int(s[i][1]*s[i+g][1]<0) for i in range(len(s)-g))

def occur(s):
    return tuple(s[t][2] for t in range(1,len(s)))

def lag_sig(n,g,k):
    m=n-g
    return tuple(int(max(0,k-g)<=i<=min(k-1,m-1)) for i in range(m))

def membership_class(k):
    if k<=2:return k-1
    if k<=6:return 2
    return k-4

def peak_register(trace,g):
    event=0                           # pending shares J=1's label
    phase=5 if trace[0][1]>0 else 6    # pending baseline sign
    mem=[]
    for t,(_,pi,marker) in enumerate(trace[1:],start=1):
        if marker:
            event=t-1                 # unconditional overwrite
        if (phase==5 and pi<0) or (phase==6 and pi>0):
            phase=membership_class(t)
        mem.append((event,phase))
        assert 0<=event<8 and 0<=phase<8
    assert 0<=phase<5
    patterns=[lag_sig(len(trace),g,k) for k in (1,2,3,7,8)]
    return event+1,patterns[phase],mem

def main():
    n,g=9,6
    js=range(1,n)
    allstates={}
    directions=Counter()
    for j,k,z in product(js,js,(0,1)):
        s=modulated(n,j,k,z)
        ev=occur(s)
        rv=rel(s,g)
        assert rv==lag_sig(n,g,k)
        x,y,live=peak_register(s,g)
        assert x==j and y==rv
        assert sum(ev)==1 and ev[j-1]
        strongest=max(range(n),key=lambda t:sum(v*v for v in s[t]))
        assert strongest==0
        directions[strongest,s[strongest]]+=1
        allstates[j,k,z]=(ev,rv)
    assert set(directions.values())=={64}
    linked=[v for (j,k,_),v in allstates.items() if j==k]
    independent=list(allstates.values())
    for f in (0,1):
        l=Counter(v[f] for v in linked)
        m=Counter(v[f] for v in independent)
        assert {r:8*v for r,v in l.items()}==m
    assert len(set(linked))==8 and len(set(independent))==40
    assert len({v[1] for v in linked})==5
    assert occur(modulated(n,1,2,0))==occur(modulated(n,1,8,0))
    assert modulated(n,1,2,0)[1]==modulated(n,1,8,0)[1]
    assert rel(modulated(n,1,2,0),g)!=rel(modulated(n,1,8,0),g)
    print('9 windows, lag 6: marker 8 classes, relationship 5 classes, linked joint 8, independent joint 40.')
    print('Lag-6 reset classes (candidate boundaries):',[[k for k in js if membership_class(k)==i] for i in range(5)])
    print('All 128 waveform states: peak 6-bit independent protocol exact on all terminal tasks; linked marker-only protocol uses 3 bits.')
    print('Per-task-family marginal distributions identical, including phase-query answer vectors; strongest window retains only the initial sign.')
    count=0; words=0
    for n in range(2,45):
        for g in range(1,n):
            s={rel(modulated(n,1,k,0),g) for k in range(1,n)}
            assert len(s)==min(n-1,2*(n-g)-1)
            count+=1;words+=n-1
    print(f'Independent phase-chain enumeration: {count} timing settings and {words:,} reset locations.')

if __name__=='__main__':main()
