"""All effective draws for a fixed-ternary alphabet obstruction to modal selection."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def tree(k):
    words=[None]+[''.join(bs) for n in range(k+1) for bs in product('01',repeat=n)]
    idx={s:i for i,s in enumerate(words)}
    w=len(words)
    assert w==2**(k+1)
    def succ(v,b):
        string=words[v]
        if not string:return v
        return idx[string[1:]] if string[0]==b else 0
    row=tuple((succ(v,'0'),succ(v,'1'),min(v+1,w-1) if v else 0) for v in range(w))
    return words,row


def replay(k):
    words,base=tree(k)
    w=len(words)
    m=2**k
    o=tuple(int(v==1) for v in range(w))
    key=w-1
    reachable={1}
    for i in range(1,w-1):
        assert key not in reachable
        reachable={z for a in reachable for z in base[a]}
        assert reachable==set(range(int(i==1),i+2))
    # Binary-only truth tables force singleton cylinders and all unequal labels.
    outcomes=[]
    for i in range(w):
        answer=[]
        for bs in product((0,1),repeat=k):
            z=i
            for b in bs:z=base[z][b]
            assert z in (0,1)
            answer.append(o[z])
        outcomes.append(tuple(answer))
    assert len(set(outcomes))==w
    if k>=2:assert tuple(1-i for i in outcomes[key]) not in outcomes
    ids={}
    def update(v,choice):
        return tuple(ids.setdefault((v[x],v[y],v[choice if i==key else a]),len(ids)+2)
                     for i,(x,y,a) in enumerate(base))
    target=o
    for _ in range(k):
        target=update(target,key)
    # Draw a per-date table: each of m length-k successors has weight 1,
    # the empty string has weight 2; the latter is the unique mode.
    dist=Counter({(o,False):1})
    raw=Counter({(o,False):1})
    for j in range(k):
        nxt=Counter()
        cnt=Counter()
        for (v,bad),weight in dist.items():
            for choice in list(range(m,w))+[1]:
                tag=(update(v,choice),bad or choice==1)
                nxt[tag]+=weight*(2 if choice==1 else 1)
                cnt[tag]+=raw[(v,bad)]
        dist,raw=nxt,cnt
    assert sum(dist.values())==(m+2)**k and sum(raw.values())==(m+1)**k
    assert all((v==target)==(not bad) for v,bad in dist)
    assert sum(q for (v,_),q in dist.items() if v==target)==m**k
    assert sum(q for (v,_),q in raw.items() if v==target)==m**k
    modal=o
    for _ in range(k):modal=update(modal,1)
    assert modal[key]!=target[key]
    return dict(k=k,width=w,T=w-2+k,effective_tapes=(m+1)**k,
                success=str(Q(m,m+2)**k),residual_tuples=len(dist))


def checks():
    finite=[replay(k) for k in range(1,6)]
    k=12
    m=2**k
    assert (m+2)**k*99<m**k*100
    assert Q(m,m+2)**k>=1-Q(2*k,m+2)>Q(99,100)
    return dict(exhaustive=finite,high_example=dict(k=k,width=2*m,T=2*m-2+k,
                success=str(Q(m,m+2)**k),status='exact formula only'))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be active.')
    print(checks())
