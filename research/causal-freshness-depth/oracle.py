"""Independent physical-coordinate, exact arithmetic checks. No imported proof data."""
import itertools as it
from fractions import Fraction as Q
from math import gcd, lcm, comb
import json

if not __debug__:
    raise RuntimeError("assertions are required")


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def step(z,A):
    return tuple(dot(z,col) for col in zip(*A))


def int_scale(values):
    d=lcm(*(x.denominator for x in values))
    return tuple(x.numerator*(d//x.denominator) for x in values)


def primitive(v):
    d=gcd(*v)
    return tuple(x//d for x in v) if d else v


def add_to_basis(dic,v):
    for i in range(len(v)):
        if v[i]:
            if i not in dic:
                dic[i]=primitive(v)
                return True
            b=dic[i]
            v=primitive(tuple(x*b[i]-y*v[i] for x,y in zip(v,b)))
    return False


def make(N,r,m,s):
    """Return row-oriented edge kernels, traits and unnormalized live rows."""
    n=N-1
    H=range(N)
    slots=[(i,j) for i in range(n,r,-1) for j in range(i)]
    L=len(slots)
    assert 1<=r<n and L==comb(N,2)-comb(r+1,2)
    slots.append((1,0))
    # Contrast evaluations at pure hidden states (not posterior updates).
    contrast=[[Q(1) if i==0 else Q(int(a==n))-Q(1,2) if i==n
               else Q(int(a==i)-int(a==0)) for a in H] for i in H]
    B={}
    for row in contrast:
        assert add_to_basis(B,int_scale(row))
    traits=[tuple(Q(1,2)+x/4 for x in contrast[i]) for i in range(1,r+1)]
    assert all(0<t<1 for row in traits for t in row)
    def state(i,j,t):
        d=Q(1,8) if j else Q(0)
        row=tuple((Q(1,2) if b==n else (Q(1,2)-t-d)/n)
                  +t*(b==i)+d*(b==j) for b in H)
        assert sum(row)==1 and min(row)>0
        return row
    K=[[] for _ in range(L+1)]
    for a in H:
        for k,(i,j) in enumerate(slots[:-1]):
            u=1+(contrast[i][a]/4 if j else 0)
            v=u+contrast[j or i][a]/4
            lo=state(*slots[k+1],Q(0))
            hi=state(*slots[k+1],Q(1,8))
            K[k].append(tuple((u*x+v*y)/(4*L) for x,y in zip(lo,hi)))
        left=1-sum(sum(A[a]) for A in K[:-1])
        assert left>=Q(1,4)
        K[-1].append(tuple(left*x for x in state(1,0,Q(0))))
        assert min(min(A[a]) for A in K)>0 and sum(sum(A[a]) for A in K)==1
    # Independent old and new state draws; check the cut joint laws directly.
    sense=[tuple(Q(2*(y+1),s*(s+1)) if i==n else Q(1,s) for y in range(s)) for i in H]
    assert all(sum(row)==1 and min(row)>0 for row in sense)
    passive=[]
    live=[]
    for c in range(m):
        u=(s+1)**c
        prior=tuple(Q(u,1+u) if i==n else Q(1,n*(1+u)) for i in H)
        passive.append(prior)
        marg=step(prior,sense)
        assert min(marg)>0 and sum(marg)==1
        for y in range(s):
            row=tuple(prior[i]*sense[i][y] for i in H)
            live.append(row)
            assert sum(row)==marg[y]
            old=tuple(sum(prior[h]*sense[h][y]*prior[i] for h in H) for i in H)
            assert sum(old)==sum(row)
            assert (old==row)==(2*(y+1)==s+1)
            assert all(dot(old,f)==dot(row,f) for f in traits)
            for d in range(s):
                joint=tuple(sum(prior[h]*sense[h][d]*prior[i]*sense[i][y] for h in H) for i in H)
                assert joint==tuple(marg[d]*v for v in row)
    tag0=[sum(step(z,K[0]))/sum(z) for z in live]
    assert len(set(tag0))==m*s
    return K,traits,live,passive


def span_test(K,traits,live):
    """BFS of the reachable exterior-square span, with independent basis selection.
    Compound matrices computed from minors of rational physical kernel rows.
    Start from one pair of live histories, not any preselected route."""
    N=len(traits[0])
    P=list(it.combinations(range(N),2))
    mats=[]
    for A in K:
        v=int_scale([A[a][i]*A[b][j]-A[a][j]*A[b][i] for a,b in P for i,j in P])
        mats.append([v[k:k+len(P)] for k in range(0,len(v),len(P))])
    x,y=live[0],live[-1]
    start=int_scale([x[i]*y[j]-x[j]*y[i] for i,j in P])
    read=[int_scale([f[i]-f[j] for i,j in P]) for f in traits]
    B={}
    q=[((),start)]
    ranks=[]
    for k in range(len(P)+1):
        nxt=[]
        mismatch=[]
        for w,v in q:
            if any(dot(v,f) for f in read):
                mismatch.append(w)
            if add_to_basis(B,v):
                for o,A in enumerate(mats):
                    nxt.append((w+(o,),step(v,A)))
        ranks.append(len(B))
        if mismatch:
            assert k==len(K)-1
            assert mismatch==[tuple(range(k))]
            assert ranks==list(range(1,k+2))
            return ranks
        q=nxt
    raise AssertionError("no mismatch")


def profile(z,traits):
    return tuple(dot(z,f)/sum(z) for f in traits)


def exhaustive(K,traits,live,passive):
    """Independent direct all-word path sums; raw rows, no span or filtering identity."""
    N=len(traits[0])
    mats=[]
    for A in K:
        v=int_scale(list(it.chain.from_iterable(A)))
        mats.append([v[k:k+N] for k in range(0,len(v),N)])
    # common rescaling of integer trait numerators is immaterial
    frows=[tuple(int(4*x) for x in f) for f in traits]
    def same(x,y):
        return all(dot(x,f)*sum(y)==dot(y,f)*sum(x) for f in frows)
    roots=[int_scale(z) for z in live+passive]
    count=[0]*len(K)
    bad=[]
    def visit(word,rows):
        count[len(word)]+=1
        if any(not same(rows[0],z) for z in rows[1:]):
            bad.append(word)
        if len(word)<len(K)-1:
            for o,A in enumerate(mats):
                visit(word+(o,),[step(z,A) for z in rows])
    visit((),roots)
    assert count==[len(K)**k for k in range(len(K))]
    assert bad==[tuple(range(len(K)-1))]
    return count


def partitions(labels):
    if not labels:
        yield ()
        return
    for p in partitions(labels-1):
        for i in range(max(p,default=-1)+2):
            yield p+(i,)


def route_test(K,traits,live,passive,m,s):
    def raw(z):
        for A in K[:-1]:
            z=step(z,A)
        return z
    active=[raw(z) for z in live]
    old=[raw(z) for z in passive]
    lp=[profile(z,traits)[0] for z in active]
    pp=[profile(z,traits)[0] for z in old]
    assert len(set(lp))==m*s and len(set(pp))==m
    gains=[]
    for c in range(m):
        I=range(c*s,(c+1)*s)
        assert all(sum(active[j][i] for j in I)==a for i,a in enumerate(old[c]))
        weights=[sum(active[j])/sum(old[c]) for j in I]
        assert sum(weights)==1 and min(weights)>0
        assert dot(weights,lp[I.start:I.stop])==pp[c]
        gain=dot(weights,[(lp[j]-pp[c])**2 for j in I])
        assert gain>0
        gains.append(str(gain))
    def tally(vals):
        valid=total=0
        for p in partitions(len(vals)):
            total+=1
            ok=all(p[i]!=p[j] or vals[i]==vals[j] for i,j in it.combinations(range(len(vals)),2))
            valid+=int(ok)
        return [valid,total]
    initial=[profile(z,traits) for z in live]
    assert all(p==(Q(1,2),)*len(traits) for p in initial)
    early=tally(initial)
    late=tally(lp)
    assert late==[1,203] and early==[203,203]  # m=2,s=3 (collapse irrelevant D)
    return dict(active_profiles=len(set(lp)),passive_profiles=len(set(pp)),
                conditional_Brier_gain=gains,probability_word_c0=str(sum(old[0])),
                valid_vs_all_live_partitions=[early,late])


def main():
    out=[]
    m,s=2,3
    for N in range(3,9):
        for r in range(1,N-1):
            K,traits,live,passive=make(N,r,m,s)
            L=len(K)-1
            d=dict(N=N,r=r,L=L,tags=len(K),rank_by_depth=span_test(K,traits,live),
                   min_entry=str(min(min(min(A[a]) for a in range(N)) for A in K)))
            if N<=4:
                d["all_words_by_depth"]=exhaustive(K,traits,live,passive)
            d["route"]=route_test(K,traits,live,passive,m,s)
            out.append(d)
    print(json.dumps(dict(m=m,s=s,checks=out),indent=2,sort_keys=True))


if __name__=="__main__":
    main()
