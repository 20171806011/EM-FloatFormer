"""Exact, finite CPU checks. No model files, external data, floating thresholds or network."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import cache
from math import comb


def parity(x,a): return (x & a).bit_count() % 2


def ceil_log2(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    return k + (x > F(2)**k)


def k4():
    # Four fixed slots. There are 8 cues; two opposite edges occur twice.
    edges = ((0,1),(2,3),*combinations(range(4),2))
    assert len(edges)==8 and all(sum(i in e for e in edges)==4 for i in range(4))
    # Validate the duplicated-rail and independent-rail laws separately, exact integer counts.
    pden=256
    weights = (pden-1,1)
    delta = 2*weights[0]
    for a,b in product(range(1,4),repeat=2):
        out = [0]*4
        for x,s,t in product(range(4),range(2),range(2)):
            y=2*(s^parity(a,x))+(t^parity(b,x))
            out[y]+=weights[s]*weights[t]
        assert out == ([pden**2]*4 if a!=b else
                       [2*(pden**2-delta),2*delta,2*delta,2*(pden**2-delta)])
    # Compute *optimal* average late error of every preset schedule by MAP at each leaf.
    # Exact nonadaptive information sets: all signal observations and the true received cue.
    @cache
    def edge_risk(a,b):
        cost=0
        for mask,s,t in product(range(4),range(2),range(2)):
            masses=[0,0]
            for x in range(4):
                masses[parity(mask,x)]+=weights[parity(x,a)^s]*weights[parity(x,b)^t]
            cost+=min(masses)
        return F(cost,16*pden**2)
    plans=list(product(range(4),repeat=4))
    def charge(plan): return sum(plan[i]==plan[j] for i,j in edges)
    risk=min(sum(edge_risk(q[i],q[j]) for i,j in edges)/8 for q in plans)
    assert risk>=F(1,32)>F(1,64)
    positive=[q for q in plans if 0 not in q]
    assert min(map(charge,positive))==1
    # Exact verification of capacity-maximizing menus reduces to useful counts
    # and matching upper witnesses, no evaluations of transcendental entropies.
    for j in range(5):
        best=max(sum((a in slots)+(b in slots) for a,b in edges)
                 for slots in combinations(range(4),j))
        assert best==4*j
        if j<=3:
            # Distinct nonzero vectors for all programmed slots, no loss.
            for slots in combinations(range(4),j):
                rail=dict(zip(slots,range(1,j+1)))
                for e in edges:
                    rows=[rail[a] for a in e if a in rail]
                    assert len(rows)==len(set(rows)) and 0 not in rows
    menus=0
    zero=0
    for q,r in product(positive,repeat=2):
        d=sum(q[i]==q[j] and r[i]==r[j] for i,j in edges)
        fused=tuple(zip(q,r))
        assert d==sum(fused[i]==fused[j] for i,j in edges)
        zero+=d==0
        menus+=1
    assert zero>0
    print('K4: %d presets incl. zero; MAP minimum average parity error %s (>1/64);'%(len(plans),risk))
    print('    1-preset minimum duplicate mass 1/8; %d/%d two-preset menus remove it.'%(zero,menus))
    # Physical outcome distribution for every x, cue and all 16 slot outputs.
    # Bad slots are genuinely fair; not replaced with zeros.
    options=((1,1,2,2),(1,2,1,2))
    risks=[{},{}]
    paths=0
    for b in [0,1]:
        for x in range(4):
            cost=[0]*4
            total=0
            for i,j in edges:
                if b==0:
                    q=next(q for q in options if q[i]!=q[j])
                else:
                    q=(2,2,2,2)
                for y in range(16):
                    yi=(y>>i)&1
                    yj=(y>>j)&1
                    w=weights[parity(q[i],x)^yi]*weights[parity(q[j],x)^yj]
                    assert w>0
                    total+=w
                    if b==0:
                        guess,= [z for z in range(4) if parity(q[i],z)==yi and parity(q[j],z)==yj]
                    else:
                        guess=(x&1)+2*yi
                    for a in range(4):
                        cost[a]+=w*parity(guess^x,a)
                    paths+=1
            assert total==8*4*pden**2
            risks[b][x]=[F(c,total) for c in cost]
    worst = [max(max(row) for row in r.values()) for r in risks]
    assert worst==[F(delta,pden**2),F(1,pden)] and max(worst)<F(1,64)
    print('    %d positive trajectories; adaptive B=0 worst %s; preset B=1 worst %s.'%(paths,*worst))
    print('    Exact optimum old bits at tolerance 1/64: adaptive 0 vs preset 1.')


def pilot():
    # Explicit physical shared / independent nuisance plus independent 1/64 flips.
    w=(63,1)
    def law(same):
        hist=[0]*4
        for h,other,a,b in product(range(2),repeat=4):
            if same: other=h
            hist[2*(h^a)+(other^b)]+=w[a]*w[b]
        return [F(x,sum(hist)) for x in hist]
    joint=law(True)
    independent=law(False)
    p=F(63,2048)
    assert joint==[(1-p)/2,p/2,p/2,(1-p)/2]
    assert independent==[F(1,4)]*4
    err=1-(1-p)**4
    assert err<F(1,8)
    assert F(3,4)**2>F(1,2)
    print('Reference: paired XOR p=%s, unpaired p=1/2, all single readings fair.'%p)
    print('    Four cells, four pairs: word-error witness %s (<1/8), old bits 0 vs 4.'%err)


def bsc():
    # p=1/10, target worst late parity error 1/8. Sums below are integers.
    def bounds(k):
        count=[comb(k,j) for j in range(k+1)]
        w=[9**(k-j) for j in range(k+1)]
        den=10**k
        m=sum(c*a for c,a in zip(count,w))
        assert m==den
        tail2=sum(c*a*a for c,a in zip(count,w))
        headlen=head=0
        # Least-energy signed profile meeting s=3/4: min(1,lambda*p_z).
        for c,a in zip(count,w):
            gap=3*den//4-head
            if gap*a<=tail2:
                assert gap>0
                if head:
                    assert 9*gap*a>=tail2
                lower=F(headlen,1)+F(gap**2,tail2)
                break
            head+=c*a
            headlen+=c
            tail2-=c*a*a
        maxsave=min(k,k-ceil_log2(lower))
        # Uniform full-column-rank linear code union bound, averaged over designs,
        # plus a uniform finite multiplier before probing (for worst parity).
        def works(d):
            if d==0: return True
            vol=total=0
            for c,a in zip(count,w):
                vol+=c
                total+=c*a*min(2**k-1,(2**d-1)*(vol-1))
            return 4*2**d*total <= (2**d-1)*(2**k-1)*den
        assert maxsave==k or not works(maxsave+1)
        d=maxsave
        while not works(d): d-=1
        return d,maxsave,works
    for k in [8,32,128,512,2048]:
        lo,hi,works=bounds(k)
        print('BSC k=%4d: guaranteed savable bits %4d; converse at most %4d.'%(k,lo,hi))
    assert works(1024)
    sparse=ceil_log2(F(3,4)**2*F(82,81)**1024)
    assert sparse>0
    print('n=1024, k=2048: dense existence B=0; adaptive single-coordinate B>=%d.'%sparse)


def finite_cut():
    # Enumerate one genuinely adaptive bank order, all noises, words, cut choices
    # and syndrome/design choices. Non-product, strictly positive exogenous noise.
    # W0 = shared noise only, W1=span{10}, W2=both. Bank order acts on the first cue.
    rows=((0,),(0,2),(0,1,2,3))
    words=range(4)
    tapes=range(8)
    masks=range(8)
    wt=(81,3,2,1,1,2,3,7)
    assert sum(wt)==100
    def rank(S):
        return 2 if S&4 else int(bool(S&2))
    def pm(S,z): return sum(wt[b] for b in tapes if (b&S)==(z&S))
    def fac(S,z): return F(2**(rank(S)+3-S.bit_count()) * wt[z],pm(S,z))
    floor=[min(fac(S,z) for S in masks) for z in tapes]
    assert max(floor)<=4 and min(floor)>0
    assert any(f<min(fac(0,z),fac(7,z)) for z,f in enumerate(floor))
    def act(m,y):
        # Encode y in chronological order. Return bank-order path, then masks.
        bank=[0,2,1] if y&1 else [0,1,2]
        q=[0,0,0]
        q[bank[1]]=rows[bank[1]][m]
        q[bank[2]]=rows[bank[2]][((y>>1)&1)^m]
        return bank,q
    def implied(m,x,y):
        bank,q=act(m,y)
        return sum((((y>>j)&1)^parity(q[b],x))<<b for j,b in enumerate(bank))
    N=0
    for m in [0,1]:
        for x in words:
            zs=[implied(m,x,y) for y in tapes]
            assert sorted(zs)==list(tapes)
            for S in masks:
                # Composite probability using retained noise marginal and fair replacement.
                null=[F(pm(S,z),100*2**(3-S.bit_count())) for z in zs]
                assert sum(null)==1
                for z,c in zip(zs,null):
                    assert 2**rank(S)*F(wt[z],100)/c==fac(S,z)
                    N+=1
                for u in words:
                    if all(parity(r,x)==parity(r,u) for b,T in enumerate(rows) if S>>b&1 for r in T):
                        assert all(pm(S,implied(m,u,y))==pm(S,zs[y]) for y in tapes)
    # Packing check: each nonzero difference, each z, all designs and several eta.
    layouts=list(product(range(4),*rows))
    C=0
    for eta in [F(1),F(3,4),F(1,2),F(1,4),F(1,8)]:
        threshold=2/eta # n=2, B=1
        for d in [1,2,3]:
            S=sum((all(not parity(r,d) for r in T))<<b for b,T in enumerate(rows))
            for z in tapes:
                cross=0
                for H,*A in layouts:
                    zp=z^sum(parity(r,d)<<b for b,r in enumerate(A))
                    cross+=(not parity(H,d) and floor[zp]>=threshold)
                assert 2**(2-rank(S))*cross<=eta*len(layouts)
                C+=1
    print('Correlated cut audit: %d path identities; %d threshold checks over %d layouts.'%(N,C,len(layouts)))
    print('    2^U by noise index:',','.join(map(str,floor)))


if __name__=='__main__':
    k4()
    pilot()
    finite_cut()
    bsc()

