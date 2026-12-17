"""Independent finite enumeration, adversarial boxes and streaming tests; stdlib only."""
import itertools
import random
from fractions import Fraction as F
from collections import Counter
import joint as j


def brute(B,R):
    # Deliberately count individual source bits, not endpoint formulas.
    out={}
    for s in range(B*R):
        a=[0]*R
        for e in range(s+1,B*R+1):
            a[(e-1)//B]+=1
            out[s,e]=tuple(a)
    return out


def inverse_audit():
    count=0
    for B,R in ((1,4),(2,5),(3,4),(4,3)):
        raw=brute(B,R)
        distinct={}
        for p,x in raw.items():
            distinct.setdefault(x,[]).append(p)
        # All integer boxes, not just those of equal calibrated width.
        bins=[(l,u) for u in range(B+1) for l in range(u+1)]
        for box in itertools.product(bins, repeat=R):
            good=[p for x,ps in distinct.items() if all(l<=a<=u for a,(l,u) in zip(x,box))
                  for p in ps]
            expected=(0,None,None)
            if good:
                a,b=zip(*good)
                expected=len(good),(min(a),max(a)),(min(b),max(b))
            assert j.summary(B,box)==expected
            count+=1
    assert not j.summary(128, [(3,2)])[0]
    print("all-box exact counts and extrema:",count)


def graph(B,R):
    raw=brute(B,R)
    labels=[]
    for q in range(B+1):
        h=j.H(B,R,q)
        code={p:j.encode(B,R,q,*p) for p in raw}
        labels.append(code)
        assert set(code.values())==set(range(h))
        if 0<q<B:
            clique=[code[p] for p,x in raw.items() if max(x)<=q]
            assert len(clique)==h and len(set(clique))==h
            assert j.palette(B,q)<=7*j.C(B,q)+6*q*q
        for p,x in raw.items():
            s,e=p
            state=0
            for t in range(B*R):
                state=j.step(B,R,q,t,state,int(s<=t<e))
                assert 0<=state<h+j.transient_allowance(B,q)
            assert state==code[p]
            for side in (-1,0,1):
                box=[(max(0,a-q),a) if side<0 else (a,min(B,a+q)) if side>0
                     else (a,a) for a in x]
                assert j.decode(B,R,q,box,state)==p
    # Conflicts at each radius q, all unordered pairs, independent direct norm.
    events=list(raw)
    hcounts=Counter()
    for n,p in enumerate(events):
        for r in events[n+1:]:
            d=max(abs(a-b) for a,b in zip(raw[p],raw[r]))
            for q in range(d,B+1):
                assert labels[q][p]!=labels[q][r]
                hcounts[q]+=1
    print(f"graph {B=} {R=}: {len(raw)} runs, {len(raw)*(len(raw)-1)//2} pairs; "
          f"conflicting pairs by q: {[hcounts[q] for q in range(B+1)]}")


def scale():
    B,R=128,64
    N=B*R
    print("q, labels, ceil(log2 labels), state headroom after transient allowance:")
    gaps=[]
    for q in range(B+1):
        h=j.H(B,R,q)
        w=(h-1).bit_length()
        slack=(1<<w)-h-j.transient_allowance(B,q)
        assert slack>=0
        if 0<q<B:
            gaps.append((slack,q))
            assert j.palette(B,q)<=7*j.C(B,q)+6*q*q
        if q in [0,1,2,9,15,64,127,128]:
            print(q,h,w,slack)
    print("least middle-regime transient slack and q:",min(gaps))

    # Exact boundary witnesses for all mid-range q using realistic B, R.
    for q in range(B):
        eps=F(q,2*B)

        def witness(p1,p2,anchor=False):
            x=j.profile(B,R,*p1)
            y=j.profile(B,R,*p2)
            assert max(abs(a-b) for a,b in zip(x,y))<=q
            z=[F(a+b,2*B) for a,b in zip(x,y)]
            if anchor:
                z[1]+=eps  # the shared central row has lower bound 1
            box=j.boxes(B,z,eps)
            for p in (p1,p2):
                assert j.decode(B,R,q,box,j.encode(B,R,q,*p))==p
            size,s,e=j.summary(B,box)
            return sum(l>0 for l,u in box),s[1]-s[0],e[1]-e[0]

        # Correct variables can both move by 2q around distinct boundaries.
        n,ds,de=witness((B-q,5*B-q),(B+q,5*B+q))
        assert n>=2 and ds==de==2*q
        # One forced row with count exactly 1; optional outer rows reach q.
        n,ds,de=witness((B-q,B+1),(2*B-1,2*B+q),anchor=True)
        assert n==1 and ds==de==B-1+q
        if q:
            assert witness((0,1),(N-1,N))==(0,N-1,N-1)
    assert j.summary(B,[(0,0)]*R)[0]==0
    # Changed row grid boundary cannot be inferred from a formula for duration.
    for p,r in [((0,1),(127,128)),((1,129),(2,129)),((127,129),(128,130))]:
        print("example",p,r,"row counts",j.profile(B,R,*p)[:2],j.profile(B,R,*r)[:2])

    # Exercising decoder and actual bit-by-bit machine, all q, exact non-grid noise.
    rng=random.Random(58433)
    count=0
    cases=[(0,1),(0,N),(N-1,N),(N-2*B+3,N),(7*B-1,7*B+2),
           (6*B,8*B-1),(1,3*B),(0,B+1),(N-2*B,N-B+1)]
    for q in range(B+1):
        for s,e in cases+[tuple(sorted(rng.sample(range(N+1),2))) for _ in range(4)]:
            # Fast-forward constant all-zero prefix; transition through end or last tick.
            state=j.step(B,R,q,0,0,0) if s else 0
            for t in range(s,min(e+1,N)):
                state=j.step(B,R,q,t,state,int(t<e))
            assert state==j.encode(B,R,q,s,e)
            w=(j.H(B,R,q)-1).bit_length()
            assert state<1<<w
            eps=F(3*q+1,6*B)
            z=[F(a,B)+eps*F(rng.randint(-4,4),4) for a in j.profile(B,R,s,e)]
            assert j.decode(B,R,q,j.boxes(B,z,eps),state)==(s,e)
            count+=1
    print("128x64 endpoint and streaming checks:",count, "; all 129 q values")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    inverse_audit()
    for b,r in ((1,14),(2,14),(3,14),(4,15),(5,14)):
        graph(b,r)
    scale()
    print("PASS")
