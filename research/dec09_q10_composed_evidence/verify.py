"""Exact synthetic coherent windows, legal pilot substitutions, and cache coloring."""
from fractions import Fraction as F
from itertools import combinations, product

ONE=(F(1),F(0))
I=(F(0),F(1))
POW_I=[ONE,I,(-ONE[0],F(0)),(F(0),-I[1])]
BASE=(F(3,5),F(4,5))
THRESHOLD=F(7,10)


def add(z,w):
    return z[0]+w[0],z[1]+w[1]


def scale(z,a):
    return z[0]*a,z[1]*a


def mul(z,w):
    return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])


def power(z):
    return z[0]**2+z[1]**2


def emit(z):
    # One nonoverlapping four-sample contiguous aperture generated with a
    # stable shared oscillator: no film or archive input.
    return tuple(mul(z,p) for p in POW_I)


def coherent_decode(window):
    z=(F(0),F(0))
    for n,v in enumerate(window):
        z=add(z,mul(v,POW_I[-n%4]))
    return scale(z,F(1,4))


def make_truth(s,k,replace=None,phase_relative=False):
    a=mul(POW_I[k],BASE)
    b=scale(mul(I,a),s)
    coeff=[a,b]
    if replace is not None:
        coeff[replace]=mul(I,coeff[replace]) if phase_relative else ONE
    return [emit(v) for v in coeff]


def compose_on_samples(record, word, out=0):
    # H omits its 1/sqrt(2) on *both* channels; power is divided by 2 per H.
    a,b=record
    sat=1
    for op in word:
        if op=="D":
            a=tuple(mul(I,z) for z in a)
        elif op=="H":
            a,b=(tuple(add(z,w) for z,w in zip(a,b)),
                 tuple(add(z,scale(w,F(-1))) for z,w in zip(a,b)))
            sat*=2
        else:
            raise ValueError(op)
    return power(coherent_decode((a,b)[out]))/sat


AFTER="HD"    # Chronological text: H then D.
BEFORE="DH"


def effect(s,k,word,relative=False):
    p=compose_on_samples(make_truth(s,k),word)
    return tuple(abs(compose_on_samples(make_truth(s,k,j,relative),word)-p)
                 for j in range(2))


def sig(s,k,kind):
    if kind=="numeric":
        return (s,)
    if kind=="after":
        return s, k%2
    if kind=="before":
        return s,k
    raise ValueError(kind)


def chromatic_number(v,edges):
    ns=[{w for w in range(v) if tuple(sorted((i,w))) in edges} for i in range(v)]
    order=sorted(range(v),key=lambda i:-len(ns[i]))
    if not edges:
        return 1
    def feasible(n):
        col={}
        def run(q,used):
            if q==len(order):
                return True
            u=order[q]
            bad={col[w] for w in ns[u] if w in col}
            for c in range(min(n,used+1)):
                if c not in bad:
                    col[u]=c
                    if run(q+1,max(used,c+1)):
                        return True
                    del col[u]
            return False
        return run(0,0)
    return next(n for n in range(2,v+1) if feasible(n))


def min_cache(rects,kind):
    states=list(product([-1,1],range(4)))
    E=set()
    for i,j in combinations(range(8),2):
        si,ki=states[i]; sj,kj=states[j]
        li,ui=rects[ki]; lj,uj=rects[kj]
        if sig(si,ki,kind)!=sig(sj,kj,kind) and max(li,lj)<=min(ui,uj):
            E.add((i,j))
    return chromatic_number(8,E)


def main():
    mats={tuple(w) for n in range(10) for w in product("HD",repeat=n)}
    for s in [-1,1]:
        for w,out in product(mats,range(2)):
            assert len({compose_on_samples(make_truth(s,k),w,out) for k in range(4)})==1
    print(f"arbitrary-depth finite replay: {len(mats)} words x 8 baseline recordings x 2 output powers")
    recorded=[]
    for s,k in product([-1,1],range(4)):
        rec=make_truth(s,k)
        for j in range(2):
            arm=make_truth(s,k,j)
            assert arm[j] != rec[j] and arm[1-j] == rec[1-j]
            assert all(sum(map(power,win))==4 for win in arm+rec)
            assert coherent_decode(arm[j])==ONE
        before=compose_on_samples(rec,BEFORE)
        after=compose_on_samples(rec,AFTER)
        ea=effect(s,k,AFTER)
        eb=effect(s,k,BEFORE)
        z1=coherent_decode(rec[0]); z2=coherent_decode(rec[1])
        assert before==1+s and after==1
        assert ea==(abs(z2[0]),abs(z1[0]))
        assert eb==(1-z1[0],1-z2[0])
        sa=tuple(a>THRESHOLD for a in ea)
        sb=tuple(b>THRESHOLD for b in eb)
        assert sa==(k%2==0,k%2==1)
        assert sb==(z1[0]<0,z2[0]<0)
        assert min(abs(x-THRESHOLD) for x in ea+eb)>=F(1,10)
        recorded.append((s,k,sa,sb))
    assert len({(s,sa) for s,k,sa,sb in recorded})==4
    assert len({(s,sb) for s,k,sa,sb in recorded})==8
    for s,w in product([-1,1],mats):
        # The same allowed word, but relative instead of anchored substitutions.
        assert len({effect(s,k,w,True) for k in range(4)})==1
    print("16 lawful non-null anchored twins; ordered provenance bins = 4 (H then D), 8 (D then H)")
    print(f"{len(mats)*2} parent-word relative-edit controls invariant to common phase")
    xs=[coherent_decode(make_truth(1,k)[0])[0] for k in range(4)]
    for e in [F(k,200) for k in range(201)]:
        r=[(x-e,x+e) for x in xs]
        c=1 if e<F(1,10) else 2 if e<F(7,10) else 3 if e<F(4,5) else 4
        assert min_cache(r,"numeric")==2
        assert min_cache(r,"after")==min(4,2*c)
        assert min_cache(r,"before")==2*c
    r=[(abs(x),abs(x)) for x in xs]
    assert [min_cache(r,j) for j in ("numeric","after","before")]==[2,2,4]
    print("independent exact conflict coloring: 201 noise radii in three objectives")
    print("signed read: numeric 2 always; H then D 2/4; D then H 2/4/6/8")
    print("unsigned noiseless: numeric 2; H then D 2; D then H 4")
    print("synthetic samples only; never opened a real or sealed recording")


if __name__=="__main__":
    main()
