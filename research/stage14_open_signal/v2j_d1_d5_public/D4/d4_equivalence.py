"""D4 synthetic moment-equivalence witnesses. Python >=3.10, no I/O.

Input only: numeric W,C,A,S entries in SENTINEL_SUMMARY.json @
523eae920b8dc69e90185380dca08dee08d02ca5. C,A,S: mean |center|,
mean |halfwidth|, mean signed halfwidth error (samples). This is an
algebraic inverse construction, NOT a calibration, fit, recovered record,
generator replay, or model run. Per-cell nuisance strengths are allowed.

For each P/H cell, three distinct synthetic error arrays have exactly the
same 512 pair bits and three means. Even the member pass bits agree
between pull and moving clip. There is ONE common integer target table
per split; each pair shares a duration and differs only by translation.
Both precisions use these identical targets. Both normalized endpoint
outputs are representable in binary32. No signal or reader is assumed.
The ID cell is the same nuisance control in all three worlds.

- Pull: toward the training-law population midpoint h=544 on the two
  wider bins, with a common slope per cell up to <2 samples rounding.
- Clip: clip ideal endpoints to a window following the true center;
  radius differs by <2 samples from a fixed value in each cell. This
  is NOT clipping to one absolute window shared by the translated twins.
- Reverse: swap some predicted left/right endpoints; ordinary residual
  errors have ZERO aggregate signed width bias before reversal in P/H.
  They can still cause failures. This is NOT a permutation of twin rows.
All include center error and the same small positive-error P component;
pure inward errors could not yield that component. ID uses nonzero
ordinary residual bias and no swaps. The constructions prove aggregate
non-identifiability with nuisance errors, NOT universal causal diagnoses.
"""
from fractions import Fraction as Q
from math import ceil, floor, fsum
from struct import pack, unpack

CELLS = [
    ('P', 'fp32', 432, 13.344511955976486, 61.991573721170425, -61.906379133462906),
    ('P', 'bf16', 432, 13.346394687891006, 61.99816486239433, -61.91325268149376),
    ('ID', 'fp32', 512, 10.368542045354843, 9.742426306009293, -0.7206573784351349),
    ('ID', 'bf16', 512, 10.370591044425964, 9.73958534002304, -0.7226852178573608),
    ('H', 'fp32', 424, 10.950851857662201, 85.23244619369507, -85.23244619369507),
    ('H', 'bf16', 424, 10.949305921792984, 85.2350705564022, -85.2350705564022),
]
N = 512
MU = 544
BIG = 1216

def allocate(total, ids):
    """Nonnegative dyadic total, nearly uniform; fraction on first id."""
    if not ids:
        assert not total
        return {}
    whole, residue = divmod(total,1)
    base, extra = divmod(whole, len(ids))
    x = {i: Q(base + int(j >= len(ids)-extra)) for j,i in enumerate(ids)}
    x[ids[0]] += residue
    assert sum(x.values()) == total
    return x

def make(row, world):
    tag, prec, W, C, A, S = row
    C,A,S = map(Q,(C,A,S))
    pos, neg = N*(A+S), N*(A-S)
    k = {'P':32,'H':0,'ID':256}[tag]
    small = 400 if tag=='ID' else 880
    mid = 640 if tag=='ID' else 960
    U,M,T = [ [j+s for s in (0,N) for j in r] for r in
             (range(k),range(k,W),range(W,N)) ]
    targets = []
    for i in range(2*N):
        j = i%N
        lo = (128+j%256) if tag=='ID' else 256+j
        hi = 3840+j
        h = small if j<k else mid if j<W else BIG
        l = lo if i<N else hi
        assert {'ID':288<=h<=800 and lo<=2560 and hi>=3840,
                'P':864<=h<=1408 and 256<=lo<=1792 and 2816<=hi<=4929,
                'H':960<=h<=1280 and 192<=lo<=1600 and 3200<=hi<=5121}[tag]
        assert hi+2*h<=8192-64
        targets.append((l,l+2*h))
    rev = set()
    d = {}  # positive = half-width loss
    if tag=='ID':
        d.update(allocate(neg,M))
    elif world=='pull':
        alpha = neg/(len(M)*(mid-MU)+len(T)*(BIG-MU))
        tail_mass = floor(alpha*len(T)*(BIG-MU))
        d.update(allocate(neg-tail_mass,M))
        d.update(allocate(tail_mass,T))
    elif world=='clip':
        base = neg - len(T)*(BIG-mid)
        radius = mid-base/(len(M)+len(T))
        d.update(allocate(base,M+T))
        for i in T:
            d[i] += BIG-mid
    else:
        n = {'P':19,'H':26}[tag]
        rev = set(T[:n])  # one early member per selected failed pair
        pre_total = (neg-pos)/2
        # Pre-swap positive half-widths. On swap the sign alone flips.
        pre = allocate(pre_total,T[:n])
        d.update({i: BIG+v for i,v in pre.items()})
        rem = neg - n*BIG - pre_total
        d.update(allocate(len(M)+rem%1,M))
        d.update(allocate(floor(rem)-len(M),T[n:N-W]))
        d.update({i:Q(0) for i in T[N-W:]})
    assert sum(d.values())==neg
    Y = {i:-v for i,v in d.items()}
    Y.update(allocate(pos,U))
    # Integer endpoint quotas plus a few exactly representable binary
    # residuals at small endpoint locations. The paired corrections
    # preserve the width totals and adjust the absolute center total.
    adj = {i:(v-int(v))*(1 if i in rev else -1) for i,v in Y.items()}
    center_left = 2*N*C - 40*len(T)-sum(adj.values())
    budget = ceil(center_left)
    c = allocate(budget,U+M)
    c.update({i:Q(40) for i in T})
    c = {i:ci+adj[i] for i,ci in c.items()}
    q = (budget-center_left)/2
    r,s = M[1:3]
    Y[r] += q
    Y[s] -= q
    c[r] -= q
    c[s] = -c[s]+q
    assert sum(map(abs,c.values()))==2*N*C
    assert sum(Y.values())==2*N*S and sum(map(abs,Y.values()))==2*N*A
    if tag!='ID':
        if world=='pull':
            for i in M+T:
                h = mid if i in M else BIG
                assert MU < h+Y[i] < h
                assert abs(Y[i]+alpha*(h-MU))<2
        if world=='clip':
            for i in M+T:
                h = mid if i in M else BIG
                cap = h+Y[i]
                assert 0<cap<h and abs(cap-radius)<2
                l,u=targets[i]
                center=(l+u)//2
                assert (max(l,center-cap),min(u,center+cap)) == (l-Y[i],u+Y[i])
        if world=='reverse':
            assert sum(-2*BIG-v if i in rev else v for i,v in Y.items())==0
    outputs=[]
    for i,(l,u) in enumerate(targets):
        a,b = (l+c[i]-Y[i])/8192, (u+c[i]+Y[i])/8192
        assert 0<=a<=1 and 0<=b<=1
        assert (a>b)==(i in rev)
        fp = unpack('ff',pack('ff',float(a),float(b)))
        assert fp==(a,b), (tag,prec,world,i,a,b,fp)
        outputs.append(fp)
    # Alternate which twin comes first, then stack all firsts and seconds.
    order = [i if i%2==0 else (i+N)%(2*N) for i in range(2*N)]
    return [targets[i] for i in order],[outputs[i] for i in order]

def evaluate(targets,outputs):
    pairs=[(8192*a-l,8192*b-r) for (a,b),(l,r) in zip(outputs,targets,strict=True)]
    ok = [max(abs(l),abs(r))<=128 for l,r in pairs]
    bits = tuple(ok[i] and ok[i+N] for i in range(N))
    def avg(fn):
        return fsum(fn(l,r) for l,r in pairs)/(2*len(pairs))
    summary = (sum(bits),avg(lambda l,r:abs(l+r)),avg(lambda l,r:abs(r-l)),avg(lambda l,r:r-l))
    widths={h:[] for h in (960,BIG)}
    for (l,r),(a,b) in zip(targets,outputs,strict=True):
        h=(r-l)//2
        if h in widths:
            widths[h].append(4096*(b-a))
    D = None
    if widths[BIG]:
        D=fsum(widths[BIG])/len(widths[BIG])-fsum(widths[960])/len(widths[960])
    return summary, bits, ok, sum(a>b for a,b in outputs), D

def main():
    assert __debug__
    base={}
    for row in CELLS:
        print(row[0],row[1], 'W,C,A,S=',*row[2:])
        seen=[]
        for model in ('pull','clip','reverse'):
            t,o = make(row,model)
            assert base.setdefault(row[0],t)==t
            summary,bits,ok,R,D=evaluate(t,o)
            assert summary==row[2:]
            assert bits == tuple(i<row[2] for i in range(N))
            if model=='clip':
                assert seen[0][1]==ok
            seen.append((o,ok))
            if D is not None:
                assert {'pull':D>100 and R==0,'clip':abs(D)<2 and R==0,'reverse':R>0}[model]
                print(' ',model,'reversed',R,'D',round(D,6),'member_pass',sum(ok))
        if row[0]!='ID':
            assert len({tuple(rec[0]) for rec in seen})==3
        else:
            assert seen[0]==seen[1]==seen[2]
    print('PASS: 18/18 exact W,C,A,S; identical pair masks; same targets; binary32 outputs')

if __name__=='__main__':
    main()
