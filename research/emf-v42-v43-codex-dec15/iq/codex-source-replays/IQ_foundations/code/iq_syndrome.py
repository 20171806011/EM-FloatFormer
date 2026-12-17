#!/usr/bin/env python3
"""Short explicit linear codes for the ideal QPSK subproblem. All error
certificates are rational. No training, sampling, GPU or device measurements.
See PROOFS.zh.md section 1.12 for the decision rules and inequalities."""
from collections import Counter,defaultdict
from functools import cache
from fractions import Fraction as F
from hashlib import sha256
from math import comb
import json
from iq_bound import S,phi,exp100
from iq_frontier import D,Qhi,show
N=384
def mul(a,b):return ((a&1)*b)^(((0,2,3,1)[b])*(a>>1))
def quad(x,y):return mul(x,x)^mul(x,y)^mul(2,mul(y,y))

def codes(bits):
    assert bits in (12,14,16)
    rows=[]
    for i in range(N//2):
        if bits==16:
            # A fixed table. No PRNG state and no learned seed.
            h=sha256(('EMF-CODE/0/%d'%i).encode('ascii')).digest()
            pair=tuple(int.from_bytes(h[j:j+2],'little')for j in (0,4))
        else:
            x,y,u,v=[(i>>(2*k))&3 for k in range(4)]
            w=[x,y,quad(x,y),u,v]+([quad(u,v)] if bits==14 else [])+[1]
            pair=tuple(sum(mul(m,a)<<(2*s) for s,a in enumerate(w)) for m in (1,2))
        rows.append(pair)
    return rows

def count_edits(bits):
    # For each weight k, count (edit e, binary offset u), |u|=k, Hu=He.
    # Direct enumeration of the first three terms and, independently, the
    # full dual weight enumerator via the binary Krawtchouk recurrence.
    rows=codes(bits)
    A=[x for p in rows for x in p]
    E=[(a,b,a^b)for a,b in rows]
    freq=Counter(a^b for i,t in enumerate(E)for u in E[:i]for a in t for b in u)
    assert sum(freq.values())==D
    early=[freq[0],sum(freq[x]for x in A),sum(freq[x^y]for i,x in enumerate(A)for y in A[:i])]
    # A pair of bit sets represents all active characters of one symbol.
    masks=[tuple(sum(((row[j]>>bit)&1)<<i for i,row in enumerate(rows))for j in (0,1))
           for bit in range(bits)]
    weights=defaultdict(int);r=s=0
    for i in range(1<<bits):
        if i:
            p,q=masks[(i&-i).bit_length()-1];r^=p;s^=q
        a=576-4*(r|s).bit_count()
        j=r.bit_count()+s.bit_count()
        weights[j]+=(a*a-2*a-576)//2
    assert weights[0]==D # full row rank
    nk=[0]*(N+1)
    for j,t in weights.items():
        left=0;cur=1
        for k in range(N+1):
            nk[k]+=t*cur
            num=(N-2*j)*cur-(N-k+1)*left
            assert num%(k+1)==0
            left,cur=cur,num//(k+1)
    assert all(v>=0 and v%(1<<bits)==0 for v in nk)
    nk=[v>>bits for v in nk]
    assert nk[:3]==early and sum(nk)==D*(1<<(N-bits))
    return nk

# The following two routines are executable reference implementations.
# Statistics use unit variance, bit 0 = positive sign. Input length 384.
@cache
def flat(bits):return tuple(x for row in codes(bits)for x in row)
def encode(old,bits):
    assert len(old)==N
    value=0
    for a,z in zip(flat(bits),old):
        if z<0:value^=a
    return value
def accepts(reference,label,bits):
    assert len(reference)==N and 0<=label<2**bits
    hard=encode(reference,bits)
    if bits==12:
        return hard==label and all(abs(x)>=.22 for x in reference)
    if bits==14:
        (a,i),(b,_)=sorted((abs(z),i) for i,z in enumerate(reference))[:2]
        return (hard==label and a+b>=.35) or ((hard^flat(bits)[i])==label and b-a>=.35)
    # Minimum sum of absolute values across bit flips for the target syndrome.
    # Sparse version of the two-table DP. Every remaining flip costs
    # >= 0, so no term above the fixed threshold can become feasible.
    # Python container overhead is not counted in the old-state width.
    target=label^hard
    if not target:return True
    cost={0:0.}
    for v,z in zip(flat(bits),reference):
        w=abs(z)
        if w>1.70:continue
        nxt=cost.copy()
        for u,t in cost.items():
            x=t+w
            if x<=1.70 and x<nxt.get(u^v,2.):
                if (u^v)==target:return True
                nxt[u^v]=x
        cost=nxt
    return False
def round10(q):
    return (str(-((-q.numerator*10**10)//q.denominator)).zfill(11)[:-10]+'.'+
            str(-((-q.numerator*10**10)//q.denominator)).zfill(11)[-10:])
def summary(bits,nk):
    codebytes=b''.join(x.to_bytes(2,'little')for x in flat(bits))
    return dict(old_bits=bits,static_column_bits=N*bits,first_offset_counts=nk[:6],
         weights_digest=sha256((','.join(map(str,nk))).encode()).hexdigest(),
         column_u16le_digest=sha256(codebytes).hexdigest())
def simultaneous():
    old=N*Qhi(489)
    # Five new captures with 12 bits. Any disagreeing coordinate must
    # be confidently wrong. First terms are exact, tails geometrically bounded.
    a=count_edits(12);assert a[:3]==[0,2688,4028928]
    q=Qhi(469)
    # a_k <= D C(N,k). Successive binomial terms past k=7 shrink by <1/2.
    assert q*N<1
    z=sum(a[k]*q**k for k in range(1,8))+2*D*comb(N,8)*q**8
    f5=old+N*Qhi(425)+z
    assert 447**2<20*10000 and f5<F(1,100)
    b=count_edits(14);assert b[:3]==[0,0,1286976]
    # Four captures: require both smallest signed statistics to sum
    # to >= 0.35. k wrong signs imply the full k-sum test.
    assert 765**2>2*540**2 and 835**2>2*590**2
    assert F(167,40)**2/2>F(87,10)
    assert exp100(870)[0]>6000*S
    # For k>=3, Q(4.175 sqrt(k)) <= exp(-8.7k) <= 1/6000^k.
    tail=sum(F(b[k],6000**k)for k in range(3,N+1))
    f4=old+comb(N,2)*Qhi(540)+b[2]*Qhi(590)+tail
    assert f4<F(1,100)
    return [dict(**summary(12,a),R=5,failure_upper=round10(f5)),
            dict(**summary(14,b),R=4,failure_upper=round10(f4),k_ge_3_upper=round10(tail))]

# Error probabilities for the sum-of-negative-parts decision rule.
# Intermediate fixed point unit 10^-100 to handle very rare large k.
UNIT=10**100
def one_bit(mean,upper,H=170):
    # Y~N(mean/100,1), loss=(-Y)_+. For a lower bound on success
    # round loss UP, and for an upper bound round DOWN.
    steps=[phi(mean+j+int(upper))for j in range(H+1)]
    if upper:return [steps[0][1]]+[steps[j][1]-steps[j-1][0]for j in range(1,H+1)]
    out=[steps[0][0]]+[steps[j][0]-steps[j-1][1]for j in range(1,H+1)]
    assert min(out)>=0
    return out
def step(poly,pmf,upper):
    v=[0]*len(pmf)
    for i,q in enumerate(poly):
        if q:
            for j in range(len(v)-i):v[i+j]+=q*pmf[j]
    a=S-1 if upper else 0
    return [(x+a)//S for x in v]
def marginal():
    assert 282**2<80000<283**2
    low=one_bit(282,False)
    same=one_bit(283,True)
    opp=one_bit(-282,True)
    a=[UNIT];b=[[UNIT]]
    for _ in range(N):
        a=step(a,low,False)
        b.append(step(b[-1],same,True))
    miss=N*Qhi(489)+1-F(sum(a),UNIT)
    nk=count_edits(16);assert nk[:3]==[5,909,260757]
    c=[UNIT];terms=[]
    for k in range(41):
        x=b[N-k];acc=0
        for i,w in enumerate(c):
            acc+=w*sum(x[:171-i])
        terms.append(F(nk[k]*acc,D*UNIT**2))
        c=step(c,opp,True)
    # For k>=41, use a Chernoff bound for the k altered bits.
    assert exp100(482)[1]<125*S and exp100(400)[0]>54*S
    tail=sum(F(nk[k]*125,D*54**k)for k in range(41,N+1))
    reject=N*Qhi(489)+sum(terms)+tail
    assert max(miss,reject)<F(1,100)
    return dict(**summary(16,nk),R=2,miss_upper=round10(miss),FA_upper=round10(reject),
           first_contributions_FA_upper=[round10(x)for x in terms[:6]],tail_after_40_upper=round10(tail))
def main():
    return dict(scope='same QPSK population; six old captures; fixed explicit binary columns; no fitting',
                marginal=marginal(),simultaneous=simultaneous())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(main(),indent=2,sort_keys=True))
