#!/usr/bin/env python3
"""Pure integer/rational check of constructions and global old-memory bounds.
No input files, external packages, sampled waveforms, model, fitting or network.
Run python3 -I -B verify.py. Optional: --columns or --counts emits a TSV.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")

n, D = 384, 9*comb(192,2)
assert D == 165024

# Columns are nonnegative integers. The low bit is the constant coefficient.
def power(i):
    # Polynomial long division modulo x^7+x+1 in F2[x].
    v = 1<<i
    while v>=128:
        v ^= 0b10000011 << (v.bit_length()-8)
    return v

def omega(v):
    # Multiply each two-bit field (l,h) by omega: (h,l xor h).
    lo, hi = v & 0x155, (v>>1) & 0x155
    return hi | ((lo^hi)<<1)

pairs7  = [(power(i),power(i+23)) for i in range(192)]
pairs10 = [(256+i, omega(256+i)) for i in range(192)]
C = {b:tuple(x for row in rows for x in row) for b,rows in [(7,pairs7),(10,pairs10)]}
assert {power(i) for i in range(127)}==set(range(1,128)) and power(127)==1

def compute(rows,b):
    T = [(a,c,a^c) for a,c in rows]
    freq = [0]*(1<<b)
    for t in T:
        assert len(set(t))==3 and min(t)>0 and max(t)<1<<b
        for v in t: freq[v]+=1
    counts = [0]*(1<<b)
    for p,q in combinations(T,2):
        for x in p:
            for y in q:
                counts[x^y]+=1
    assert sum(counts)==D
    # Second count: all ordered changes, less all same-position pairs.
    for s,f in enumerate(counts):
        ordered=sum(k*freq[v^s] for v,k in enumerate(freq))
        assert 2*f==ordered-(576 if s==0 else 2*freq[s])
    print_hist=(freq.count(4),freq.count(5)) if b==7 else freq.count(1)
    assert print_hist==((59,68) if b==7 else 576)
    return counts

f7=compute(pairs7,7)
f10=compute(pairs10,10)
assert (f7[0],max(f7),f10[0],max(f10))==(1034,1298,0,288)
if sys.argv[1:]==['--columns']:
    print('i\tC7_2i\tC7_2i+1\tC10_2i\tC10_2i+1')
    for i in range(192):print(i,*pairs7[i],*pairs10[i],sep='\t')
    raise SystemExit
if sys.argv[1:]==['--counts']:
    print('syndrome\tF7\tF10')
    for s in range(1024):print(s,f7[s] if s<128 else '',f10[s],sep='\t')
    raise SystemExit
assert len(sys.argv)==1

# Executable rules on already-standardized coordinates. The proof assumes
# exact real arithmetic. These functions neither generate nor load any data.
def write(z,b):
    assert len(z)==n
    m=0
    for x,v in zip(z,C[b]):
        if x<0:m^=v
    return m

def accept(m,z,b):
    gap=write(z,b)^m
    if b==10:return gap==0 and all(abs(x)>=F(1,2) for x in z)
    pivots=[0]*7
    for x,v in zip(z,C[7]):
        if abs(x)>=F(1,5):continue
        while v:
            k=v.bit_length()-1
            if not pivots[k]:pivots[k]=v;break
            v^=pivots[k]
    while gap:
        r=pivots[gap.bit_length()-1]
        if not r:return False
        gap^=r
    return True

# Machin identity gives an upper bound for pi using alternating series.
def atan(q,L):
    return sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(L))
pi_hi=16*atan(5,21)-4*atan(239,10)
c_lo=F('0.3989422804014326')
assert 2*pi_hi*c_lo**2<1

def up(x,scale=10**15):
    return F(-((-x.numerator*scale)//x.denominator),scale)

def Q(x):
    # Odd Taylor order 119 lower bounds exp(-u) for u>=0 by the
    # Lagrange remainder sign. Integrate from 0 to x, then round Q up.
    x=F(x)
    I=x*sum((-x*x/2)**k/((2*k+1)*factorial(k)) for k in range(120))
    assert 0<I and 0<F(1,2)-c_lo*I<F(1,2)
    return up(F(1,2)-c_lo*I)

q={x:Q(x) for x in ('4.89','4.2','4','3.8','4.39','5.39')}
assert F('4.89')**2<24
old=n*q['4.89']
extra=up((1+q['3.8'])**n-1)
miss=old+n*q['4.2']
fa=old+(f7[0]+(max(f7)-f7[0])*n*q['4']+max(f7)*extra)/D
true=n*q['4.39']
neg=max(f10)*n*q['5.39']
joint=old+true+neg
assert old<=F('0.000193605078')
assert miss<=F('0.005318372700') and fa<=F('0.006700389092')
assert joint<=F('0.006265965860')
print('D and (F0,Fmax) for b=7,10:',D,(f7[0],max(f7)),(f10[0],max(f10)))
for x,v in q.items():print('Q('+x+') upper in 1e-15 units:',int(v*10**15))
for name,v in [('old',old),('7-extra',extra),('7-miss',miss),('7-FA',fa),
               ('10-true-given-old-correct',true),('10-all-negative-given-old-correct',neg),
               ('10-miss',old+true),('10-any-FA',old+neg),('10-family',joint)]:
    print(name,'upper in 1e-12 units:',int(up(v,10**12)*10**12))

# All encoders, no limit on fresh reads. Use the clean reference as a genie.
spectrum=[]
for w in range(193):
    a=3*(192-w)-w
    t=9*comb(192-w,2)-3*w*(192-w)+comb(w,2)
    assert 2*t==a*a-2*a-576
    spectrum.append(t)
assert spectrum[0]==D and min(spectrum)==-288 and spectrum.index(-288)==144
assert D==288*573
r=F(99,100)
M_random=574*r*r/(573*F(1,100)+r)
M_family=574*r
alpha64=(574*r*r/64-r)/573
p512=F(512,574)
assert 83<M_random<=84 and 568<M_family<=569
assert alpha64>F(1,100) and p512<F(99,100)
print('min spectral value:',min(spectrum),'at w =',spectrum.index(-288))
print('random, M >=',M_random,'and M=64 forces FA >=',alpha64,'if miss <=1%')
print('family, M >=',M_family,'and M=512 forces success <=',p512)
print('PASS: fixed old width minima are 7 and 10 bits under the two contracts.')
