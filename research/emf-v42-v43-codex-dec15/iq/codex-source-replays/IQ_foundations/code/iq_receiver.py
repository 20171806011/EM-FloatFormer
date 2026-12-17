#!/usr/bin/env python3
"""Small synthetic waveform regression for the analytic I/Q controllers.
No model, archived waves, RF hardware, training or scores from a holdout.
The math proof uses exact real IQ. This smoke test uses binary64.
"""
from collections import Counter
import json,math,random
from itertools import combinations,product
from iq_frontier import N,masks7,masks8,masks10

COLS={7:masks7(),8:masks8(),10:masks10()}
M=2*N
S=1/math.sqrt(2)

def wave(word,rng):
    # Rotation by pi/4 gives two Gray bit signs. Raw complex input,
    # four independent samples per symbol, known phase and alignment.
    return [complex((1-2*(w&1))*S+rng.gauss(0,S),(1-(w&2))*S+rng.gauss(0,S))
            for w in word for _ in range(4)]

def sense(waves):
    assert all(len(v)==4*N for v in waves) and waves
    ans=[];den=S*math.sqrt(4*len(waves))
    for i in range(N):
        z=sum(w[4*i+j]for w in waves for j in range(4))/den
        ans.extend((z.real,z.imag))
    return ans

def checksum(w,cols):
    value=0
    for i,b in enumerate(w):
        if b:value^=cols[i//2][i%2]
    return value

def pack(x,bits):
    w=[int(v<0)for v in x]
    if bits==384:
        return sum(b<<i for i,b in enumerate(w))
    return checksum(w,COLS[bits])

def in_span(m,rows,bits):
    # Framed as a same-query algorithm. Working memory is separate
    # from the bits of the original packet retained across the cut.
    base=[0]*bits
    for x in rows:
        while x:
            j=x.bit_length()-1
            if not base[j]:base[j]=x;break
            x^=base[j]
    while m:
        j=m.bit_length()-1
        if not base[j]:return False
        m^=base[j]
    return True

def list_test(label,x,bits,h):
    gap=label^pack(x,bits)
    cols=COLS[bits]
    uncertain=(cols[i//2][i%2]for i,v in enumerate(x)if abs(v)<h)
    return in_span(gap,uncertain,bits)

def joint_test(label,x):
    return all(abs(v)>=.5 for v in x) and label==pack(x,10)

def score_cuts(label,x,R):
    # Directed noise away from each estimated template bit.
    z=[2*math.sqrt(R)-(1-2*((label>>i)&1))*v for i,v in enumerate(x)]
    return [(z[i],z[i+1],z[i]+z[i+1]) for i in range(0,M,2)]

def glrt(label,x,R,literal=False):
    z=score_cuts(label,x,R)
    if literal:
        peak=max((v[a]+w[b])/math.sqrt(2+(a==2)+(b==2))
                for v,w in combinations(z,2)for a,b in product(range(3),repeat=2))
    else:
        first=second=-math.inf;peak=-math.inf
        for a,b,d in z:
            one=max(a,b)
            peak=max(peak,(first+one)/math.sqrt(2),(first+d)/math.sqrt(3),
                          (second+one)/math.sqrt(3),(second+d)/2)
            first=max(first,one);second=max(second,d)
    return peak<=5.5,peak

def fast_check():
    # Verify the linear span test against literal candidate enumeration.
    rng=random.Random(78151);tests=0
    for bits in (7,8):
        for _ in range(25):
            x=[rng.choice((-1.,1.))for _ in range(M)]
            nums=rng.sample(range(M),rng.randrange(10))
            for i in nums:x[i]*=.1
            real=set()
            for subset in product((0,1),repeat=len(nums)):
                y=x.copy()
                for i,t in zip(nums,subset):
                    if t:y[i]*=-1
                real.add(pack(y,bits))
            for old in range(1<<bits):
                assert list_test(old,x,bits,.2)==(old in real)
                tests+=1
    return tests

def run():
    rng=random.Random(20261215);hits=Counter();tests=fast_check();checks=0;failures=[]
    for root in range(128):
        old=[rng.randrange(4)for _ in range(N)]
        edited=old.copy()
        for i in rng.sample(range(N),2):edited[i]^=rng.randrange(1,4)
        # Only the measurement block and its streaming algorithm see
        # these old samples. Each decoder receives one integer.
        source=sense([wave(old,rng)for _ in range(6)])
        labels={b:pack(source,b)for b in (7,8,10,384)}
        assert all(0<=v<1<<k for k,v in labels.items())
        del source
        for target,word in [('true',old),('edit2',edited)]:
            observations=[wave(word,rng)for _ in range(6)]
            a={r:sense(observations[:r])for r in (2,3,4,6)}
            decisions={'seven_R4':list_test(labels[7],a[4],7,.2),
                       'eight_R3':list_test(labels[8],a[3],8,.63),
                       'ten_R6':joint_test(labels[10],a[6])}
            for r in (2,4):
                decision,peak=glrt(labels[384],a[r],r)
                if root<2:
                    ok,p=glrt(labels[384],a[r],r,True)
                    assert ok==decision and abs(peak-p)<1e-10
                    checks+=1
                decisions['full_R'+str(r)]=decision
            for k,v in decisions.items():
                hits[k+'_'+target+'_accept']+=v
                hits[k+'_'+target+'_reject']+=not v
                if v!=(target=='true'):
                    failures.append(dict(root=root,arm=k,target=target,
                        edits=[(j,u,w)for j,(u,w)in enumerate(zip(old,edited))if u!=w],
                        old_7=labels[7],ref_7=pack(a[4],7),
                        uncertain=[i for i,z in enumerate(a[4])if abs(z)<.2]))
    # An unavoidable alias for the seven-bit construction.
    a=COLS[7]
    pair=next((i,j)for i,j in combinations(range(N),2) if a[i][0]==a[j][0])
    x=[1.]*M
    for i in pair:x[2*i]=-1.
    assert pack(x,7)==0 and pack(x,10)!=0
    assert tests==9600 and checks==8
    return dict(scope='synthetic code regression only; 128 independent words, one true and one random edit per word. NOT the simultaneous family, a calibrated risk, real hardware, or a language model.',
                seed=20261215,roots=128,failures=failures,raw_complex_per_capture=N*4,checks=hits,
                exhaustive_list_cases=tests,glrt_exhaustive_cases=checks,
                clean_7bit_alias_two_bit_positions=[2*i for i in pair])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(run(),sort_keys=True,indent=2))
