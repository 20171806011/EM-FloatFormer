"""Fixed-scale repeated packet: exact physical likelihoods, timing recovery and
an analytic interval for the live-bit rate.  No imports from the paired model."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import prod

H=F(3,4)
G=F(1,4)
OLD=(-3,-1,1,3) # old X in quarters; integrates affine gains over four equal cells
S=(-1,1)
def latent(r):
    # Use integer numerator units: gamma=(16+x)/32, h=3/4, wrong=1/4.
    # z is uniform.  The factors below omit the shared denominator.
    zs=list(product(S,repeat=r))
    plans=list(product((-1,0,1),repeat=r))
    den=128**r*len(zs)
    total=0
    for D in product((0,1),repeat=r):
        rows=defaultdict(lambda:[0]*(r+1))
        for x in OLD:
            for raw in product(S,repeat=2*r):
                J=[D[0]^int(x<0)]
                for i in range(1,r):
                    J.append(D[i]^int(x<0)^int(raw[2*i-2+J[-1]]<0))
                dot=[(16+x)*(3*raw[2*i+b]+raw[2*i+(1-b)]) for i,b in enumerate(J)]
                weights=[prod(128+v*d for v,d in zip(z,dot)) for z in zs]
                assert min(weights)>0 and sum(weights)==den
                moment=[sum(t*z[i] for t,z in zip(weights,zs)) for i in range(r)]
                for plan in plans:
                    hist=tuple(0 if b<0 else raw[2*i+b] for i,b in enumerate(plan))
                    for key in (-1,int(x<0)):
                        row=rows[key,plan,hist]
                        row[0]+=den
                        for j,a in enumerate(moment):
                            row[j+1]+=a
        seen={}
        for (k,plan,path),row in rows.items():
            # Every observed sign path is fair, conditional also on the key.
            assert row[0]==den*2**(2*r-sum(b>=0 for b in plan))*(4 if k<0 else 2)
            for i,(b,s) in enumerate(zip(plan,path)):
                if b<0:
                    assert row[i+1]==0
                    continue
                a=F(row[i+1]*s,row[0])
                gamma=F(1,2) if k<0 else F(16+(2 if not k else -2),32)
                assert 0<=a<=H*gamma
                if k<0:
                    assert a<=F(41,128)
                # Any fixed prefix of flags and earlier actions/signs gives
                # the same coefficient across all future decisions and signs.
                idx=(k,plan[:i+1],path[:i])
                assert a==seen.setdefault(idx,a)
            total+=1
        for k in (0,1):
            gamma=F(16+(2 if not k else -2),32)
            for budget in range(1,r+1):
                for start in range(r):
                    active={(start+j)%r for j in range(budget)}
                    for obs in product(S,repeat=budget):
                        plan=[]
                        path=[]
                        nxt=iter(obs)
                        miss=[]
                        for i in range(r):
                            if i not in active:
                                plan.append(-1);path.append(0);miss.append(None)
                            else:
                                j=D[i]^k^int(i>0 and path[-1]<0)
                                plan.append(j)
                                path.append(next(nxt))
                                miss.append(F() if i==0 else
                                    (F(1,2) if i-1 not in active else miss[-1]/2))
                        row=rows[k,tuple(plan),tuple(path)]
                        for i in active:
                            assert F(row[i+1]*path[i],row[0]) == gamma*(H-(H-G)*miss[i])
    print(f"r={r} full latent target/slot mixtures: {total} observed paths; "
          "fairness, predictable coefficients, no-key bound, cyclic reacquisition verified")

def entropic_bounds(z,n=200):
    assert 0<=z<1
    # g(z)=[sum z^j/(2j(2j-1))]/log(2);
    # log(2)=2 atanh(1/3). Bound both positive omitted tails geometrically.
    num=sum(z**j/(2*j*(2*j-1)) for j in range(1,n+1))
    add=z**(n+1)/(2*(n+1)*(2*n+1)*(1-z))
    t=F(1,3)
    den=2*sum(t**(2*j+1)/(2*j+1) for j in range(n))
    dadd=2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return num/(den+dadd),(num+add)/den

def binary_codes(r):
    words=list(product(S,repeat=r))
    B=1
    best=F(0)
    for code in product(range(2**B),repeat=len(words)):
        value=F(0)
        for label in set(code):
            members=[w for w,m in zip(words,code) if m==label]
            value+=F(sum(sum(w[i] for w in members)**2 for i in range(r)),
                     len(members)*len(words)*r)
        if value>best: best=value
    assert best<1
    lo,hi=entropic_bounds(best)
    assert 0<lo<=hi<=F(B,r)
    print(f"r={r} unrestricted one-bit sign maps={2**(2**r)} best squared posterior={best}, entropy bound passed")

def cap():
    v2=H**2*F(65,256)
    assert v2==F(585,4096)
    assert F(41,128)**2<F(1,8)<v2
    threshold=F(1,8)/v2
    assert threshold==F(512,585)
    lo,hi=entropic_bounds(threshold)
    n=10**10
    a=lo.numerator*n//lo.denominator
    assert F(a,n)<=lo<=hi<F(a+1,n)
    print(f"target loss 7/8, h=3/4, M=2, k=r: rate in [{a}/{n},{a+1}/{n}) bits/pair")
    print("one old label gain ceiling",F(41,128)**2,"two old labels full rate gain",v2)

def restart():
    for r in range(1,33):
        for k in range(1,r+1):
            misses=[F()]*r
            for u in range(r):
                on={(u+i)%r for i in range(k)}
                for j in range(r):
                    if j not in on: continue
                    if not j: p=F()
                    elif j-1 not in on: p=F(1,2)
                    else: p/=2
                    misses[j]+=p/r
            assert max(misses)<F(1,r)
    print("All 528 cyclic schedules (averaged over starts) r<=32: per-index miss < 1/r")

if __name__=="__main__":
    for r in (1,2,3):
        latent(r)
    for r in (2,3):
        binary_codes(r)
    cap()
    restart()
    print("PASS fixed-scale diagnostics")
