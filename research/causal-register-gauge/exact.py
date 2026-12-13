"""Exact rational checks, no packages or real-data inputs."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import json


def need(ok, cause):
    if not ok:
        raise ValueError(cause)


def ledgers():
    rows=0
    integer=[]
    levels=[65536,65538,66048,131072]
    for D in levels:
        K=1<<D
        H=8*D**2
        B=K<<40
        Δ=K*H*B
        a=8*Δ
        h=(16*K+isqrt(D)-1)//isqrt(D)
        d=h*H*B
        w=a-8*d
        S=K//(16*D)
        need(64*d<=a and S*16*D<=K<=S*32*D,'constants')
        need(192*D*D<=K,'large scale')
        for n in (128*K, 513*K,3*K*K//(4*D**2),K*K//D**2):
            t=n*H*B
            b=t+a
            c=b-9*d
            m=t+3*Δ
            need(128*K<=n<=K*K//D**2,'n')
            # Exact putative crossing is (a+b)/a; check on both sides.
            j=(a+b)//a
            for M in sorted({1,2,3,j-2,j-1,j,j+1,j+2,K}):
                for early in (0,1):
                    Q=M+early
                    cap=min(Q*a,b+a)
                    reachable=min(Q*w,c+w)
                    need((cap-reachable)**2 * D <= 32**2*cap**2,'candidate loss')
                    need(reachable<=(a+b) and reachable<=Q*a,'order')
                    if Q*a<=a+b:
                        need((M+4)*D<=5*S,'finite ambiguity')
                        upper=Q*(a+4*d)
                    else:
                        upper=b+a+7*d
                    need((upper-cap)**2*D <=32**2*cap**2,'fee loss')
                    rows+=1
        if D&(D-1)==0:
            q=D.bit_length()-1
            s=D-2*q-3
            J=1<<s
            n=3*K*K//(4*D**2)
            m=n*H*B+3*Δ
            need(J*8*D*D==K and J>16,'integer labels')
            need(8*m==(6*J+3)*a,'nonboundary horizon')
            need(11*(J//2+1)*a<8*m and m<=J*w,'exact bit crossing')
            integer.append(dict(D=D,q=q,bits=s))
    return dict(levels=levels,rows=rows,integer=integer)


def tables():
    # Nondeterministic integer proxy for all permitted observation classes on
    # the good event.  Nominal hold a=64, tolerance d=1.  Include equality,
    # one-off and short final groups.  Not the gigantic stochastic machine.
    d=1
    a=64
    w=a-8*d
    plans=entries=visits=0
    nodes={k:0 for k in ('timer','compare','held','idle')}
    tight={}
    for t0 in (128,165):
        b=t0+a
        c=b-9*d
        for M in range(1,7):
            for early in (False,True):
                used_max=0
                for N in range(1,min((M+int(early))*w,c+w)+1):
                    plans+=1
                    if early:
                        T=N-1+t0+2*d if N<=w else b-2*d-1
                        # No uncertified branch can access a missing appointment.
                        # When all first reads should seal, fall back to T+1.
                        times=[max(T+1,N-z*w-1+t0+4*d)
                               for z in range((N-1)//w)] or [T+1]
                    else:
                        P=N if N<=c else N-w
                        T=P-1
                        times=[min(P,(z+1)*w)-1+t0+4*d for z in range((P+w-1)//w)]
                        if P<N:
                            times.append(N-1+t0+4*d)
                    need(1<=len(times)<=M,'menu length')
                    last=N-1+t0+3*a//8
                    need(0<=T<last and all(T<t<=last for t in times),'chronology')
                    used_max=max(used_max,len(times))
                    entries+=len(times)
                    for tau in range(N):
                        age=T-tau
                        reads=[]
                        if age<0:
                            reads.append(('idle',None))
                        else:
                            need(age<b-2*d,'never erased on the good set')
                            if age<t0+d:
                                for err in range(-d,d+1):
                                    reads.append(('timer',tau+err))
                            if t0-d<=age<t0+2*d:
                                reads.append(('compare',None))
                            if t0-d<=age:
                                reads.append(('held',None))
                        need(reads,'state omission')
                        for typ,raw in reads:
                            visits+=1
                            nodes[typ]+=1
                            if early and typ=='held':
                                continue
                            if early:
                                need(N>w and tau>=w,'nonseal region')
                                if typ=='idle':
                                    z=0
                                else:
                                    v=a-2*d if typ=='compare' else raw
                                    z=(N-1-max(w,min(v,N-1)))//w
                            elif typ=='idle':
                                need(P<N,'illegal idle')
                                z=len(times)-1
                            elif typ=='timer':
                                z=max(0,min(raw,P-1))//w
                            else:
                                z=0
                            need(0<=z<len(times),'slot missing')
                            s=times[z]-tau
                            need(t0+2*d<=s<b-2*d,'slot missed')
                tight[f'{t0}_{M}_'+('early' if early else 'strict')]=used_max
    return dict(plans=plans,appointments=entries,statuses=visits,kinds=nodes,max_used=tight)


def support():
    # Under a single complete-parity vector two partial parity snapshots
    # have at most four branches.  This tiny stress source deliberately
    # reveals the *entire* raw word when in its active band.
    def par(x): return x.bit_count()&1
    def group(x): return (par(x&15),par(x>>4))
    def state(x,t):
        if t>=11: return 0
        if t>=8: return x
        return par(x&((1<<t)-1))^(par(x&15) if t>=4 else 0)
    table=[[state(x,t) for t in range(14)] for x in range(256)]
    groups=[[x for x in range(256) if group(x)==v] for v in product(range(2),repeat=2)]
    runs=pairs=0
    sparse=free=0
    for T in range(13):
        possible=[t for t in range(T+1,14) if t<8 or t>=11]
        for s,t in product(possible,repeat=2):
            for e in (0,3):
                for words in groups:
                    seen=set()
                    for x in words:
                        a=table[x][T]
                        # Use both possible prefixes if T is an early cut;
                        # use all e+2 addresses in the active band.
                        z=a%(e+2) if 8<=T<11 else a
                        if z>=2:
                            seen.add(('early',z-2))
                        else:
                            v=(s,t)[z]
                            seen.add(('late',z,table[x][v]))
                        runs+=1
                    pairs+=1
                    if T<8 or T>=11:
                        need(len(seen)<=4,'two cuts')
                        sparse=max(sparse,len(seen))
                    else:
                        need(len(seen)<=e+2,'strict future erasure')
                        free=max(free,len(seen))
    need((sparse,free)==(4,5),'sharp support microcases')
    # If a delay can carry an unrestricted hidden choice, one external
    # "name" no longer means one slot.  These four offsets all have an
    # active width 3; two appointments cover them, one does not.
    schedules=range(4,15)
    offsets=range(4)
    hits=lambda t,j: int(j+8<=t<j+11)
    fixed=max(sum(hits(t,j) for j in offsets) for t in schedules)
    side=max(sum(max(hits(t,j),hits(s,j)) for j in offsets) for t,s in product(schedules,repeat=2))
    need((fixed,side)==(3,4),'hidden time channel')
    return dict(word_paths=runs,contexts=pairs,two_bit_support=sparse,
                sealed_plus_late_support=free,one_time=fixed,two_times=side)


def names():
    checks=0
    for K in (4,8,16,32,64,256):
        r=F(1,16*K)
        leaf=[F(1,2)+i*r for i in range(1-K,K)]
        mid=[]
        for j in range(0,len(leaf),2):
            cell=leaf[j:j+2]
            m=sum(cell,F(0))/len(cell)
            need(all(abs(x-m)<=r/2 for x in cell),'extra distortion')
            need(F(7,16)<=m<=F(9,16),'range')
            mid.append(m)
            checks+=len(cell)
        need(len(set(mid))==K,'early alphabet')
        risk=9*((F(3,2)*(1+F(24,63))+F(3,4))*r*r+F(1,64*K**6))
        need(risk<=F(1,8*K*K),'target')
    return dict(leaf_checks=checks)


if __name__=='__main__':
    print(json.dumps(dict(ledgers=ledgers(),tables=tables(),support=support(),names=names()),
                     sort_keys=True,indent=2))
