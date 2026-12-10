#!/usr/bin/env python3
"""Independent small-state all-path pricing and trace projection audit, no packages."""
from fractions import Fraction as F
from heapq import heappop, heappush
from math import isqrt

def shortest(n,M,w,fee,strict=False,held=0):
    end=1<<(n-1); d={0:0}; back={}; Q=[(0,0)]
    while Q:
        c,s=heappop(Q)
        if d[s]!=c: continue
        if s==end:
            states=[end]; actions=[]
            while s: s,i,e=back[s]; states.append(s); actions.append((i,e))
            return c,states[::-1],actions[::-1]
        k=s.bit_count()+held
        for i in range(1,n+1):
            bit=1<<(i-1); present=bool(s&bit)
            pred=(i==1 or bool((bit>>1)&s))
            e=present and not pred  # free reversible choice when enabled
            if (not present and (not pred or k==M)) or (strict and e): continue
            v=s^bit; cc=c+w[k-1 if present else k]+fee*e
            if cc<d.get(v,10**50): d[v]=cc; back[v]=(s,i,e); heappush(Q,(cc,v))
    return None

def project(n,M,w,fee,S,A):
    assert S[0]==0 and S[-1]==1<<(n-1) and all(S[1:])
    cuts=[0]+sorted({i for i,e in A if e and i<n})+[n]
    if not n: return
    assert len(A)==len(S)-1
    lows=[(s&-s).bit_length() for s in S]
    used=set(); far=[]; good=bad=0; benefit=cost=0
    k=isqrt(n)
    for a,b in zip(cuts,cuts[1:]):
        B=b-a
        t=max(t for t in range(len(A)) if S[t]>>(b-1)==0 and S[t+1]>>(b-1)!=0)
        assert A[t]==(b,False)
        mask=(1<<(B-1))-1
        U=[((s>>a)&mask) | ((1<<(B-1)) if z>t else 0) for z,s in enumerate(S)]
        assert U[0]==0 and U[-1]==1<<(B-1)
        witness=next((z for z,l in enumerate(lows) if a<l<b),None)
        assert B<=2**(M-1)
        isgood=a>0 and b<n and witness is None
        if witness is not None:
            bad+=1
            if lows[witness]>k: far.append((witness,lows[witness]))
        if isgood:
            good+=1
            assert B<=2**(M-2)
        for z,(u,v) in enumerate(zip(U,U[1:])):
            if u==v: continue
            bit=u^v; i=bit.bit_length()
            assert bit==1<<(i-1) and (i==1 or u&(bit>>1))
            assert A[z]==(a+i,False)
            if isgood:
                actual=min(S[z].bit_count(),S[z+1].bit_count())
                local=min(u.bit_count(),v.bit_count())+1
                assert local<=actual<M
                assert z not in used; used.add(z)
                cost+=w[actual]; benefit+=w[local]
        if isgood:
            z=next(j for j,p in enumerate(A) if p==(b,True))
            assert z not in used; used.add(z)
            actual=S[z+1].bit_count()
            assert actual>=1
            benefit+=w[1]+fee; cost+=w[actual]+fee
    far.sort()
    for (s,p),(t,q) in zip(far,far[1:]): assert p!=q and t-s>=k
    assert benefit<=cost
    return good,bad,len(far)

def small():
    total=good=bad=fargaps=0; ranges=[]
    for M in (2,3,4,5):
        for fee in (0,4,15,39):
            w=(5,8,10,13,17)
            # Min over reversible clean tiles; bounds independently checked on the next site.
            Bmax=2**(M-2)
            cells=[F(shortest(B,M,w,0,True,1)[0]+w[1]+fee,B) for B in range(1,Bmax+1)]
            assert shortest(Bmax+1,M,w,0,True,1) is None
            rho=min(cells)
            delta=[]
            stop={2:32,3:26,4:20,5:15}[M]
            for N in range(2,stop+1):
                c,S,A=shortest(N,M,w,fee)
                g,b,f=project(N,M,w,fee,S,A); good+=g;bad+=b;fargaps+=max(0,f-1)
                delta.append(F(c)-rho*N);total+=1
                # Exact constructive prefix at 1, fixed optimal tile and leftover unit tiles.
                optB=1+cells.index(rho); q,r=divmod(N-1,optB)
                assert c<=w[0]+q*optB*rho+r*cells[0]
                if M==2: assert c==w[0]+(2*N-2)*w[1]+(N-2)*fee
                if M==3 and fee==4: assert rho==20
            ranges.append((M,fee,str(rho),str(min(delta)),str(max(delta))))
    print('exact finite oracle:',total,'optimum paths; projected good / interior-min / far gaps:',good,bad,fargaps)
    print('sample cap, fee, bulk density, min and max finite remainder:',ranges)
    # Stress-test a larger class of legitimate simple walks, not only optimal ones.
    n=6;M=4; w=(5,8,10,13); count=0
    def dfs(S,A):
        nonlocal count
        s=S[-1]; k=s.bit_count()
        if s==1<<(n-1):
            project(n,M,w,4,S,A); count+=1; return
        if len(A)>=13:return
        for i in range(1,n+1):
            bit=1<<(i-1); pr=(i==1 or bool(s&(bit>>1)))
            if not s&bit and (not pr or k==M): continue
            v=s^bit
            if v in S: continue
            if (v^(1<<(n-1))).bit_count()>13-len(A)-1: continue
            dfs(S+[v],A+[(i,bool(s&bit and not pr))])
    dfs([0],[])
    print('simple full path projection checks (N=6,M=4, L<=13):',count)
    # A deliberate positive far-bad-gap example: minima 5 and 9 are in different
    # strictly non-erased interiors (boundaries include 4,6,10).
    seq=[*range(1,6),-4,-3,-2,-1,6,1,2,3,4,-5,'e4',-3,-2,-1,7,8,9,-8,-7,'e6',10,*range(1,9),-9,*range(-8,0),11,'e10',12,'e11',13,'e12',14,'e13',15,'e14']
    S=[0]; A=[]
    for op in seq:
        er=isinstance(op,str); p=int(op[1:]) if er else abs(op); bit=1<<(p-1)
        assert (not bool(S[-1]&bit))==(not er and op>0)
        assert er or p==1 or S[-1]&(bit>>1)
        S.append(S[-1]^bit);A.append((p,er))
    cap=max(s.bit_count() for s in S)
    g,b,f=project(15,cap,tuple(range(1,cap+1)),4,S,A)
    assert f>=2
    print('explicit separated deep bad cells:',f,'witnesses; cap',cap, 'length',len(A))
    assert F(27,20)**2<2<F(3,2)**2
    assert 2*F(8,3)+F(4,3)==F(20,3)==(2*F(8,3)+2*F(10,3)+F(4,3))/2
    print('rational tie certificate: price 5/18, density 20/3, elapsed per site 27/20 < sqrt(2) < 3/2')

if __name__=='__main__': small()
