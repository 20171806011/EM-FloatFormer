"""Independent nonmyopic example, exchange endpoints and numerical sanity checks."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import defaultdict

def three(mean):
    # Exact probabilities: background signs raw[0:3], hidden spike selected using
    # background sign zero, then overwrite the spike with one noisy observation.
    signs=(-1,1)
    W=((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1))
    tab=defaultdict(F)
    for z in product(signs,repeat=4):
        for raw in product(signs,repeat=3):
            weights=(4,5,3) if raw[0]>0 else (4,3,5)
            for j,jmass in enumerate(weights):
                corr=(3+2*mean)/8 if not j else F(1,2)
                value=sum(a*b for a,b in zip(z,W[j]))*corr/4
                for s in signs:
                    observed=raw[:j]+(s,)+raw[j+1:]
                    tab[observed,z]+=F(jmass,16*8*12*2)*(1+s*value)
    assert sum(tab.values())==1 and min(tab.values())>0
    assert all(sum(w for (y,z),w in tab.items() if y==t)==F(1,8)
               for t in product(signs,repeat=3))
    choices={}
    reports={}
    @lru_cache(None)
    def opt(path,left):
        if len(path)==3:
            moment=[F()]*4
            mass=F()
            for (y,z),w in tab.items():
                if all(not j or i==j for i,j in zip(y,path)):
                    mass+=w
                    for q,zq in enumerate(z):
                        moment[q]+=w*zq
            reports[path]=tuple(u/mass for u in moment)
            return sum(u*u for u in moment)/(4*mass)
        scores={'skip':opt(path+(0,),left)}
        if left:
            scores['probe']=sum(opt(path+(s,),left-1) for s in signs)
        ans=max(scores.values())
        choices[path]=tuple(a for a,v in scores.items() if v==ans)
        return ans
    gain=opt((),2)
    levels=[[()]]
    while len(levels)<4:
        new=[]
        for p in levels[-1]:
            assert len(choices[p])==1
            options=signs if choices[p]==('probe',) else (0,)
            new.extend(p+(s,) for s in options)
        levels.append(new)
    returns=[reports[p] for p in levels[-1]]
    assert len(returns)==len(set(returns))==4
    d=3+2*mean
    assert gain==max(F(32),d*d+25)/9216, (gain,d)
    for j in range(3):
        assert opt((0,)*j+(1,)+(0,)*(2-j),0)+opt((0,)*j+(-1,)+(0,)*(2-j),0)==(
            d*d if j==0 else F(16))/9216
    print(f"three x={mean}: root={choices[()][0]} paths={levels[-1]} labels={list(map(len,levels))} gain={gain}")
    return gain,returns,levels

def exchange(r):
    # Exact sums, only logarithmic-size exponentiation; r up to 4096.
    def S(n):
        return 173+100*n+F(30,7)*(1-F(1,8)**n)+F(5,126)*(1-F(1,64)**n)
    def T(n):
        return 13+36*n-F(18,7)*(1-F(1,8)**n)+F(5,126)*(1-F(1,64)**n)
    def extra(u):
        return T(r-1) - (T(r-u-1) if u<r else 0)
    def ok(u,M):
        return (61*M*M-1)*extra(u)>=S(r-1) if M>1 else 48*extra(u)>=13*S(r-1)
    ans=[]
    for M in (1,2,4,8,16,32):
        low,high=0,r+1
        while high-low>1:
            mid=(high+low)//2
            if ok(mid,M): high=mid
            else: low=mid
        assert not ok(low,M)
        if high>r:
            assert M==1 and r<=5
            ans.append('none')
            continue
        assert ok(high,M)
        theta=F(13,48) if M==1 else F(1,61*M*M-1)
        assert theta*(100*r+73)/36 <= high < (theta*(100*r+78)+26)/36+1
        if M>1:
            assert (high==1)==(M*M >= (1+S(r-1)/extra(1))/61)
        ans.append(str(high))
    assert (ans[0]=='none')==(r<=5)
    if r in (1,2,3,4,5,6,7,10,100,1000,4096):
        print(f"r={r}: additional probes to match exact-X with r, M=1,2,4,8,16,32: {','.join(ans)}")

def odd_gap(M):
    # Evaluate all sign-count splits using rational bisection of derivative;
    # only a diagnostic, not used by either proof.
    def derivative(u,l,t):
        return 8*u + ((1+u)**2/t**2-(1-u)**2/l**2)/8
    def objective(u,l,t):
        return 4*u**2+((1-u)**3/l**2+(1+u)**3/t**2)/24
    winner=None
    for l in range(1,M):
        t=M-l
        left,right=F(),F(1,2*t-1)
        for _ in range(30):
            u=(left+right)/2
            if derivative(u,l,t)<0: left=u
            else: right=u
        v=objective((left+right)/2,l,t)
        if winner is None or v<winner[0]:
            winner=(v,l,left,right)
    assert winner[1]==M//2 and 0<winner[2]<winner[3]<F(1,M)
    assert F(1,3*M*M)<winner[0]<objective(F(),M//2,(M+1)//2)
    if M in (3,5,15):
        print(f"odd M={M}: smaller-side cells={winner[1]}, crossover bracket=[{winner[2]}, {winner[3]}]")

if __name__=='__main__':
    lo,L,l=three(F(-1,2))
    mid,_,_=three(F(0))
    hi,H,h=three(F(1,2))
    assert len(set(L+H))==8 and [len(a)+len(b) for a,b in zip(l,h)]==[2,3,5,8]
    assert (lo+hi)/2-mid==F(5,18432)
    print("one old bit gap:",(lo+hi)/2-mid, "all eight full-history terminal forecasts distinct")
    for r in list(range(1,101))+[1000,4096]:
        exchange(r)
    for M in range(3,22,2):
        odd_gap(M)
    print("PASS old-dependent timing, exchange, odd-count brackets")
