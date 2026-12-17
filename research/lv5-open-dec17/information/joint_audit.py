#!/usr/bin/env python3
"""Independent exact finite checks for the read/address Pareto front."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, exp, lcm
import json

def B(n,k):
    return comb(n,k) if 0<=k<=n else 0

def lc(t,a,s,b,w):
    return b*t+(1-2*b)*w+2*b*max(0,s+a-t/2+w)

def action_pair(t,a,s):
    ws=max(0,t/2-a+s)
    assert ws<=t/2
    us=-s+a-t/2; ul=s+a-t/2
    c=ws
    u=t-2*ws+2*max(0,us+ws)
    v=t+2*max(0,ul)
    beta=(v-c)/(u+v)
    assert F(1,2)<=beta<=1
    p=v/(u+v)
    val=c+u*beta
    assert val==v*(1-beta)
    return ws,p,beta,val

def Psi(t,a):
    if not t: return 2*a
    z=a/t
    if z<=F(1,4): return t
    if 16*z*z-8*z-1>=0: return 2*a
    return a+t/2+t*t/(16*a)

def algebra():
    count=0
    for t in [F(1,2),F(1),F(3,2)]:
        for h in range(81):
            a=t*F(h,80)
            cand=[F(0),a]
            for k in [t/4,abs(a-t/2)]+[a*F(j,43) for j in range(44)]:
                if 0<=k<=a: cand.append(k)
            vals=[]
            for s in cand:
                w,p,b,J=action_pair(t,a,s)
                for z in [F(0),F(1,7),F(1,2),F(5,8),F(1),b]:
                    assert p*lc(t,a,-s,z,w)+(1-p)*lc(t,a,s,1-z,0)==J
                for b0,sk in [(b,-s),(1-b,s)]:
                    opts=[F(0),t,min(t,max(0,t/2-a-sk))]
                    assert min(lc(t,a,sk,b0,w0) for w0 in opts)==J
                count+=1
                vals.append(J)
            assert 2*max(vals)==Psi(t,a)
    assert action_pair(F(1),F(1,2),F(1,4)) == (F(1,4),F(3,4),F(5,8),F(9,16))
    vals={str(x):str(Psi(F(1),x)) for x in [F(1,5),F(1,4),F(1,3),F(1,2),F(3,5),F(7,10)]}
    return {'exact_local_fronts_checked':count,'unit_tau_read_address_exponents':vals,
            'joint_witness':{'beta':'5/8','mix_smaller':'3/4','small_guessed':'1/4','intensity':'9/16'}}

@lru_cache(None)
def Kn(n,d,k):
    return sum((-1)**j*B(d,j)*B(n-d,k-j)
       for j in range(max(0,k-(n-d)),min(d,k)+1))

@lru_cache(None)
def tilted_data(ns,nl,g,b):
    p,D=b.numerator,b.denominator
    unit=lcm(*(B(ns,j)*B(nl,g-j) for j in range(g+1) if B(ns,j)*B(nl,g-j)))
    assert ns>=g and nl>=g
    co=[unit//(B(ns,j)*B(nl,g-j))*B(g,j)*p**j*(D-p)**(g-j)
        for j in range(g+1)]
    return tuple(co),unit*D**g,unit*abs(D-2*p)**g

@lru_cache(None)
def tilted_num(ns,nl,g,b,ds,dl):
    co,den,_=tilted_data(ns,nl,g,b)
    return sum(c*Kn(ns,ds,j)*Kn(nl,dl,g-j) for j,c in enumerate(co)),den

def exact_game(n,g,t,A,ns,b):
    nl=n-ns
    scores={}
    co,D,const=tilted_data(ns,nl,g,b)
    G=[[max(abs(tilted_num(ns,nl,g,b,i,j)[0]),const)
        for j in range(nl+1)] for i in range(ns+1)]
    overall=F(0)
    for c in range(max(0,t-nl),min(t,ns)+1):
        n0,n1=ns-c,nl-t+c
        best,denbest,witness=0,1,None
        for w in range(min(A,t)+1):
           Vs=[(v,B(c,v)*B(t-c,w-v)) for v in range(max(0,c+w-t),min(c,w)+1)]
           W=B(t,w)
           for z0 in range(min(A-w,n0)+1):
              for z1 in range(min(A-w-z0,n1)+1):
                 val=sum(p*G[ns-z0-v][z1+w-v] for v,p in Vs)
                 if val*denbest>best*W:
                    best,denbest,witness=val,W,[z0,z1,w]
        if not best: assert not const
        bias=F(best,denbest*D)
        scores[c]={'bias':str(bias),'query_counts':witness}
        overall += F(B(ns,c)*B(nl,t-c),B(n,t))*bias
    return overall,scores

def subsets(n,k):
    return [sum(1<<i for i in u) for u in combinations(range(n),k)]

def brute_game(n,g,t,A,ns,b):
    R=(1<<(n-t))-1
    T=((1<<n)-1)^R
    options=[m for m in range(1<<n) if m.bit_count()<=A]
    allS=subsets(n,g)
    out=F(0)
    num=0
    for xR in range(1<<(n-t)):
        c=ns-xR.bit_count()
        if not 0<=c<=t: continue
        xs=[xR|(y<<(n-t)) for y in subsets(t,c)]
        assert all((x&R)==xR and ((x&T).bit_count()==c) for x in xs)
        num+=len(xs)
        vals=[]
        for U in options:
            v=F(0)
            for X in xs:
                const=abs((1-2*b)**g)
                Rsum=F(0)
                for S in allS:
                    j=(S&X).bit_count()
                    Pr=F(B(g,j),B(ns,j)*B(n-ns,g-j))*b**j*(1-b)**(g-j)
                    Rsum+=(-1)**((S&(X^U)).bit_count())*Pr
                v+=max(const,abs(Rsum))
            vals.append(v)
        out+=max(vals)
    assert num==B(n,ns)
    return out/num

def finite_games():
    b=F(5,8)
    runs=[]
    for q,t,A,ns,brute in [(2,1,1,1,True),(3,2,2,2,True),(4,4,4,5,False),(8,8,24,26,False)]:
        n,g=q*(q-1),q-1
        val,entries=exact_game(n,g,t,A,ns,b)
        if brute: assert val==brute_game(n,g,t,A,ns,b)
        runs.append(dict(q=q,skipped=t,address_limit=A,small_weight=ns,bias=float(val),
                         exact_bias=str(val),brute_crosschecked=brute,states=len(entries)))
    return runs

def count_actions():
    b=F(5,8); D=[]
    for q in [64,128,256]:
        n=q*(q-1); g=q-1; ns=n//2-q//4; nl=n-ns
        profiles={'small_optimised':(3*q//8,q//8),
                  'large_optimised':(0,3*q//4),
                  'small_no_guesses':(q//2,0),
                  'large_extra_guesses':(q//8,7*q//8),
                  'mixed_folded_control':(ns-q//8,q//8)}
        vals={}
        for key,(ds,dl) in profiles.items():
            p,d=tilted_num(ns,nl,g,b,ds,dl)
            vals[key]={'tilted':round(float(F(p,d)),12),
                       'uniform':round(float(F(Kn(n,ds+dl,g),B(n,g))),12)}
        if q==256:
            for k in ['small_optimised','large_optimised']:
                assert abs(vals[k]['tilted']-exp(-9/8))<0.025
                assert vals[k]['tilted']<exp(-1)-.02
            assert abs(vals['mixed_folded_control']['tilted'])<.005
        D.append({'q':q,'known_color_count_bias':1,'binomial_color_count_abs_bias':str(F(1,4)**g),
                  'action_profiles':vals})
    return D

def size_choices(U,k):
    loc=[j for j in range(U.bit_length()) if (U>>j)&1]
    return [sum(1<<j for j in ds) for ds in combinations(loc,k)]

def exact_pointwise(q,t,A):
    n,g=q*(q-1),q-1
    a=F(n//2-A,q)
    tau=F(t,q)
    allN=(1<<n)-1
    rows={}
    for w in range(n+1):
       X=(1<<w)-1
       errors=[]
       for g1 in range(max(0,g-(n-w)), min(g,w)+1):
          S=((1<<g1)-1) | (((1<<(g-g1))-1)<<w)
          corr=F(0)
          for T in subsets(n,t):
              R=allN^T
              r1=(R&X).bit_count(); r0=(R&(allN^X)).bit_count()
              small=[1] if r1<r0 else [0] if r0<r1 else [0,1]
              for sm in small:
                 sh=F(abs(r1-r0),2*q)
                 if sh>=a:
                     orientations=[(sm,F(1),None)]
                 else:
                     w_g,p,_,_=action_pair(tau,a,sh)
                     orientations=[(sm,p,int(w_g*q)),(1-sm,1-p,0)]
                 for orient,pp,k in orientations:
                    if not pp: continue
                    C=X if orient else allN^X
                    read=R&C
                    if k is None:
                        guesses=[T&z for z in range(1<<n) if not(z&~T)]
                    else:
                        guesses=size_choices(T,k)
                    outcomes=[]
                    for z in guesses:
                        raw=read|z
                        drops=max(0,raw.bit_count()-A)
                        elig=raw if k is None else read
                        actions=[raw^j for j in size_choices(elig,drops)]
                        assert actions and all(u.bit_count()<=A for u in actions)
                        outcomes.append(F(sum((-1)**((S&(C^u)).bit_count()) for u in actions),
                                                        len(actions)))
                    corr+=pp*sum(outcomes)/len(outcomes)/len(small)/B(n,t)
          errors.append((1-corr)/2)
       rows[w]=str(max(errors))
    return {'q':q,'cap':A,'skipped':t,'worst_error':str(max(map(F,rows.values()))),
            'worst_error_per_true_weight':rows}

def main():
    out={'analytic_grid':algebra(),'finite_tilted_grant_game':finite_games(),
         'tilted_count_profiles':count_actions(), 'finite_pointwise_achievability':exact_pointwise(3,2,2),
         'scope':'synthetic; no data, model or hardware; finite tests not the asymptotic converse'}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__': main()

