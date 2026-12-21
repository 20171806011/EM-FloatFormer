"""Finite verifier for an arbitrary-length bound. Python >= 3.10, stdlib only.
No code from the numerical search is executed. Exponentials and logarithms
are enclosed by fixed-point interval arithmetic implemented in iv.py.
"""
from iv import *
from check_bound import prove_coverage, classes
from pathlib import Path
from itertools import product
import json,sys
I=Interval
wt=int.bit_count

def logprob(v):
    z=logsum(v)
    return [t-z for t in v]
def profiles(n,M,order):
    pairs=[(a,b) for a,b in product(range(n),repeat=2) if (a^b)&~M==0]
    d=len(order)
    assert sorted(order)==list(range(n.bit_length()-1))
    w=[I(Q(1,2*h+1)-(Q(1,2*h+3) if h<d else Q(0))) for h in range(d+1)]
    index={};rows=[[] for pair in pairs]
    mask=0
    for j in range(d+1):
        if j:mask|=1<<order[j-1]
        for i,(g0,g1) in enumerate(pairs):
            key=mask,g0&mask,g1&mask
            rows[i].append(index.setdefault(key,len(index)))
    return pairs,w,rows,len(index)

def remain(f,S,w):
    n=len(f)
    bit=1;ans=0
    while bit<n:
        if (bit&S)==0 and any((y&S)==w and f[y]!=f[y^bit] for y in range(n)):
            ans+=1
        bit*=2
    return ans
def masks(label,n):
    if label in ("AND","nor","xor"):
        f=classes[label]
        assert n==4 and f[1]==f[2]
        return (0,1,3)
    return range(n)
def verify_local(params,rewards,f,M,row):
    A,B,l,p,r,d,J0,J1=params
    J=J0+J1
    n=len(f);k=n.bit_length()-1
    assert remain(f,0,0)==k
    Y=range(n)
    test=[(S,w) for S in range(1,n) for w in Y if w&S==w]
    t=list(map(I,row['t']))
    assert len(t)==len(test) and all(v>0 for v in t)
    pref=[]
    for j,(S,w) in enumerate(test):
        credit=rewards[remain(f,S,w)]-rewards[k]
        assert credit>=0
        pref.append(t[j]*(J*wt(S)+p*wt(w)+credit).exp())
    dualcost=[[(1+d)*v*(r*wt((g^w)&S)).exp() for (S,w),v in zip(test,pref)] for g in Y]
    pairs,weights,groups,num=profiles(n,M,row['order'])
    assert len(row['z'])==num and len(row['D'])==len(pairs)
    z=[]
    for v in row['z']:
        assert len(v)==n+1
        z.append([(-soft(I(e)),-soft(-I(e))) for e in v])
    # baseline cost and profile conditioning
    value=I(1000)
    if M:
        alphabet=sorted({y&M for y in Y})
        idx=[alphabet.index(y&M) for y in Y]
        log0=logprob(list(map(I,row['q0'][str(M)])))
        assert len(log0)==len(alphabet)
    total=sum(t)+rewards[k]
    for j,pair in enumerate(pairs):
        assert len(row['D'][j])==2
        for x,g in enumerate(pair):
            D=list(map(I,row['D'][j][x]))
            assert len(D)==len(test) and all(q>=0 for q in D)
            penalty=sum(a*(a/b).power(1/d) for a,b in zip(D,dualcost[g]))*d/(1+d)
            logx=[sum(w*z[i][y][x] for w,i in zip(weights,groups[j])) for y in range(n+1)]
            scores=[]
            if M:
                log1=logprob(list(map(I,row['q1'][f'{j},{x},{M}'])))
                assert len(log1)==len(alphabet)
            for y in Y:
                op=l*(x^f[y])+A*logx[n]+B*logx[y]
                op+=sum(v for v,(S,w) in zip(D,test) if y&S==w)
                if M:
                    op+=((1-A)*log0[idx[y]]+(1-B)*log1[idx[y]]+
                         p*wt(y&M)+r*wt((y^g)&M)+J*wt(M))/3
                scores.append(op)
            value=lower_min((value,lower_min(scores)-penalty-total))
    return value
def verify(path,verbose=True):
    prove_coverage()
    raw=json.loads(Path(path).read_text(),parse_float=Q)
    A,B,zero,l,p,r,_=map(I,raw['parameters'])
    assert zero.lo==zero.hi==0
    assert min(t.lo for t in (A,B,l,p,r))>0 and A+B<1
    d=1-A-B
    J0=(1-A)*soft(-p/(1-A))
    J1=(1-B)*soft(-r/(1-B))
    J=J0+J1
    params=(A,B,l,p,r,d,J0,J1)
    rewards=list(map(I,raw['bonuses']))
    assert len(rewards)==4 and rewards[0]>=rewards[1]>=rewards[2]>=rewards[3]>=0
    log2=I(2).log()
    lo,hi=I('.11002786443835'),I('.11002786443837')
    assert h(lo)<log2/2<h(hi)
    a=span(lo,hi)
    def regret(c):return (log2+c-J-p*a)/(p+l+r)
    const=-(A+B)*soft(-l/(A+B))-rewards[0]
    res=[const]
    if verbose:print('constant',const,regret(const))
    for label,f in classes.items():
        if not label.isascii():raise AssertionError()
        if label=='0':continue
        for M in masks(label,len(f)):
            v=verify_local(params,rewards,f,M,raw['values'][label][str(M)])
            if verbose:print(label,M,v,regret(v))
            res.append(v)
    c=lower_min(res);ans=regret(c)
    print('root cases incl. constant',len(res),'minimum',c,'J',J)
    print('global lower-bound expression',ans,flush=True)
    return ans
if __name__=='__main__':
    p=sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("focus.json")
    ans=verify(p)
    if len(sys.argv)==1: assert ans>I(".06378242965")

