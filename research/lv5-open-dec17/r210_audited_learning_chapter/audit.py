import itertools as I
from fractions import Fraction as F
from math import comb
import json

T=288; W=256; s=F(1,32); p=F(1,4)
offer=F(1,512); mark=F(1,128); false=F(1,32)
def system(theta,qualified,transient):
    up=1-p if theta else p
    q=F(1,2) if transient else s
    base=s/4 if qualified else s
    ask=(1-base)/2 if qualified else F(0)
    prob=base+ask*q
    M=[[F(0)]*4 for _ in range(4)]
    paid=[F(0)]*4
    for i in range(4):
        for j,w in [(i+1,up),(i-1,1-up)]:
            if not (0<=j<4):M[i][i]+=w
            elif i in (0,3):
                M[i][j]+=prob*w;M[i][i]+=(1-prob)*w;paid[i]+=ask*w
            else:M[i][j]+=w
    return M,paid,prob
def dm(v,w):return sum(a*b for a,b in zip(v,w))
def mv(v,M):return [sum(v[i]*M[i][j] for i in range(4)) for j in range(4)]
def episode(shift,q,stale=False):
    x=[F(1),0,0,0]
    errs=paid=bad=F(0)
    for i in range(T):
        transient=shift and i<W and not stale
        M,k,_=system(shift,q,transient)
        miss=sum(x[:2] if shift else x[2:])
        errs+=p+(1-2*p)*miss
        a=dm(x,k);paid+=a
        if not transient:bad+=s*a
        x=mv(x,M)
    reserved=q*F(2*T,1024)
    advertised=q*offer*T
    reset=F(1,4)
    total=errs+mark*paid+false*bad+reserved+advertised+reset
    return total,[errs,paid,bad,reserved,advertised,reset]
def latency(q,stale=False):
    x=[F(1),0,0,0]; t=F(0)
    for j in range(W):
        M,_,_=system(True,q,not stale)
        t+=sum(x)
        x=mv(x,M);x[2]=x[3]=0
    _,_,eta=system(True,q,False)
    return t+x[0]*(F(4,3)+F(16,9)/eta)+x[1]*(F(4,3)+F(4,9)/eta)
def vals(n,k,a,b):
    # Integers only for Bernoulli(a/b) binomial sum.
    return F(sum(comb(n,j)*a**j*(b-a)**(n-j) for j in range(k+1)), b**n)
def states():
    memo=[]
    for K in (3,4,7,8,9,10):
        H=(K+1)//2;L=2*H-1;peak=0
        for k in range(K+1):
            layer=set()
            for w in I.product((-1,1),repeat=k):
                i=0
                for q in w:i=max(-H,min(H-1,i+q))
                assert sum(w)==0 or (i>=0)==(sum(w)>0)
                c=w[:L].count(1);j=min(k,L)
                layer.add(max(0,min(L-j+1,H-c)))
            peak=max(peak,len(layer))
        assert peak==H+1
        memo.append([K,peak,2*H])
    return memo
def main():
    gains=[];counts=[]
    for z in (False,True):
        base,a=episode(z,False);live,b=episode(z,True)
        gains.append(base-live)
        counts.append(dict(base=[float(x) for x in a],aided=[float(x) for x in b]))
    stale=episode(True,False)[0]-episode(True,True,True)[0]
    assert gains[0]<0<gains[1] and stale<0
    delta=sum(gains)/2
    pass0=vals(4096,160,1,32);pass1=1-vals(128,47,1,2)
    stable_bad=vals(4096,160,3,64);shift_bad=1-vals(128,47,1,4)
    assert pass0*pass1>F(99,100)
    assert stable_bad<F(861,100000) and shift_bad<F(1171,1000000)
    Q=F(40); gross=pass0*pass1*delta
    assert 4*gross<Q<5*gross
    h0=latency(False);h1=latency(True)
    assert h0==F(524,9) and F(8281,1000)<h1<F(8283,1000)
    A=system(True,True,False)[2]
    e=lambda u:(1+3*u)/(28+12*u)
    assert e(A)<e(s)==F(35,908)
    return dict(stable_error_baseline=str(e(s)),stable_error_aided=str(e(A)),
      latency=[str(h0),float(h1)], sums_by_episode=counts,
      ledger_order=['scored_errors','actual_marks','unnecessary_gates','controller_bit_reserve','offers','reset'],
      gain=[float(x) for x in gains],stale_gain=float(stale),mix_gain=float(delta),
      qualification=[float(pass0*pass1),float(stable_bad),float(shift_bad)],expected_payback_margin_4_5=[
      float(4*gross-Q),float(5*gross-Q)],states=states(),
      r207_live_scope=dict(status='NO_COVERAGE',archive_bytes=0,csv_bytes=0,IQ_bytes=0))
if __name__=='__main__':print(json.dumps(main(),sort_keys=True,indent=2))
