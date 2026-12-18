from fractions import Fraction as F
import json
def mat(eta):
    p=F(1,4);P=[[F(0)]*4 for _ in range(4)]
    for i in range(4):
        if i<3:P[i][i+1]=(1-p)*(eta if i==0 else 1)
        if i>0:P[i][i-1]=p*(eta if i==3 else 1)
        P[i][i]=1-sum(P[i])
    return P
def lin(a,b):
    e=[list(r)+[v] for r,v in zip(a,b)]
    for i in range(len(e)):
        j=next(j for j in range(i,len(e)) if e[j][i]);e[i],e[j]=e[j],e[i]
        d=e[i][i];e[i]=[v/d for v in e[i]]
        for j in range(len(e)):
            if j!=i:
                d=e[j][i];e[j]=[x-d*y for x,y in zip(e[j],e[i])]
    return [r[-1] for r in e]
def stat(P):
    A=[[F(i==j)-P[j][i] for j in range(4)] for i in range(4)]
    A[-1]=[F(1)]*4
    return lin(A,[0,0,0,1])
def hit(P):
    return lin([[F(i==j)-P[i][j] for j in range(2)] for i in range(2)],[1,1])
def finite(start,P,tail,W):
    acc=F(0)
    for _ in range(W):
        acc+=sum(start)
        start=[sum(start[i]*P[i][j] for i in range(2)) for j in range(2)]
    return acc+sum(x*y for x,y in zip(start,tail)),sum(start)
def main():
    f,v,beta,eta=F(1,50),F(1,2),F(1,2),F(1,50)
    z=min(eta/f,beta*(1-eta)/(1-beta*f))
    un=eta-z*f
    b=z/(1-un)
    burst=un+(1-un)*b*v
    assert un==F(1,99) and burst==F(17,66) and b==beta
    P,Q=mat(eta),mat(burst)
    pi=stat(P);old=list(reversed(pi))
    risk=sum(pi[:2])
    stable_attempts=z*(pi[0]*F(3,4)+pi[-1]*F(1,4))
    stable_false=f*stable_attempts
    H0,H1=hit(P),hit(Q)
    assert (risk,H0[0],H1[0])==(F(53,1412),F(812,9),F(140,17))
    finite_end,res=finite([F(1),F(0)],Q,H0,32)
    finite_old,resold=finite(old[:2],Q,H0,32)
    placebo_end,_=finite([F(1),F(0)],P,H0,32)
    assert H1[0]<finite_end<12 and finite_old<finite_end and placebo_end==H0[0]
    assert 0<stable_false<stable_attempts<=beta
    return dict(steady_risk=risk,unguided=un,stable_gate=eta,transient_gate=burst,
      steady_actual_attempts=stable_attempts,steady_false_gate_acceptances=stable_false,
      horizon32=dict(extreme_mean=finite_end,extreme_remaining_wrong_before_hit=res,
       old_equilibrium_mean=finite_old,old_eq_remaining_wrong_before_hit=resold),
      unguided_extreme=H0[0],indefinite_transient_extreme=H1[0],stale_placebo=placebo_end)
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
