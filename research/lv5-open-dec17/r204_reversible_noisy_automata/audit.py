from fractions import Fraction as F
import json

def solve(a,b):
    e=[list(row)+[v] for row,v in zip(a,b)]
    for i in range(len(e)):
        j=next(j for j in range(i,len(e)) if e[j][i])
        e[i],e[j]=e[j],e[i]
        w=e[i][i];e[i]=[v/w for v in e[i]]
        for j in range(len(e)):
            if j==i:continue
            w=e[j][i]
            e[j]=[v-w*u for v,u in zip(e[j],e[i])]
    return [row[-1] for row in e]
def matrix(m,p,eta):
    n=2*m
    P=[[F(0)]*n for _ in range(n)]
    for i in range(n):
        if i<n-1:P[i][i+1]=(1-p)*(eta if i==0 else 1)
        if i>0:P[i][i-1]=p*(eta if i==n-1 else 1)
        P[i][i]=1-sum(P[i])
    return P
def instance(m,p,eta):
    P=matrix(m,p,eta);n=2*m
    eq=[[F(i==j)-P[j][i] for j in range(n)] for i in range(n)]
    eq[-1]=[F(1)]*n
    pi=solve(eq,[0]*(n-1)+[1])
    H=solve([[F(i==j)-P[i][j] for j in range(m)] for i in range(m)],[1]*m)
    old=list(reversed(pi))
    error=sum(pi[:m]);R=(1-p)/p
    C1=sum(R**(-i) for i in range(m))/(1-p)
    C0=sum(sum(R**(-j) for j in range(i)) for i in range(1,m))/(1-p)
    assert H[0]==C0+C1/eta
    assert error==(1+eta*sum(R**i for i in range(1,m)))/(1+R**(n-1)+eta*sum(R**i for i in range(1,n-1)))
    tail=[]
    u=[F(1)]+[F(0)]*(m-1)
    for t in range(7):
        tail.append(sum(u))
        assert sum(u)>=(1-eta*(1-p))**t
        u=[sum(u[i]*P[i][j] for i in range(m)) for j in range(m)]
    return dict(error=error,delay=H[0],old_stationary_delay=sum(x*y for x,y in zip(old,H)),tail=tail,
                payload=p+(1-2*p)*error)
def main():
    eta=[F(1),F(1,4),F(1,16)]
    objs=[instance(2,F(1,4),e) for e in eta]
    assert (objs[0]['error'],objs[0]['delay'])==(F(1,10),F(28,9))
    assert (objs[1]['error'],objs[1]['delay'])==(F(7,124),F(76,9))
    lim=F(1,28)
    assert all(o['error']>lim for o in objs)
    assert matrix(2,F(1,4),F(0))[0]==[1,0,0,0]
    count=0
    for m in range(2,6):
        for p in [F(1,10),F(1,4),F(2,5)]:
            vals=[instance(m,p,e) for e in eta]
            assert all(x['error']>y['error'] and x['delay']<y['delay'] for x,y in zip(vals,vals[1:]))
            count+=len(vals)
    return dict(machines=objs,eta=eta,steady_infimum=lim,matrix_regressions=count,
                absorbing_wrong_end='never_correct')
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
