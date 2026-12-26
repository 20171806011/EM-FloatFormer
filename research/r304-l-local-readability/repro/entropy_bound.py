"""Integer verification of two-variable entropy bound. No numerical solver used."""
from certify import F,I,ln,ln2,en,a,b,c,theta,d,v,w,sqrti

def check(N=2048):
    # Coefficients in units of 10^(-8). Entropy tangent values rounded UP.
    K=10**8
    A,B,C,D,W=-1636000,-74138823,-230281383,295321324,32631979
    L=10**12
    J=[(-ln(F(2*i+1,2*N))/ln2).u for i in range(N)]
    H=[]
    for i in range(N+1):
        y=max(i*J[j]+(N-i)*J[N-1-j] for j in (i-1,i) if 0<=j<N)
        H.append((L*y).__ceil__())
    # h2(i/N) at both endpoints of an interval is majorized by the
    # tangent at its midpoint, H[i]/(N*L) dominates either adjacent tangent.
    base=[(K*i*(N-i)-A*N*N-B*N*i)*L-W*H[i]*N for i in range(N+1)]
    other=[-C*N*j*L-W*H[j]*N for j in range(N+1)]
    minimum=min(base[i]+min(val-D*i*j*L for j,val in enumerate(other)) for i in range(N+1))
    assert minimum>0
    lower=(A+B*a+C*theta+D*theta*(1-b)+W*en(b))/K
    assert lower.l>F('.02433400246')
    safe=I('.02433400246')
    print('cells',N*N,'scaled minimum',minimum,'denominator',K*N*N*L)
    print('hidden loss lower bound',lower)
    rho=sqrti((v-w)/v);u=a/(1-a);z=(1-rho)/(u*(1+rho*u));M=rho*(1-z*u)
    for name,h,op in [('spectral',1-2*a-2*z*d,M),('path score',1-2*a,rho)]:
        ans=d+(h-sqrti(h*h+4*op*op*(v-safe)))/2
        print(name,'gap',ans)
        assert ans.l>F('.02545' if name=='spectral' else '.01672')
    print('PASS')
if __name__=='__main__':check()

