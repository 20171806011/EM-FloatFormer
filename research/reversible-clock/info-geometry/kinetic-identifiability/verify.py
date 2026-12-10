"""Exact finite model checks for same information geometry, different kinetics."""
from fractions import Fraction as F
from itertools import product

states=list(product((0,1),repeat=2))

def matrix(p,k,m):
    K=[[F(0) for _ in states] for _ in states]
    for i,(x,y) in enumerate(states):
        xrate=k*((1-p) if x else p)
        yrate=m/2
        j=states.index((1-x,y)); l=states.index((x,1-y))
        K[i][j]=xrate
        K[i][l]=yrate
        K[i][i]=-xrate-yrate
    return K

def rank(B):
    A=[list(row) for row in B]; r=0
    for col in range(len(A[0])):
        row=next((i for i in range(r,len(A)) if A[i][col]),None)
        if row is None:continue
        A[row],A[r]=A[r],A[row]
        v=A[r][col]
        A[r]=[a/v for a in A[r]]
        for i in range(r+1,len(A)):
            w=A[i][col]
            A[i]=[x-w*y for x,y in zip(A[i],A[r])]
        r+=1
    return r

def checks(p,k,m):
    K=matrix(p,k,m)
    pi=[(p if x else 1-p)/2 for x,y in states]
    B=[tuple([F(1),x-p,F(y)-F(1,2),(x-p)*(F(y)-F(1,2))]) for x,y in states]
    spectrum=[F(0),-k,-m,-k-m]
    assert sum(pi)==1 and rank(B)==4
    for i in range(4):
        assert sum(K[i])==0 and K[i][i]<0
        for j in range(4):
            if i!=j:assert K[i][j]>=0
            assert pi[i]*K[i][j]==pi[j]*K[j][i]
        for l in range(4):assert sum(K[i][j]*B[j][l] for j in range(4))==spectrum[l]*B[i][l]
    assert all(sum(pi[i]*K[i][j] for i in range(4))==0 for j in range(4))
    I=sum(pi[i]*((x-p)/(p*(1-p)))**2 for i,(x,y) in enumerate(states))
    assert I==1/(p*(1-p))
    activity=sum(pi[i]*-K[i][i] for i in range(4))
    assert activity==2*k*p*(1-p)+m/2
    return sorted(spectrum),pi,I,activity

def main():
    n=0
    for j in range(8,57):
        p=F(j,64)
        for a,b in [(F(2),F(1)),(F(100),F(1)),(F(17,3),F(2,9)),(F(1),F(1))]:
            s1,pi1,I1,A1=checks(p,a,b)
            s2,pi2,I2,A2=checks(p,b,a)
            assert (s1,pi1,I1)==(s2,pi2,I2)
            if p==F(1,2):assert A1==A2
            assert ((I1/b)/(I1/a))==a/b
            assert 4<=1/(p*(1-p))<=F(64,7)
            n+=1
    print('paired generators: exact balance, four independent eigenvectors, stationary law, Fisher information, mid activity:',n)
    # u=e^{-k D} at the reachability threshold; this is exact algebra.
    q=lambda u:F(7,8)-F(5,8)*u
    assert q(F(1,5))==F(3,4)
    for j in range(101):
        u=F(j,100)
        assert (q(u)>=F(3,4))==(u<=F(1,5))
    print('exact terminal envelope comparisons:',101)
    print('a=100,b=1,D=4: slow lower, fast upper, ratio lower',
          F(1,4),F(16,7)/400,F(7,16)*100)
    assert F(1,4)==(F(16,7)/400)*F(175,4)
    # Scratch check: identical X and R marginals, conditional support sizes differ.
    copied={(x,r):F(int(x==r),2) for x,r in states}
    independent={(x,r):F(1,4) for x,r in states}
    for j in (0,1):
        for k in (0,1):
            assert sum(copied[z] for z in states if z[j]==k)==F(1,2)
            assert sum(independent[z] for z in states if z[j]==k)==F(1,2)
    supports=lambda z:[sum(z[x,r]>0 for r in (0,1)) for x in (0,1)]
    assert supports(copied)==[1,1] and supports(independent)==[2,2]
    print('conditional scratch support sizes:',supports(copied),supports(independent))
if __name__=='__main__':main()
