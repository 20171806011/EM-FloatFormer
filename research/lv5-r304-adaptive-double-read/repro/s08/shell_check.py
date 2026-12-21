"""Integer certificate for the failure of the unrestricted replica L2 bound."""
from fractions import Fraction as F
from math import comb
D=10**15
q0,q1=F(452635694307431,D),F(452635694307433,D)
r0,r1=F(283617917258344,D),F(283617917258345,D)
def replica(n,k,exact=False):
    P=1+q1*q1+2*q1*r1*r1
    vals=[(r0**i/(1+q1*r1*r1)+q0*r0**(4-i)/(q1+r1*r1))/P for i in range(5)]
    def W(x,y,c,d):
        return int(10**18*q0**(x+y)*vals[x*(1+c)+y*(1+d)])
    goal=10**(18*n)
    tot=0
    for i in range(n+1):
        c=int(i!=k if exact else i>k)
        for d in range(2):
            a,b,e,f=[W(x,y,c,d) for x,y in [(0,0),(0,1),(1,0),(1,1)]]
            # Sum over all |s|=i, by target t weight. Evaluate tail by complement.
            full=(a+b)**(n-i)*(e+f)**i
            low=sum(comb(n-i,u)*a**(n-i-u)*b**u*comb(i,v)*e**(i-v)*f**v for u in range(min(n-i,k)+1) for v in range(min(k-u,i)+1) if not exact or u+v==k)
            tot+=comb(n,i)*(full-low if d else low)
    print(n,k,tot*10**12//goal)
    assert tot>goal
    return F(tot,goal)
assert replica(70,8)>F('1.0000182453')
assert replica(194,15,True)>F('1.0000000345')
