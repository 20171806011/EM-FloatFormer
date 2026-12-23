"""R304 Supplement 74. Finite identities and rational enclosures only."""
from fractions import Fraction as Q
from itertools import permutations,product
if not __debug__:
    raise RuntimeError("enable assertions")

ql,qh = Q(".452635694306432"),Q(".452635694308432")
rl,rh = Q(".283617917258245"),Q(".283617917258445")
cl,ch = Q("1.1303531785"),Q("1.1303531790")
d,t = Q(".115"),Q(".283")
rho = Q("1.000007")

def log_bounds(x):
    assert x>1
    y=(x-1)/(x+1)
    n=17
    lo=2*sum(y**j/j for j in range(1,2*n,2))
    return lo,lo+2*y**(2*n+1)/((2*n+1)*(1-y*y))

def ratio_proof():
    assert 1-1/cl>d and 1-2*t>d
    K0=rh*(1+qh)/(1+ql*rl**2)
    K1=rh*(1+qh)/(ql+rl**2)
    lam=Q(".78")
    assert max(K0,K1)<lam
    p0=ql*(ql+rl**2)/ch**2
    p1=qh*(qh+rh**2)/cl**2
    assert Q(".188")<p0<=p1<Q(".189")
    assert (1-lam)*p0/4>Q(".01")
    # exp(1/100) <= 100/99, log(1+x) <= x.
    assert d/100-t*p1/99 > Q(".0006")
    assert d/100>Q(".0006")
    # Off-diagonal triangle, in each direction for the two symbols.
    for x,y,z in product(range(2),repeat=3):
        for i,j in ((0,1),(1,0)):
            assert int((x,y)==(i,j))+int((y,z)==(i,j))>=int((x,z)==(i,j))
    L=(1+qh*rh)/cl
    two=(1+qh*rh**3+2*qh*rh*(1+qh*rh)+qh**2*(rh**3+qh))/cl**3
    assert two<Q(".968")<(1+ql*rl)/ch and L<1
    c0=log_bounds((1+qh)/cl)[1]
    l0=log_bounds(1/L)[0]
    l1=log_bounds(rho)[0]
    assert c0<Q(".25085") and l0>Q(".00175") and l1>Q(".00000699997")
    R=151787
    assert Q(17,16)<=R*l1 and Q(49,8)<=R*d*l0 and 4<=R*Q(".0006")
    assert R*l0>25
    assert 1+R*c0<38077
    print("pi(1)",float(p0),float(p1),"off diagonals",float(K0),float(K1))
    print("C upper, -log L lower, log rho lower",float(c0),float(l0),float(l1))
    print("R, ratio upper",R,float(1+R*c0))

# Use the seven gate types of 29 except OR, ruled out by 32.
gates = [(2,1),(2,2),(8,2),(6,2),(228,3),(78,3)]
def truth(m,inputs):
    return (m>>sum(x<<i for i,x in enumerate(inputs)))&1

def freeze_tests():
    # A restricted output is simple, always full, or expensive on an event.
    tests=0
    for m,n in gates:
        for mask in range(1<<n):
            H=[i for i in range(n) if mask>>i&1]
            Y=[i for i in range(n) if i not in H]
            if (n==1 and mask==0) or (m==228 and mask==1):
                continue
            tests+=1
            costly=set()
            always=True
            for h in product((0,1),repeat=len(H)):
                tab=[]
                for b in range(1<<len(Y)):
                    z=[0]*n
                    for i,v in zip(H,h):
                        z[i]=v
                    for a,i in enumerate(Y):
                        z[i]=b>>a&1
                    tab.append(truth(m,z))
                if tab[0] or len(set(tab))==1:
                    costly.add(h)
                full=all(any(tab[x]!=tab[x^(1<<j)] for x in range(len(tab))) for j in range(len(Y)))
                if not full or len(Y)<2:
                    always=False
                if len(Y)==2 and tab==[0,0,0,1]:
                    assert m==8 or (m==228 and mask==2)
                    if m!=8:
                        always=False
            if always:
                continue
            assert len(Y)<=2
            alphabet=list(product((0,1),repeat=len(H)))
            events=[set(alphabet)]
            for i in range(len(H)):
                for a in (0,1):
                    events.append({x for x in alphabet if x[i]==a})
                for j in range(i):
                    for a in (0,1):
                        events.append({x for x in alphabet if x[i]^x[j]==a})
            assert any(e<=costly for e in events)
    print("nonsimple tests",tests)

def reverse_tests():
    # Symbols 0=a, 1=b, and the others are external. A non-aligned gate
    # misses a desired argument outright or requires a=0 or a bit to be 1.
    counts=[0]*4
    for m,n in gates:
        for args in permutations(range(5),n):
            def identity(which,z):
                return all(truth(m,[v if j==which else z[j] for j in args])==v for v in (0,1))
            words=list(product((0,1),repeat=5))
            if m==228 and args[1:]==(1,0):
                counts[0]+=1
                continue
            if any(not any(identity(i,z) for z in words) for i in (0,1)):
                counts[1]+=1
                continue
            ok=[z for z in words if identity(1,z)]
            if any(all(z[j] for z in ok) for j in range(5)):
                counts[2]+=1
                continue
            assert all(not z[0] for z in ok),(m,args)
            counts[3]+=1
    print("cofactor tests",counts)

if __name__=="__main__":
    freeze_tests()
    reverse_tests()
    ratio_proof()
    print("PASS")
