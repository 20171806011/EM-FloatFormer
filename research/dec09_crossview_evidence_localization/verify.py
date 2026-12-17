"""Exact rational coherent two-window construction, not bench data."""
from fractions import Fraction as F
from itertools import product

def add(z,w):
    return z[0]+w[0], z[1]+w[1]

def mul(z,w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]

def scale(k,z):
    return k*z[0], k*z[1]

def norm(z):
    return z[0]*z[0]+z[1]*z[1]

def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)

def matrix(lam,z1,z2):
    # Direct symmetric matrix, independent of the stated bilinear gap formula.
    a=scale(F(1,2),add((1,0),lam))
    b=scale(F(1,2),add((1,0),scale(-1,lam)))
    return add(mul(a,z1),mul(b,z2)), add(mul(b,z1),mul(a,z2))

def powers(lam,z1,z2):
    return tuple(map(norm,matrix(lam,z1,z2)))

def main():
    n_states=n_balanced=n_general=n_active=0
    vals=tuple(product(map(F,range(-1,2)),repeat=2))
    points=tuple(circle(F(i,8)) for i in range(-16,17))
    for i in range(-15,16):
        r,k=circle(F(i,16))
        assert r>0 and r*r+k*k==1
        wp,wm=(r,k),(-r,k)
        for q in (wp,wm):
            assert matrix(q,(1,0),(1,0))==((1,0),(1,0))
            assert matrix(q,(1,0),(-1,0))==(q,scale(-1,q))
        n_states+=1
        for t,u in product(points,repeat=2):
            # Every matched-power pair admits distinct independently prepared phases.
            p,m=powers(wp,t,u),powers(wm,t,u)
            assert p==m and sum(p)==2
            n_balanced+=1
        for t,u in product(vals,repeat=2):
            p,m=powers(wp,t,u),powers(wm,t,u)
            assert sum(p)==sum(m)==norm(t)+norm(u)
            gap=r*(norm(t)-norm(u))
            assert p[0]-m[0]==gap and m[1]-p[1]==gap
            n_general+=1
        for tau in (F(1,3),F(1,2),F(4,5)):
            for t in points[::4]:
                # Counterfactual for another qualified, equal-power input phase.
                bp=powers(wp,(1,0),t)[0]
                bm=powers(wm,(1,0),t)[0]
                assert bp==bm==1+k*t[1]
                guard=(1-tau*tau)/2+(1-tau)*k*t[1]
                for lam,label in ((wp,1),(wm,2)):
                    drops=(bp-powers(lam,(tau,0),t)[0],
                           bp-powers(lam,(1,0),scale(tau,t))[0])
                    assert drops==(guard+lam[0]*(1-tau*tau)/2,guard-lam[0]*(1-tau*tau)/2)
                    assert tuple(j+1 for j,d in enumerate(drops) if d>guard)==(label,)
                    n_active+=1

    plus,minus=(F(3,5),F(4,5)),(F(-3,5),F(4,5))
    assert powers(plus,(1,0),(0,1))==powers(minus,(1,0),(0,1))==(F(9,5),F(1,5))
    assert matrix(plus,(1,0),(0,1)) != matrix(minus,(1,0),(0,1))
    assert powers(plus,(F(1,2),0),(1,0))[0]==F(2,5)
    assert powers(plus,(1,0),(F(1,2),0))[0]==F(17,20)
    assert powers(minus,(F(1,2),0),(1,0))[0]==F(17,20)
    assert powers(minus,(1,0),(F(1,2),0))[0]==F(2,5)
    # Same total incident power as the unbalanced calibration, but balanced.
    a,b=(F(1,2),F(1,2)),(F(1,2),F(-1,2))
    assert norm(a)+norm(b)==1 and norm(a)==norm(b)
    assert powers(plus,a,b)==powers(minus,a,b)
    a,b=(F(4,5),0),(F(3,5),0)
    p,m=powers(plus,a,b)[0],powers(minus,a,b)[0]
    assert p==F(73,125) and m==F(52,125)
    gap=p-m
    eta=gap/2
    assert gap==F(21,125) and eta==F(21,250) and p-eta==m+eta==F(1,2)
    for j in range(1,30):
        q=F(j,200)
        assert (p-q>m+q)==(q<eta)
    print("Exact unit-circle transfer pairs / matched original complex reports:",n_states)
    print("Equal-power complex input pairs with both power reports equal:",n_balanced)
    print("Unrestricted complex pairs with exact imbalance gap and conserved power:",n_general)
    print("Strict indexed causal labels, diverse lawful phase-preserving edits:",n_active)
    print("Synthetic gap 21/125; noise radius 21/250 gives common report 1/2.")

if __name__=="__main__":
    main()
