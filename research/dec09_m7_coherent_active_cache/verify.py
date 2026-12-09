"""Exact robust simulation of active projected feedback by two fixed reads."""
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
from random import Random


def dot(p,x):
    return p[0]*x[0]+p[1]*x[1]


def det(p,q):
    return p[0]*q[1]-p[1]*q[0]


def unit(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def fixed_extreme(menu):
    return max(combinations_with_replacement(menu,2),key=lambda A:abs(det(*A)))


def color(p,q,e):
    w=2*e
    if not w:
        return 0
    return (((p+q)//w)+3*((p-q)//w))%8


def gap(c,lo,hi):
    return (lo-c,True) if c<lo else (c-hi,False) if c>=hi else (F(0),True)


def meets(i,j,U,V,w):
    dx,bx=gap(U,i*w,(i+1)*w)
    dy,by=gap(V,j*w,(j+1)*w)
    return dx+dy<w or (dx+dy==w and bx and by)


def retrieve(p_hat,q_hat,e,label):
    if not e:
        return p_hat,q_hat
    w=2*e; U=p_hat+q_hat; V=p_hat-q_hat
    hits=[]
    for i in range((U-w)//w,(U+w)//w+1):
        for j in range((V-w)//w,(V+w)//w+1):
            if (i+3*j)%8==label and meets(i,j,U,V,w):
                hits.append((i,j))
    (i,j),=hits
    u=(i+F(1,2))*w; v=(j+F(1,2))*w
    return (u+v)/2,(u-v)/2


def check_coloring():
    for di,dj in product(range(-2,3),repeat=2):
        if (di,dj)!=(0,0) and (abs(di),abs(dj))!=(2,2):
            assert (di+3*dj)%8
    # Closed report support, half-open cache bins. An excluded upper edge
    # cannot be resurrected by touching exactly at a gap boundary.
    assert not meets(0,0,F(2),F(1),F(1))
    assert meets(0,0,F(-1),F(0),F(1))


def check_simulation():
    rng=Random(71023)
    menus=[[(F(1),F(0)),unit(F(1,4096)),unit(F(1,8192))],
           [unit(F(k,8)) for k in range(-16,17)],
           [(F(1),F(0)),(F(3,5),F(4,5)),(F(3,5),F(-4,5))]]
    for _ in range(40):
        menus.append([unit(F(rng.randint(-100,100),rng.randint(1,37))) for _ in range(7)])
    pairs=total=0
    for menu in menus:
        p,q=fixed_extreme(menu)
        dn=det(p,q)
        assert dn
        coeff=[(det(w,q)/dn,det(p,w)/dn) for w in menu]
        assert all(abs(a)<=1 and abs(b)<=1 for a,b in coeff)
        states=[(F(i,16),F(j,16)) for i,j in product([-16,-3,0,1,12],repeat=2)]
        for x,e in product(states,[F(0),F(1,128),F(1,17)]):
            v,z=dot(p,x),dot(q,x)
            c=color(v,z,e)
            for r,s in product([-1,0,1],repeat=2):
                vp,zp=retrieve(v+r*e,z+s*e,e,c)
                assert abs(v-vp)+abs(z-zp)<=e
                for (a,b),w in zip(coeff,menu):
                    assert a*v+b*z == dot(w,x)
                    assert abs(a*vp+b*zp-dot(w,x))<=e
                    total+=1
                pairs+=1
    print(f"three-bit fixed simulation: {len(menus)} exact angular menus, {pairs} report pairs, {total} virtual projection checks")


def states_example():
    e=F(1,32)
    menu=[(F(1),F(0)),(F(3,5),F(4,5)),(F(3,5),F(-4,5))]
    states=[(g,s,(10*e*g+s*3*e/2*menu[g][0],s*3*e/2*menu[g][1]))
            for g,s in product(range(3),[-1,1])]
    def same_report(u,v,k):
        return abs(dot(menu[k],u)-dot(menu[k],v))<=2*e
    for (g,a,u),(h,b,v) in combinations(states,2):
        assert abs(u[0]-v[0])>e
        assert max(S(u),S(v))<1
        if same_report(u,v,0):
            assert g==h and not same_report(u,v,g)
    stat=0
    for p,q in combinations_with_replacement(range(3),2):
        omitted=set(range(3))-{p,q}
        assert omitted
        for o in omitted:
            u,v=[x for g,s,x in states if g==o]
            for k in [p,q]:
                center=(dot(menu[k],u)+dot(menu[k],v))/2
                assert abs(center-dot(menu[k],u))<=e and abs(center-dot(menu[k],v))<=e
        stat+=1
    # Fixed axes 0,1 plus one cache bit (the sign of group 2; otherwise dummy).
    for (g,a,u),(h,b,v) in combinations(states,2):
        if same_report(u,v,0) and same_report(u,v,1):
            assert (g==2 and a>0)!=(h==2 and b>0)
    print(f"six-state control: active zero old bits; all {stat} fixed schedules fail with zero bits; one bit suffices fixed")


def S(x):
    return x[0]**2+x[1]**2


if __name__=="__main__":
    check_coloring()
    check_simulation()
    states_example()
    print("synthetic exact arithmetic only; no device or signal run")
