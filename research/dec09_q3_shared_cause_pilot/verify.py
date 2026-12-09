"""Exact algebraic pilot and conditional interval replay. No receiver."""
from fractions import Fraction as Q
from itertools import combinations, product

def prior_delta_bounds(B,a,b,E,F):
    return abs(a)<=2*(B+E) and abs(b)<=2*(B+F) and abs(a-b)<=2*(E+F)

def eq_oracle(B,a,b,E,F):
    # Scale integer-only examples; exhaustive feasible hardware shift.
    return any(abs(s+a)<=2*E and abs(s+b)<=2*F for s in range(-2*B,2*B+1))

def polygon_vertices(P,B,E,y):
    # x is path term P, z hardware combination; enumerate vertices
    # of the three strips; no conditional endpoint theorem used.
    l,h=P
    borders=[(1,0,l),(1,0,h),(0,1,-B),(0,1,B),(1,1,y-E),(1,1,y+E)]
    for (a,b,c),(d,e,f) in combinations(borders,2):
        det=a*e-b*d
        if det==0: continue
        x=Q(c*e-b*f,det)
        z=Q(a*f-c*d,det)
        if l<=x<=h and abs(z)<=B and abs(x+z-y)<=E:
            yield x,z

def true_range(P,B,E,F,y,g):
    vals=[z+g*x for x,z in polygon_vertices(P,B,E,y)]
    return (min(vals)-F,max(vals)+F) if vals else None

def overlap(X,Y):
    return max(X[0],Y[0])<=min(X[1],Y[1])

def conditional_gap(pL,pH,B,E,F,y,g):
    return max(-B,y-pL-E)+g*pL-F-(min(B,y-pH+E)+g*pH+F)

def global_fixture():
    terms=(-1,0,1)
    global_count=0
    for P0,P1,B,E,F,g in product(range(-4,3),range(-3,4),range(5),range(4),range(4),terms):
        if P0>=P1: continue
        d=P1-P0
        rates=prior_delta_bounds(B,d,g*d,E,F)
        # Each class admits two more integer path levels away from the guard
        # than its nearest feasible boundary. Directly check all pairs.
        brute=any(eq_oracle(B,q-p,g*(q-p),E,F)
                  for p in range(P0-2,P0+1) for q in range(P1,P1+3))
        assert rates==brute
        global_count+=1
    return global_count

def conditional_fixture():
    pairs=[((-4,-1),(1,4)),((-4,0),(1,4)),((1,2),(3,5)),
           ((-4,-3),(-2,-1)),((0,0),(1,2)),((-2,-2),(0,0))]
    count=0; skips=0
    for (P0,P1),B,E,F,y in product(pairs,range(6),map(Q,range(4)),map(Q,range(3)),
                                  [Q(x,2) for x in range(-20,21)]):
        d=P1[0]-P0[1]
        a0=true_range(P0,B,E,F,y,0)
        a1=true_range(P1,B,E,F,y,0)
        if a0 is None or a1 is None:
            skips+=1
            continue
        b0=true_range(P0,B,E,F,y,-1)
        b1=true_range(P1,B,E,F,y,-1)
        assert b0 is not None and b1 is not None
        ga=conditional_gap(P0[1],P1[0],B,E,F,y,0)
        gb=conditional_gap(P0[1],P1[0],B,E,F,y,-1)
        assert ga==a0[0]-a1[1]
        assert gb==b0[0]-b1[1]==ga+d
        assert (ga<=0)==overlap(a0,a1) and (gb<=0)==overlap(b0,b1)
        count+=1
    return count,skips

def concrete():
    B,E,F,y=Q(3),Q(3,4),Q(3,4),Q(0)
    P0=(-Q(1),-Q(1));P1=(Q(1),Q(1))
    by=[true_range(p,B,E,F,y,0) for p in [P0,P1]]
    opp=[true_range(p,B,E,F,y,-1) for p in [P0,P1]]
    assert by==[(Q(-1,2),Q(5,2)),(Q(-5,2),Q(1,2))]
    assert opp==[(Q(1,2),Q(7,2)),(Q(-7,2),Q(-1,2))]
    assert overlap(*by) and not overlap(*opp)
    # At precisely 1/2 extra auxiliary mismatch radius, the opposed
    # intervals touch at the origin.
    at=[true_range(p,B,E,F+Q(1,2),y,-1) for p in [P0,P1]]
    assert at[0][0]==at[1][1]==0
    checks=0
    for k in range(-99,100):
        beta=Q(k,100)
        refl=(1-beta)/(1+beta)
        opp_refl=(1+beta)/(1-beta)
        assert refl>0 and opp_refl>0 and refl*opp_refl==1
        checks+=1
    return checks

if __name__ == "__main__":
    print("global sharp guards, direct integer hard-world checks",global_fixture())
    live,skip=conditional_fixture()
    print("disputed old reports, independent polygon projection",live,"unqualified single/empty cells",skip)
    print("exact normal-incidence reciprocal frequency multipliers",concrete())
    print("disputed y0=0, bypass tubes [-1/2,5/2],[-5/2,1/2]; opposed [1/2,7/2],[-7/2,-1/2]")
    print("additional opposed hardware/epoch error radius 1/2 makes equality touch; no RF observations")
