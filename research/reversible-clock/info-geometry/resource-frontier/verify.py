from fractions import Fraction as F
from itertools import product, permutations
from math import isqrt

CAP=13
states={'s':0,'p':13,'j':1,'a':13,'b':5,'c':1,'g':1}
prefix=[('s','p',F(15,2)),('p','j',F(8))]
routes={r:prefix+[('j',r,k/4),(r,'g',k/4)] for r,k in
        (('a',F(2)),('b',F(49,12)),('c',F(8)))}
beta=lambda a,b: F(states[a]+states[b],2)

def root_enclosure(q,S=10**9):
    v=isqrt((q.numerator*S*S)//q.denominator)
    return F(v,S), F(v+1,S)

def aggregate(route):
    assert len(route)==4
    assert all(route[i][1]==route[i+1][0] for i in range(3))
    assert max(states[x] for a,b,k in route for x in (a,b))==CAP
    c1,c2=route[-2],route[-1]
    assert c1[2]==c2[2]
    assert beta(*c1[:2])==beta(*c2[:2])
    return c1[2]*4,beta(*c1[:2])

def clock(route,times):
    return sum(k/t + beta(a,b)*t for (a,b,k),t in zip(route,times))

def combine(x,y):
    return tuple(max(a,b) if n==1 else a+b for n,(a,b) in enumerate(zip(x,y)))

def dominates(x,y):
    return all(a<=b for a,b in zip(x,y))

def prune(s):
    return {x for x in s if not any(y!=x and dominates(y,x) for y in s)}

def times(seq1,seq2):
    return prune({combine(x,y) for x in seq1 for y in seq2})

def test():
    cb={r:aggregate(p) for r,p in routes.items()}
    assert cb=={'a':(2,7),'b':(F(49,12),3),'c':(8,1)}
    # Equality of affine coefficients of alpha(beta+u), not sampled equality.
    a,b,c=[(k,k*z) for k,z in cb.values()]
    assert tuple(bi-(2*ai+ci)/3 for ai,bi,ci in zip(a,b,c))==(F(1,12),F(1,4))
    assert clock(routes['b'],(F(1),F(1),F(1,2),F(1,2)))==F(433,12)
    ac=[(F(1),F(1),F(1,4),F(1,4)),(F(1),F(1),F(1),F(1))]
    assert [clock(routes[r],t) for r,t in zip('ac',ac)]==[F(73,2),F(35)]
    assert (2*sum(ac[0])+sum(ac[1]))/3==3
    assert (2*clock(routes['a'],ac[0])+clock(routes['c'],ac[1]))/3==36
    lo,hi=root_enclosure(F(49,3))
    assert 2*lo>8 and 2*hi<F(97,12)
    samples=0
    # Rational probes complement the all-clock inequality (not the proof).
    for aa,bb,cc in product(range(1,16),repeat=3):
        t,u,v=map(lambda n:F(n,15),(aa,bb,cc))
        T=t+u+v
        if T>3:continue
        for r,tstar in (('a',F(1,2)),('c',F(2))):
            val=clock(routes[r],(t,u,v/2,v/2))
            dx,dy,dz=t-1,u-1,v-tstar
            exp=(3-T)+F(15,2)*dx**2/t+8*dy**2/u+2*dz**2/v                   if r=='c' else (3-T)+F(15,2)*dx**2/t+8*dy**2/u+8*dz**2/v
            assert val-36==exp
            assert exp>=(3-T)+F(2,3)*(T-2-tstar)**2>=F(1,6)
            samples+=1
    antichains=[prune(p) for p in (
        [(1,7,0,9),(3,2,1,4),(2,2,1,4)],
        [(2,8,1,7),(3,1,0,3),(6,2,1,3)],
        [(1,9,2,2),(3,6,0,3),(4,6,0,3)],
    )]
    for X,Y,Z in permutations(antichains):
        assert times(times(X,Y),Z)==times(X,times(Y,Z))
        for M in range(10):
            assert {k for k in times(X,Y) if k[1]<=M} == times(
                [x for x in X if x[1]<=M],[y for y in Y if y[1]<=M])
    print('affine prices identical for all lambdas via coefficients; hidden B strictly unsupported')
    print('B feasible upper 433/12; old certified lower 217/6; common support at D=3 gives 36')
    print('exact mixture: two A plus one C, mean time 3, mean energy 36, peak 13')
    print('exact rational hard-clock checks:',samples,'; path algebra cap/association checks:',6*11)

if __name__=='__main__':test()
