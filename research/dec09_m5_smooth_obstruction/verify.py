"""Exact rational verification for a single physical quadrature-projection family."""
from fractions import Fraction as R
from itertools import combinations, product

C=(466,149,10385,4511,0)
A=(325,123,839,869)
s=R(9,100)
r=R(1,1000)
eps=R(1,100)
desired=({(0,1),(0,4),(1,4)},{(0,4),(1,4),(2,3)},
         {(2,4),(3,4)},{(1,3),(2,4),(3,4)})


def unit(a):
    return (R(10**6-a*a,10**6+a*a),R(2000*a,10**6+a*a))


def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))


P=[unit(c) for c in C]
V=[unit(c) for c in A]
assert all(dot(v,v)==1 for v in P+V)
assert all(abs(P[i][0]-P[j][0])>R(1,50) for i,j in combinations(range(5),2))
assert all(abs(a*d-b*c)>R(1,50) for a,b in P for c,d in V)
Z=[[dot(a,c) for c in P] for a in V]
pairs=list(combinations(range(5),2))
assert all(sum((a-b)**2 for a,b in zip(P[i],P[j],strict=True))>R(1,25) for i,j in pairs)
assert R(1,5)-2*r>2*eps and r<eps

bad_sets=[]
for a,row in enumerate(Z):
    bad=set()
    for i,j in pairs:
        d=abs(row[i]-row[j])
        assert d>R(1,50) # even with full arc widths there are no noiseless input collisions
        if d<2*s:
            assert d<R(43,250)
            assert d+2*r<2*s
            y=(row[i]+row[j])/2
            assert abs(y-row[i])<s and abs(y-row[j])<s
            bad.add((i,j))
        else:
            assert d>R(47,250)
            assert d>2*(s+r)
    assert bad==desired[a]
    bad_sets.append(bad)

def edges(q,S,B):
    return all(any(not any(i in S and j in S for i,j in B[a]) for a in range(2*n,2*n+2))
               for n in q)

def cost(q,B):
    for k in range(1,6):
        for colors in product(range(k),repeat=5):
            if all(edges(q,{i for i,c in enumerate(colors) if c==a},B) for a in range(k)):
                return k
    raise AssertionError("Singletons must work")

mins=[]
for mask in range(32):
    S={j for j in range(5) if mask>>j&1}
    if not edges((0,1),S,bad_sets) and all(edges((0,1),S-{i},bad_sets) for i in S):
        mins.append(tuple(sorted(S)))
assert set(mins)=={(0,4),(1,4),(2,4),(3,4),(0,1,2,3)}
assert [cost(q,bad_sets) for q in [(0,),(1,),(0,1)]]==[2,2,3]
assert cost((0,1),[set()]*4)==1
assert R(43,500)<R(47,500)-r==R(93,1000)
print("Exact rational quadrature: 9 unit vectors, 40 pair/action margins, 10 chord-separation pairs")
print("Arc radius 1/1000, output budget +/-9/100, chord error tolerance 1/100")
print("Bad edges by row:",[sorted(x) for x in bad_sets])
print("Minimal incompatibilities:",sorted(mins))
print("A0/A1 independently require 2/2 labels; shared exactly 3; noiseless shared 1")
print("Gaussian tail constants: forced bad-pair 43/500; uniform good decoder 93/1000")
