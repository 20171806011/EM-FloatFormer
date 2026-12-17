"""Rational passive fixture and independent graph/finite-rank oracles, no signals loaded."""
from fractions import Fraction as F
from functools import reduce
from itertools import product, permutations
from random import Random


def prod(xs):
    return reduce(lambda x, y: x*y, xs, F(1))


def edges(n):
    return [(i,j) for i in range(n) for j in range(n) if i != j]


def simple_directed_cycles(n):
    # Each rotation represented once (start at its least numbered vertex).
    for k in range(2,n+1):
        yield from (v for v in permutations(range(n), k) if v[0] == min(v))


def cycle_oracle(bounds, m):
    return all(prod(bounds[i,j] for i,j in zip(v,v[1:]+v[:1]))
               >= prod(m[i]**2 for i in v)
               for v in simple_directed_cycles(len(m)))


def potentials(bounds,m):
    # S_i = square of the positive real factor t_i, so exact rational updates.
    n = len(m)
    s = [F(1)]*n
    weights={(i,j):bounds[i,j]/(m[i]*m[j]) for i,j in edges(n)}
    for _ in range(n-1):
        s = [min([s[i]]+[weights[i,j]*s[j] for j in range(n) if i!=j])
             for i in range(n)]
    if any(s[i] > weights[i,j]*s[j] for i,j in edges(n)):
        return None
    return s


def verify_potentials(bounds,m,s):
    # Verify old losses and rank-one shape using squared entries; choose actual
    # factor signs separately from these positive squares.
    p2 = {(i,j):m[i]*m[j]*s[i]/s[j] for i in range(len(m)) for j in range(len(m))}
    for (i,j),limit in bounds.items():
        assert 0 < p2[i,j] <= limit
    for i in range(len(m)):
        assert p2[i,i] == m[i]**2
    for i,j,k,l in product(range(len(m)), repeat=4):
        assert p2[i,j]*p2[k,l] == p2[i,l]*p2[k,j]


def brute_exponent_oracle(ds):
    return any(all(s[i]-s[j] <= ds[i,j] for i,j in ds)
               for s in product(range(-2,1), repeat=3))


def loss_gain(r,p):
    return r*r-(r-p)**2


def det3(p):
    return sum(p[0][i]*(p[1][(i+1)%3]*p[2][(i+2)%3]
                          -p[1][(i+2)%3]*p[2][(i+1)%3])
               for i in range(3))


def exact_triangular_rank_frontier():
    B = {(i,j):F(1,4) if (j-i)%3==1 else F(4) for i,j in edges(3)}
    assert all(B[i,j]*B[j,i] == 1 for i,j in edges(3))
    assert B[0,1]*B[1,2]*B[2,0] == F(1,64)
    assert potentials(B,[F(1)]*3) is None
    for k in range(1,161):
        m = F(k,160)
        G = 2*m-m*m
        is_optimal = {1: 4*m*m, 2: F(4,25)*m*m, 3: F(0)}
        matrices = {1:[[m]*3 for _ in range(3)],
                    2:[[m if i==j else (-m/5 if (j-i)%3==1 else -4*m/5)
                        for j in range(3)] for i in range(3)],
                    3:[[m if i==j else F(0) for j in range(3)] for i in range(3)]}
        for rank,P in matrices.items():
            assert all(loss_gain(F(1),P[i][i]) == G for i in range(3))
            assert max(P[i][j]**2/B[i,j] for i,j in B) == is_optimal[rank]
            if rank==1:
                assert det3(P)==0 and all(P[i][j]*P[0][0]==P[i][0]*P[0][j]
                                          for i,j in product(range(3),repeat=2))
                below = is_optimal[rank]*F(99,100)
                assert (below*F(1,4))**3 < m**6
            elif rank==2:
                assert det3(P)==0 and P[0][0]*P[1][1]-P[0][1]*P[1][0]==F(21,25)*m*m
                assert all(sum(row)==0 for row in P)
                below = is_optimal[rank]*F(99,100)
                assert F(25,4)*below < m*m
            else:
                assert det3(P)==m**3
    print("rank/collateral exact witnesses and strict exclusions: 160 targets per rank")
    print("unit held target old-budget multipliers: rank 1 = 4; rank 2 = 4/25; rank 3 = 0")


def pilots(mu,th):
    # Direct basis pairs and normalized conjugate projections (each product
    # coefficient is rational 1/2 despite 1/sqrt(2) field amplitudes).
    r=(mu+th,mu-th)
    return (*r,(r[0]+r[1])/2,(r[0]-r[1])/2)


def exact_pilot_gate():
    worlds = [(F(mu,32), F(sign*th,32)) for mu in range(17)
              for sign in [-1,1] for th in range(32,65)]
    exact = tuple([pilots(*w) for w in worlds if w[1]>0]), tuple([pilots(*w) for w in worlds if w[1]<0])
    # Compare all opposing cross-world reports via independent extreme bands.
    half_gap=[]
    for j in range(4):
        q=[(min(w[j] for w in S),max(w[j] for w in S)) for S in exact]
        half_gap.append(max(F(0),q[0][0]-q[1][1],q[1][0]-q[0][1])/2)
    assert half_gap==[F(3,4),F(3,4),0,1]
    for j,(wp,wn) in enumerate([((0,1),(F(1,2),-1)),((F(1,2),1),(0,-1)),
                               ((F(1,4),1),(F(1,4),-1)),((0,1),(0,-1))]):
        yp,yn=pilots(*map(F,wp))[j], pilots(*map(F,wn))[j]
        y=(yp+yn)/2
        assert abs(yp-y)==abs(yn-y)==half_gap[j]
        assert (wp[0]+wp[1])*(wn[0]+wn[1])<0
    G=F(15,64)
    diag_strength=(F(1,8),F(3,8))
    assert loss_gain(F(1),diag_strength[0])==loss_gain(F(1,2),diag_strength[1])==G
    assert prod(diag_strength)==F(3,64)
    count=0
    for (mu,th),e in product(worlds,[F(k,32) for k in range(-31,32)]):
        observed=pilots(mu,th)[3]+e
        sign=1 if observed>0 else -1
        if sign==1:
            p=diag_strength[0],-diag_strength[1]
        else:
            p=-diag_strength[1],diag_strength[0]
        assert min(loss_gain(r,k) for r,k in zip((mu+th,mu-th),p))>=G
        count+=1
    print(f"fixed coherent pilot menu: {len(worlds)} exact endpoint/interior worlds; {count} report checks")
    print("largest strict admissible scalar noise radii: direct 3/4, direct 3/4, sum 0, contrast 1")
    print("at target G = 15/64 square-units, one contrast needs exact rank-one old max 3/64; rank two needs 0")


def main():
    tested=feasible=0
    n=3
    for ds in product(range(-1,2),repeat=6):
        D=dict(zip(edges(n),ds))
        Bs={e:F(4)**d for e,d in D.items()}
        m=[F(1)]*n
        S=potentials(Bs,m)
        assert (S is not None)==cycle_oracle(Bs,m)==brute_exponent_oracle(D)
        if S:
            verify_potentials(Bs,m,S)
            feasible+=1
        tested+=1
    print(f"triad rank-one budgets: {tested} exhaustive; {feasible} feasible by three exact checks")
    rng=Random(1809)
    feasible=0
    for _ in range(1536):
        m=[F(rng.randint(1,7),rng.randint(2,9)) for _ in range(4)]
        D={(i,j):m[i]*m[j]*F(rng.randint(1,7),rng.randint(1,7)) for i,j in edges(4)}
        S=potentials(D,m)
        assert (S is not None)==cycle_oracle(D,m)
        if S:
            verify_potentials(D,m,S)
            feasible+=1
    print(f"four-mode rational nonuniform budgets: 1536 exact cycle-vs-path checks; {feasible} feasible")
    exact_triangular_rank_frontier()
    exact_pilot_gate()
    print("simulation/theory only: no RF data, chip cost, or weight run")


if __name__=="__main__":
    main()
