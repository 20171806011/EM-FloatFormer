"""Exact rational matrix and small support-pattern replay."""
from fractions import Fraction as F
from itertools import combinations, product

Z=(F(0),F(0))
ONE=(F(1),F(0))
NEG=(F(-1),F(0))
I=(F(0),F(1))
def add(x,y): return x[0]+y[0],x[1]+y[1]
def conj(x): return x[0],-x[1]
def mul(x,y): return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def sc(a,x): return a*x[0],a*x[1]
def power(x): return x[0]**2+x[1]**2
def div(x,y): return sc(1/power(y),mul(x,conj(y)))
def dot(u,v):
    z=Z
    for x,y in zip(u,v): z=add(z,mul(x,y))
    return z
def weights(row): return tuple(map(power,row))
def obs(row,z): return power(dot(row,z))
def gram(row): return tuple(mul(row[j],conj(row[k])) for j,k in combinations(range(len(row)),2))
def meets(adj):
    return all(len(set(adj[a])&set(adj[b]))!=1 for a,b in combinations(range(len(adj)),2))
def check_matrix(U):
    for i,j in product(range(len(U)),repeat=2):
        assert U[i][j]==U[j][i]
        assert dot(U[i],tuple(map(conj,U[j])))==(ONE if i==j else Z)

def exact_pair_or_cycle(n):
    """Enumerate all undirected supports with two neighbors per row (loops count once)."""
    adj=[set() for _ in range(n)]
    def expand(i):
        if i==n:
            yield tuple(map(frozenset,adj))
            return
        todo=2-len(adj[i])
        possible=[j for j in range(i,n) if j not in adj[i] and len(adj[j])<2]
        for js in combinations(possible,todo):
            for j in js:
                adj[i].add(j); adj[j].add(i)
            yield from expand(i+1)
            for j in js:
                adj[i].discard(j); adj[j].discard(i)
    yield from expand(0)

def check_patterns():
    total=qualified=0
    for n in range(2,9):
        for adj in exact_pair_or_cycle(n):
            total+=1
            if not meets(adj): continue
            qualified+=1
            unseen=set(range(n))
            while unseen:
                i=min(unseen)
                component={i}
                while True:
                    next_set=component.union(*(adj[j] for j in component))
                    if next_set==component: break
                    component=next_set
                unseen-=component
                assert len(component) in (2,4)
                if len(component)==2:
                    assert all(adj[j]==component for j in component)
                else:
                    assert all(j not in adj[j] for j in component)
                    side=component-adj[i]
                    assert all(adj[j]==adj[i] for j in side)
                    assert all(adj[j]==side for j in adj[i])
    return total,qualified

def stencil(row):
    n=len(row)
    b=[ONE]*n
    p0=obs(row,b)
    terms=[]
    for j,k in combinations(range(n),2):
        def double_diff(v,w):
            a=list(b); c=list(b); d=list(b)
            a[j]=d[j]=v; c[k]=d[k]=w
            return obs(row,d)-obs(row,a)-obs(row,c)+p0
        re=double_diff(NEG,NEG)/8
        im=re-double_diff(NEG,I)/4
        terms.append((re,im))
    return tuple(terms)

def mk_blocks(choose0,choose1):
    x=(F(4,5),F(2,5)); y=(F(1,5),F(-2,5))
    a,b=(conj(y),conj(x)) if choose0 else (x,y)
    c,d=(conj(y),conj(x)) if choose1 else (x,y)
    return ((a,b,Z,Z,Z,Z),(b,a,Z,Z,Z,Z),
            (Z,Z,Z,Z,c,d),(Z,Z,Z,Z,d,c),
            (Z,Z,c,d,Z,Z),(Z,Z,d,c,Z,Z))

def main():
    total,count=check_patterns()
    assert total>0 and count>0
    worlds=[mk_blocks(a,b) for a,b in product((False,True),repeat=2)]
    fixed=worlds[0]
    n_cells=0
    zcal=(ONE,sc(F(1,2),ONE),ONE,ONE,ONE,sc(F(1,2),ONE))
    traces=set()
    for U in worlds:
        check_matrix(U)
        assert all(dot(row,(ONE,)*6)==ONE for row in U)
        assert tuple(map(gram,U))==tuple(map(gram,fixed))
        assert tuple(map(stencil,U))==tuple(map(gram,U))
        traces.add(tuple(obs(U[i],zcal) for i in (0,2)))
        for i,row in enumerate(U):
            for z in product((ONE,NEG,I),repeat=6):
                assert obs(row,z)==obs(fixed[i],z)
                n_cells+=1
            for j,w in enumerate(weights(row)):
                z=[ONE]*6; z[j]=sc(F(1,2),ONE)
                assert 1-obs(row,z)==F(3,4)*w
    assert len(traces)==4
    assert {a for a,b in traces}=={F(2,5),F(17,20)}
    assert {b for a,b in traces}=={F(2,5),F(17,20)}

    # Same two-port support, but a labeled coherent common response that
    # differs across its edge. The row-swapped candidate fails reciprocity.
    A=tuple(tuple(fixed[i][j] for j in range(2)) for i in range(2))
    phases=(ONE,I)
    U=tuple(tuple(mul(mul(phases[i],A[i][j]),phases[j]) for j in range(2)) for i in range(2))
    check_matrix(U)
    row_sums=tuple(dot(row,(ONE,ONE)) for row in U)
    assert row_sums[0]!=row_sums[1]
    swapped_edge=[]
    for i,j in ((0,1),(1,0)):
        c=row_sums[i]
        p=mul(U[i][j],conj(U[i][i]))
        swapped_edge.append(div(add((power(U[i][i]),F(0)),p),conj(c)))
    assert swapped_edge[0]!=swapped_edge[1]

    # A dense three-tap coherent positive control using a lossless reflector.
    v=(F(1,3),F(2,3),F(2,3))
    dense=tuple(tuple((F(i==j)-2*v[i]*v[j],F(0)) for j in range(3)) for i in range(3))
    check_matrix(dense)
    for row in dense:
        assert stencil(row)==gram(row)
        for j in range(3):
            k,l=[i for i in range(3) if i!=j]
            g=lambda a,b:mul(row[a],conj(row[b]))
            assert power(row[j])**2==power(g(j,k))*power(g(j,l))/power(g(k,l))

    print("Exact row-degree-two reciprocal support patterns through n=8:",total)
    print("Passing no-singleton-intersection supports, all pairs or squares:",count)
    print("Direct per-port powers on phase-grid inputs, four compatible worlds:",n_cells)
    print("Independent complementary block orientations identified by two pinned scalars.")
    print("Exact finite mixed-phase contrasts, dense control and unequal-common positive control pass.")

if __name__=="__main__":
    main()
