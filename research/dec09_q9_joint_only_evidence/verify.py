"""Exact shared-state channel and finite dual checks; no solver or measurement."""
import itertools as I
import json
from fractions import Fraction as F
from math import comb
from pathlib import Path
from random import Random

HERE=Path(__file__).resolve().parent


def sign(x,m):
    return 1-2*((x&m).bit_count()%2)


def masks(n,k=2):
    return [m for m in range(1,1<<n) if m.bit_count()<=k]


def score(joint):
    return sum(max(row) for row in joint)


def balanced(joint,n,k=2):
    total=len(joint)*(1<<n)
    for row in joint:
        for m in masks(n,k):
            assert sum(p*sign(x,m) for x,p in enumerate(row))==0
    for x in range(1<<n):
        assert sum(row[x] for row in joint)==F(1,1<<n)
    return total


def partition(n,cells,k):
    assert sorted(x for cell in cells for x in cell)==list(range(1<<n))
    j=[[F(1,1<<n) if x in cell else F(0) for x in range(1<<n)] for cell in cells]
    assert score(j)==F(len(cells),1<<n)
    balanced(j,n,k)


def cosets(n):
    k=n.bit_length()
    C={sum(((w&j).bit_count()%2)<<(j-1) for j in range(1,n+1))
       for w in range(1<<k)}
    assert len(C)==1<<k
    left=set(range(1<<n)); cells=[]
    while left:
        z=min(left)
        cell={z^t for t in C}
        cells.append(cell)
        left-=cell
    return cells


def grouped(cells,K):
    assert K>0
    if K>=len(cells):return cells
    return cells[:K-1]+[set().union(*cells[K-1:])]


def atom_layer(n):
    if n%2:
        k=(n+1)//2
        layers={0:F(1,n+1),k:F(n,n+1)}
    else:
        k=n//2
        layers={0:F(1,n+2),k:F(1,2),k+1:F(k,n+2)}
    assert sum(layers.values())==1
    assert sum(w*d for d,w in layers.items())==F(n,2)
    assert sum(w*d*(d-1) for d,w in layers.items())==F(n*(n-1),4)
    return [layers.get(x.bit_count(),F(0))/comb(n,x.bit_count()) for x in range(1<<n)]


def xor_subcube_joint(n):
    E=atom_layer(n); K=1<<(n-2)
    return [[E[x^z]/K for x in range(1<<n)] for z in range(K)]


def distance_type(gs):
    return tuple(sorted((x^y).bit_count() for x,y in I.combinations(gs,2)))


def apply_perm(x,p):
    return sum(((x>>i)&1)<<j for i,j in enumerate(p))


def check_duals():
    certs=json.loads((HERE/"certificates.json").read_text())
    ms=certs["masks"]
    assert ms==masks(4) and certs["scale"]==8
    covered=set(); dual_checks=0
    for row in certs["cases"]:
        g,a,b=row["guesses"],row["lambda8"],row["mu8"]
        assert len(set(g))==3 and len(a)==16 and len(b)==3 and all(len(v)==10 for v in b)
        expected_type=tuple(row["distances"])
        for shift,p in I.product(range(16),I.permutations(range(4))):
            moved=tuple(sorted(apply_perm(x^shift,p) for x in g))
            assert distance_type(moved)==expected_type
            covered.add(moved)
        assert sum(a)==row["numerator"]<=20
        for y,x in I.product(range(3),range(16)):
            assert a[x]+sum(k*sign(x,m) for k,m in zip(b[y],ms)) >= 8*(x==g[y])
            dual_checks+=1
    assert covered==set(I.combinations(range(16),3))
    w=certs["cases"][0]
    j=[[F(z,32) for z in row] for row in w["primal2"]]
    assert all(x>=0 for row in j for x in row)
    balanced(j,4)
    assert len(j)==3 and score(j)==sum(j[y][g] for y,g in enumerate(w["guesses"]))==F(5,32)
    # Check that the finite Lean table is exactly the same certificate.
    def vec(xs):
        return "["+", ".join(vec(x) if isinstance(x,list) else str(x) for x in xs)+"]"
    table=("def cells : List Cert := [\n"+",\n".join(
        f"  ⟨{vec(c['guesses'])}, {vec(c['lambda8'])}, {vec(c['mu8'])}⟩" for c in certs["cases"]
        )+"\n]\n"+f"def primal2 : List (List Nat) := {vec(w['primal2'])}")
    assert table in (HERE/"JointEvidence.lean").read_text()
    return len(covered),dual_checks


def deterministic_n4():
    ones={m:sum(1<<x for x in range(16) if sign(x,m)==-1) for m in masks(4)}
    sizes=[]
    for s in range(1,1<<16):
        z=s.bit_count()
        if z%4==0 and all(2*(s&idx).bit_count()==z for idx in ones.values()):
            sizes.append(z)
    assert min(sizes)==8
    partition(4,cosets(4),2)
    return len(sizes)


def entropy_ledger(W):
    assert all(w>0 and w&(w-1)==0 for w in W)
    return (sum(W),sum(w*(w.bit_length()-1) for w in W))


def shifted_coset_joint(cells,noise):
    nstates=sum(map(len,cells)); K=len(cells)
    cell={x:i for i,ss in enumerate(cells) for x in ss}
    j=[[noise[(y-cell[x])%K]/nstates for x in range(nstates)] for y in range(K)]
    assert all(sum(row)==F(1,K) for row in j)
    return j


def test_gain_identity():
    rng=Random(7)
    ties=no=positive=0
    # Stable old MAP case and uniform prior cases plus arbitrary finite tables.
    joint=[[[F(70,100),F(3,100),F(1,100)],
            [F(10,100),F(10,100),F(6,100)]],
           [[F(1,4),F(1,4)],[F(1,4),F(1,4)]],
           [[F(3,8),F(1,8)],[F(1,8),F(3,8)]]]
    for _ in range(200):
        numbers=[[rng.randint(0,8) for _ in range(3)] for _ in range(4)]
        t=sum(map(sum,numbers))
        if t:joint.append([[F(x,t) for x in row] for row in numbers])
    for rows in joint:
        prior=[sum(row[x] for row in rows) for x in range(len(rows[0]))]
        p=max(prior)
        old=[x for x,z in enumerate(prior) if z==p]
        ties+=len(old)>1
        stable=[all(row[x]==max(row) for row in rows) for x in old]
        gain=score(rows)-p
        assert gain>=0
        assert (gain==0)==any(stable)==all(stable)
        no+=gain==0
        positive+=gain>0
    assert ties>0 and no>0 and positive>0
    return len(joint)


def main():
    closed_report_tests=0
    for n in range(1,8):
        pair=[{x,x^((1<<n)-1)} for x in range(1<<(n-1))]
        for K in range(1,len(pair)+2):
            partition(n,grouped(pair,K),1)
            closed_report_tests+=1
    pair_report_tests=0
    for n in range(2,9):
        C=cosets(n)
        for K in range(1,len(C)+2):
            partition(n,grouped(C,K),2)
            pair_report_tests+=1
    tight_cells=0
    for n in range(2,10):
        J=xor_subcube_joint(n)
        tight_cells+=balanced(J,n)
        assert len(J)==1<<(n-2)
        assert score(J)==F(1,n+1+(n%2==0))
    covered,duals=check_duals()
    deterministic=deterministic_n4()
    W_A=[8]+[2]*8+[1]*7
    W_B=[4]*5+[1]*11
    assert entropy_ledger(W_A)==entropy_ledger(W_B)==(31,40)
    A,B=[[F(w,31) for w in ws] for ws in (W_A,W_B)]
    M=[(p+F(1,16))/2 for p in A]
    cc=cosets(7)
    V=[]
    for no in (A,B,M):
        assert len(no)==len(cc)==16 and sum(no)==1 and min(no)>0
        joint=shifted_coset_joint(cc,no)
        assert all(x>0 for row in joint for x in row)
        balanced(joint,7)
        V.append(score(joint))
    assert V==[F(1,31),F(1,62),F(159,7936)] and V[2]>V[1]
    stable=test_gain_identity()
    print(f"Exact one-fact-blind alphabet checks: {closed_report_tests}; "
          f"pairwise simplex budget checks: {pair_report_tests}.")
    print(f"Pairwise capped-noise attainments: {tight_cells} exact joint cells across n=2..9.")
    print(f"n=4,K=3: six exact duals, {duals} inequalities, all {covered} triples; "
          f"primal and dual meet 5/32. Deterministic balanced cells: {deterministic}, minimum size 8.")
    print("n=4 pairwise-blind frontier K=1,2,3,>=4: 1/16,1/8,5/32,1/6.")
    print("Same full-support 16-symbol alphabet and exact Shannon ledger: MAP 1/31 versus 1/62.")
    print("Attenuating the first lowers mutual information but leaves MAP 159/7936 > 1/62.")
    print(f"Exact general-prior MAP stability checks: {stable}. No physical, host, or RF results.")


if __name__=="__main__":
    main()
