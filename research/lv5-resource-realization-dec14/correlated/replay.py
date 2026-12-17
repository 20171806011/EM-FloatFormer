"""Independent exact finite checks (Python standard library only)."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random
import json


def kn_bruteforce(vertices, edges, k):
    """Test a graph coloring by backtracking in decreasing degree."""
    V = set(vertices)
    N = {v: set() for v in V}
    for x, y in edges:
        if x in V and y in V:
            N[x].add(y); N[y].add(x)
    order = sorted(V, key=lambda v: (-len(N[v]), v))
    def go(i, c, used):
        if i == len(order):
            return True
        v = order[i]
        unavailable = {c[w] for w in N[v] if w in c}
        for j in range(min(k, used+1)):
            if j not in unavailable:
                c[v] = j
                if go(i+1, c, max(used, j+1)):
                    return True
                del c[v]
        return False
    return go(0, {}, 0)


def max_good(weights, ec, k):
    n = len(weights)
    return max(sum(weights[x] for x in V)
               for b in range(n+1) for V in combinations(range(n), b)
               if kn_bruteforce(V, ec, k))


def edge_oracle(support_demands, n):
    e = set()
    for F, row in support_demands:
        e |= {pair for pair in combinations(sorted(F), 2) if row[pair[0]] != row[pair[1]]}
    return e


def palette(n, p, support_demands):
    """Direct split by common support and task signature. Return ordered sets."""
    root = frozenset(range(n))
    sets = defaultdict(list)
    sets[root]
    for x in root:
        sets[frozenset((x,))]
    for F, row in support_demands:
        if F:
            sets[F].append(row)
    for a, b in combinations(sets, 2):
        assert not (a & b) or a <= b or b <= a
    children = defaultdict(list)
    for a in sets:
        if a != root:
            parent = min((b for b in sets if a < b), key=len)
            children[parent].append(a)
    weight = lambda S: sum(p[x] for x in S)
    def run(F, source):
        split = defaultdict(set)
        for x in source:
            split[tuple(f[x] for f in sets[F])].add(x)
        sig_batches = []
        for facet in split.values():
            if len(F) == 1:
                sig_batches.append(facet)
                continue
            or_branches = [run(g, facet & g) for g in children[F] if facet & g]
            for i in range(max(map(len,or_branches))):
                sig_batches.append(set().union(*(b[i] for b in or_branches if i<len(b))))
        return sorted(sig_batches, key=lambda b:(-weight(b), min(b)))
    return run(root, set(root))


def verify_palette(n, weights, demands, brute=True):
    palettes = palette(n, weights, demands)
    edge = edge_oracle(demands,n)
    expected = []
    assert sorted(x for b in palettes for x in b) == list(range(n))
    rank = {v:j for j,S in enumerate(palettes) for v in S}
    assert all(rank[x]!=rank[y] for x,y in edge)
    for r in range(1,n+1):
        good = set().union(*palettes[:r])
        mass = sum(weights[x] for x in good)
        if brute:
            assert mass == max_good(weights,edge,r)
        coder = lambda x: rank[x] if rank[x]<r else 0
        ds = []
        for F,row in demands:
            table={}
            for x in F & good:
                k=coder(x)
                assert k not in table or table[k]==row[x]
                table[k]=row[x]
            ds.append(table)
        # In each world all allowed read outputs / queries must work.
        full_correct = [x for x in range(n) if all(x not in F or tab.get(coder(x),0)==row[x]
                                                   for (F,row),tab in zip(demands,ds))]
        assert set(full_correct) >= good
        if brute:
            assert sum(weights[x] for x in full_correct)==mass
        expected.append(mass)
    return expected


def random_laminar():
    rng=Random(2026121419)
    cases=audits=0
    for n in range(2,9):
        for rep in range(12):
            A=frozenset(range(n))
            def split(X):
                if len(X)==1:
                    return [X]
                z=sorted(X); rng.shuffle(z)
                k=rng.randrange(1,len(z))
                return [X]+split(frozenset(z[:k]))+split(frozenset(z[k:]))
            F=split(A)
            demands=[(a, tuple(rng.randrange(1+(i//2)%3) for x in A)) for i,a in enumerate(F)]
            # An outer and inner support can coexist for the same query:
            # all allowed outcomes are checked, not just one sample.
            for u in range(3):
                mask=rng.sample(F, min(len(F),3))
                row=tuple(rng.randrange(3) for x in A)
                demands += [(g,row) for g in mask]
            weights=[rng.randrange(1,12) for _ in A]
            verify_palette(n,weights,demands)
            cases+=1; audits+=n
    return dict(support_families=cases, cap_comparisons=audits)


def subgroups(group, mul, one):
    H=[]
    for m in range(1,len(group)+1):
        if len(group)%m:
            continue
        for sub in combinations(group,m):
            s=frozenset(sub)
            if one in s and all(mul(a,b) in s for a,b in product(s,repeat=2)):
                H.append(s)
    return H


def verify_group(group,mul, Ks, Bs, brute):
    n=len(group)
    number={g:i for i,g in enumerate(group)}
    def cos(g,H):
        return min(number[mul(g,h)] for h in H)
    counts=[]
    pre=frozenset(group)
    reads=[]; tasks=[]
    for K,B in zip(Ks,Bs):
        H=pre & K
        den=len(H&B)
        assert len(H)%den==0 and den>0
        counts.append(len(H)//den)
        pre &= B
        reads.append([cos(g,K) for g in group])
        tasks.append([cos(g,B) for g in group])
    cap=1
    for z in counts: cap*=z
    assert n%cap==0
    F=[(frozenset(x for x in range(n) if reads[i][x]==o), tuple(tasks[i]))
       for i in range(len(Ks)) for o in set(reads[i])]
    p=verify_palette(n,[1]*n,F,brute)
    assert p==[min(n,r*(n//cap)) for r in range(1,n+1)]
    # Use only the joint observed cell plus earlier decoded answers.
    # Model a late request directly at stage i: do not consume earlier reads.
    data=[]
    for i in range(len(Ks)):
        f=defaultdict(set)
        for x in range(n):
            key=tuple(reads[j][x] for j in range(i+1))+tuple(tasks[j][x] for j in range(i))
            f[key].add(tasks[i][x])
        data.append({a:sorted(b) for a,b in f.items()})
        assert {len(x) for x in data[i].values()}=={counts[i]}
    seen=set()
    for x in range(n):
        code=tuple(data[i][tuple(reads[j][x] for j in range(i+1))+
                           tuple(tasks[j][x] for j in range(i))].index(tasks[i][x])
                   for i in range(len(Ks)))
        seen.add(code)
        for i in range(len(Ks)):
            local=[None]*(i+1)
            for j in range(i+1):
                lookup={reads[i][y]:reads[j][y] for y in range(n)}
                assert all(lookup[reads[i][y]]==reads[j][y] for y in range(n))
                local[j]=lookup[reads[i][x]]
            outputs=[]
            for j in range(i+1):
                outputs.append(data[j][tuple(local[:j+1])+tuple(outputs)][code[j]])
            assert outputs==[tasks[j][x] for j in range(i+1)]
    assert len(seen)==cap
    return cap


def groups():
    S=list(permutations(range(3)))
    def opp(a,b): return tuple(a[b[i]] for i in range(3))
    H=subgroups(S,opp,(0,1,2))
    checked=0; hist=Counter()
    for k,l,a,b in product(H,repeat=4):
        if l<=k:
            ans=verify_group(S,opp,(k,l),(a,b),True)
            hist[ans]+=1; checked+=1
    B1=frozenset(((0,1,2),(1,0,2)))
    B2=frozenset(((0,1,2),(0,2,1)))
    B3=frozenset(((0,1,2),(2,1,0)))
    assert verify_group(S,opp,(frozenset(S),B1),(B1,B2),True)==6
    assert verify_group(S,opp,(frozenset(S),B3),(B1,B2),True)==3
    G=list(product(range(4),range(2)))
    def md(a,b): return ((a[0]+(-1)**a[1]*b[0])%4, (a[1]+b[1])%2)
    D=subgroups(G,md,(0,0)); rng=Random(4569)
    for i in range(48):
        K=(rng.choice(D),)
        K+=(rng.choice([g for g in D if g<=K[0]]),)
        K+=(rng.choice([g for g in D if g<=K[1]]),)
        verify_group(G,md,K,tuple(rng.choice(D) for j in K),True)
    return dict(exhaustive_S3_flags=checked, S3_capacity_hist=dict(sorted(hist.items())),
                D8_flags=48, nonnormal_pair=[6,3])


def components(n,E):
    P=list(range(n))
    for x,y in E:
        a=P[x]; b=P[y]
        if a!=b:
            P=[a if z==b else z for z in P]
    return P


def graphic():
    rng=Random(241)
    n=4
    E=list(combinations(range(n),2))
    cases=checks=0
    for q in (2,3):
        X=list(product(range(q),repeat=n-1))
        X=[(0,)+x for x in X]
        for _ in range(110):
            supp=rng.sample(E,len(E))
            levels=sorted(rng.randrange(len(E)+1) for _ in range(3))
            R=[supp[:k] for k in levels]
            A=[rng.sample(E,rng.randrange(1,5)) for i in levels]
            def evals(x,es):
                return tuple((x[v]-x[u])%q for u,v in es)
            stored=[]; old=[]; gain=[]
            for r,a in zip(R,A):
                seen=r+old
                pre=components(n,seen)
                useful=[]
                for u,v in a:
                    if pre[u]!=pre[v]:
                        useful.append((u,v))
                        pre=components(n,seen+useful)
                assert len(useful)==len(set(components(n,seen)))-len(set(components(n,seen+a)))
                stored+=useful; old+=a; gain.append(len(useful))
            cap=q**sum(gain)
            assert len({evals(x,stored) for x in X})==cap
            demand=[]
            for r,a in zip(R,A):
                screen={}
                for idx,x in enumerate(X):
                    k=evals(x,stored),evals(x,r)
                    v=evals(x,a)
                    assert screen.get(k,v)==v
                    screen[k]=v
                    checks+=1
                buckets=defaultdict(set)
                for idx,x in enumerate(X):
                    buckets[evals(x,r)].add(idx)
                tar=[evals(x,a) for x in X]
                demand.extend((frozenset(t),tar) for t in buckets.values())
            p=palette(len(X), [1]*len(X), demand)
            assert len(p)==cap and {len(S) for S in p}=={len(X)//cap}
            cases+=1
    return dict(cases=cases, decodings=checks)


def graphs():
    r=3; N=2*r
    A=[(i,r+j) for i in range(r) for j in range(r) if i!=j]
    B=[e for base in (0,r) for e in combinations(range(base,base+r),2)]
    m=len(A)
    assert m==len(B)
    def rows(E):
        return [tuple((2*(N if v in S else v)+p[e]) for e,S in enumerate(E))+
                tuple(p[e]^(v==S[1]) for e,S in enumerate(E))
                for v in range(N) for p in product(range(2),repeat=m)]
    u,v=rows(A),rows(B)
    def signature(rows, mask):
        c=Counter(tuple(row[i] for i in mask) for row in rows)
        return Counter(c.values())
    comparisons=0
    for rmask in range(2*m+1):
        for mask in combinations(range(2*m),rmask):
            assert signature(u,mask)==signature(v,mask)
            I=set(j for j in mask if j<m)
            J=set(j-m for j in mask if j>=m)
            if not I:
                expected=Counter({N*2**(m-len(J)):2**len(J)})
            elif len(I)>1 or I<=J:
                expected=Counter({2**(m-len(I|J)):N*2**len(I|J)})
            else:
                mult=2**len(I|J)
                expected=Counter({2**m//mult:(N-2)*mult,2*(2**m//mult):mult})
            assert signature(u,mask)==expected
            comparisons+=1
    pA=[max_good([1]*N,A,k) for k in range(1,r+1)]
    pB=[max_good([1]*N,B,k) for k in range(1,r+1)]
    assert pA==[3,6,6] and pB==[2,4,6]
    return dict(subset_atom_histograms=comparisons, vertices=N, edges=m,
                crown_good_counts=pA, clique_good_counts=pB,
                crown_labels=2, clique_labels=3,
                same_inventory_uses_r="all integers r>=3 (written proof)")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    print(json.dumps(dict(laminar=random_laminar(),finite_group=groups(),
                          graphic=graphic(),equal_inventory=graphs()),
                     indent=2,sort_keys=True))
