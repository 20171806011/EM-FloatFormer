"""Exact synthetic finite certificates. No fitted host, data, or external files."""
from functools import cache
from itertools import combinations, product
from fractions import Fraction as F
import json


def parity(x):
    return x.bit_count() & 1


def span(B):
    old=[0]
    for t in B:
        old += [v^t for v in old]
    return old


def rank(rows):
    piv={}
    for a in rows:
        while a:
            i=a.bit_length()-1
            if i not in piv:
                piv[i]=a
                break
            a ^= piv[i]
    return len(piv)


def subspaces(n):
    """All row-echelon subspaces, once; pivots are leftmost low-index bits."""
    for k in range(n+1):
        for piv in combinations(range(n),k):
            free=[(i,j) for i,pi in enumerate(piv) for j in range(pi+1,n) if j not in piv]
            for b in range(1<<len(free)):
                rows=[1<<j for j in piv]
                while b:
                    i,j=free[(b&-b).bit_length()-1]
                    rows[i]|=1<<j
                    b&=b-1
                yield k,tuple(rows)


def quadratic(edges,x,linear=0):
    v=parity(x&linear)
    for i,j in edges:
        v^=((x>>i)&(x>>j)&1)
    return v


def polar(edges,x,y):
    return quadratic(edges,x^y)^quadratic(edges,x)^quadratic(edges,y)


def mask_for(n,q):
    return sum(q(x)<<x for x in range(1<<n))


def corr_bound(t,k,adaptive=True):
    if k==0:
        return F(0)
    return F(1,2**max(0,t-((k-1) if adaptive else (k-1)//2)))


def one_score(t,which):
    n=1+2*t
    edges=tuple((1+i,1+t+i) for i in range(t))
    target=lambda x: (x&1)^quadratic(edges,x)
    signs=[1-2*target(v) for v in range(1<<n)]
    maxcorr=[0]*(n+1)
    tested=0
    for j,base in subspaces(n):
        out=[0]*(1<<j)
        for x,s in enumerate(signs):
            c=sum(parity(v&x)<<i for i,v in enumerate(base))
            out[c]+=s
        maxcorr[j]=max(maxcorr[j],sum(map(abs,out)))
        tested+=1
    for k,c in enumerate(maxcorr):
        assert F(c,1<<n)==corr_bound(t,k,False)
    # Explicit readouts, not optimal search code. k=0 means constant answer.
    tested_arms=0
    for k in range(n+1):
        ff={False:0,True:0}
        for x in range(1<<n):
            for adaptive in [False,True]:
                j=min(t,max(k-1,0) if adaptive else max((k-1)//2,0))
                if not k:
                    answer=0
                elif adaptive:
                    # Probe x-values, then one parity row depending on the answers.
                    a=1
                    for i in range(j):
                        a ^= parity(x&(1<<(1+i))) << (1+t+i)
                    answer=parity(x&a)
                else:
                    answer=(x&1)^quadratic(edges[:j],x)
                ff[adaptive]+=1-2*(answer^target(x))
                tested_arms+=1
        for adaptive,v in ff.items():
            assert F(v,1<<n)==corr_bound(t,k,adaptive)
    return dict(name=which,half_rank=t,codim=n,
                subspaces=tested,explicit_controller_vectors=tested_arms,
                nonadaptive_corr=[str(F(c,1<<n)) for c in maxcorr],
                adaptive_corr=[str(corr_bound(t,k)) for k in range(n+1)])


def inputs_split(n):
    universe=(1<<(1<<n))-1
    masks=[mask_for(n,lambda x: parity(x&a)) for a in range(1,1<<n)]
    return universe,masks


def best_state_trees(t):
    n=2*t+1
    U,splits=inputs_split(n)
    edges=tuple((1+i,1+t+i) for i in range(t))
    truth=mask_for(n,lambda z:(z&1)^quadratic(edges,z))
    @cache
    def best(mask,k):
        if k==0:
            return abs(mask.bit_count()-2*(mask&truth).bit_count())
        score=best(mask,0)
        for q in splits:
            a=mask&q
            b=mask^a
            if a and b:
                score=max(score,best(a,k-1)+best(b,k-1))
        return score
    table=[best(U,k) for k in range(t+2)]
    assert all(F(a,1<<n)==corr_bound(t,k) for k,a in enumerate(table))
    return dict(n=n,states=best.cache_info().currsize,achieved=[str(F(a,1<<n)) for a in table])


def common_space(d,polys):
    records=0
    bmax=[]
    for j,B in subspaces(d):
        records+=1
        if j>len(bmax) and all(not polar(edges,a,b)
             for a,b in combinations(B,2) for edges,l in polys):
            bmax=B
    return bmax,records


def eliminate(rows, rhs, d):
    piv={}
    for a,e in zip(rows,rhs):
        while a:
            j=(a&-a).bit_length()-1
            if j not in piv:
                piv[j]=(a,e)
                break
            b,z=piv[j]
            a,e=a^b,e^z
        if not a and e:
            raise ValueError('infeasible')
    def instantiate(free):
        out=free
        for j,(a,e) in sorted(piv.items(),reverse=True):
            if parity(out&a)!=e:
                out|=1<<j
        return out
    return instantiate(0),[instantiate(1<<j)^instantiate(0) for j in range(d) if j not in piv]


def masks_for(B,d):
    return eliminate(B,[0]*len(B),d)[1]

def degree(edges,d):
    return [sum(i in uv for uv in edges) for i in range(d)]


def mincover(d,edges):
    for k in range(d+1):
        for C in combinations(range(d),k):
            if all(a in C or b in C for a,b in edges):
                return C
    raise AssertionError()


def graph_relations(d):
    polys=list(combinations(range(d),2))
    spaces=[(j,B) for j,B in subspaces(d)]
    forbidden=[]
    for j,B in spaces:
        mask=sum(1<<i for i,edge in enumerate(polys)
                 if any(polar([edge],a,b) for a,b in combinations(B,2)))
        forbidden.append((j,mask))
    count=0
    for mask in range(1<<len(polys)):
        Es=[e for i,e in enumerate(polys) if (mask>>i)&1]
        vis=max(j for j,bad in forbidden if (mask&bad)==0)
        assert vis==d-len(mincover(d,Es))
        n=len(Es)
        rad=sum(not k for k in degree(Es,d))
        assert rad<=vis
        count+=1
    return dict(d=d,graphs=count,spaces=len(spaces))


def affected(polys,w,v):
    return tuple(quadratic(E,w,l)^quadratic(E,w^v,l) for E,l in polys)


def test_shared(d,polys):
    m=len(polys)
    n=d+m
    Z=range(1<<n)
    V,SN=common_space(d,polys)
    vi=span(V)
    T=m+d-len(V)
    M=masks_for(V,d)
    q=lambda w: sum(quadratic(e,w,l)<<i for i,(e,l) in enumerate(polys))
    f=lambda x:(x&((1<<m)-1))^q(x>>m)
    rad=[u for u in range(1<<d) if all(not any(affected(polys,x,u)[i]^affected(polys,0,u)[i]
                     for x in range(1<<d)) for i in range(m))]
    K=[(v<<m)^q(v) for v in rad]
    assert set(K)=={k for k in Z if all(f(x)==f(x^k) for x in Z)}
    assert len(rad) in [2**i for i in range(d+1)]
    r=n-(len(rad).bit_length()-1)
    wmask=lambda x:[parity(x&z) for z in M]
    rows=0
    for x in Z:
        w=x>>m
        a=eliminate(M,wmask(w),d)[0]
        u=w^a
        assert u in vi
        assert all(q(a)^q(a^t)^q(a^u)^q(a^t^u)==0 for t in V)
        f0=0
        for j,(e,l) in enumerate(polys):
            # q(a+u) xor q(a) is affine-linear on the known direction space.
            # Specify its value on the public basis and extend linearly.
            want=[quadratic(e,a,l)^quadratic(e,a^v,l) for v in V]
            c=eliminate(V,want,d)[0]
            f0|=(parity(x&((c<<m)|(1<<j)))^parity(c&a)^quadratic(e,a,l))<<j
        assert f0==f(x)
        rows+=1
    # Independent exact decision-tree DP for small joint systems, not a scaling solver.
    states=None; below_joint=None
    if n<=6:
        full,heads=inputs_split(n)
        truths=[mask_for(n,lambda x:(f(x)>>j)&1) for j in range(m)]
        @cache
        def solve(mask,k):
            if all(mask&y in [0,mask] for y in truths):
                return True
            if k==0:
                return False
            return any(mask&y and mask&y!=mask and solve(mask&y,k-1) and solve(mask^ (mask&y),k-1)
                       for y in heads)
        assert not solve(full,T-1) and solve(full,T)
        states=solve.cache_info().currsize
        colors=[mask_for(n,lambda x:f(x)==b) for b in range(1<<m)]
        @cache
        def joint(mask,k):
            now=max((mask & c).bit_count() for c in colors)
            if k==0 or now==mask.bit_count():
                return now
            return max([now]+[joint(mask&y,k-1)+joint(mask^(mask&y),k-1)
                              for y in heads if mask&y and mask&y!=mask])
        below_joint=F(joint(full,T-1),1<<n)
        assert below_joint <= F(3,4)
        if all(len(p)==1 for p,l in polys) and len({v for p,l in polys for edge in p for v in edge})==2*m:
            assert below_joint == F(3,4)
    return dict(m=m,d=d,shared_prequery_adaptive=T,shared_nonadaptive=r,
                max_common_isotropic=len(V),tested_spaces=SN,tested_compiler_inputs=rows,
                exact_depth_checker_states=states,
                best_joint_below_exact=None if below_joint is None else str(below_joint))


def translations():
    d=2;m=2;n=4
    # q0=x*y and q1=x*y xor x. Pure b shifts are spectator actions.
    S=range(1<<n)
    f=lambda z: (z&3) ^ ((quadratic([(0,1)],z>>m)<<1) ^ quadratic([(0,1)],z>>m,1))
    min_excess=F(1)
    for k,B in subspaces(n):
        if k>=4:
            continue
        table={}
        for x in S:
            s=tuple(parity(x&b) for b in B)
            table.setdefault(s,[]).append(f(x))
        er=[]
        for j in range(m):
            er.append(F(sum(min(sum((f>>j)&1 for f in y),sum(1-((f>>j)&1) for f in y))
                            for y in table.values()),1<<n))
        assert max(er)>=F(1,4)
        min_excess=min(min_excess,max(er))
    assert min_excess==F(1,4)
    return dict(n=n,noisy_role_floor='1/8',min_deficient_clean_gap=str(min_excess),
                noisy_gap=str(F(3,4)*min_excess))


def fair_sharp_near_gate():
    # Two disjoint edge roles: exact shared adaptive budget is 4 bits.
    # A 3-bit branch reads both private role bits and chooses which one to
    # correct, uniformly independently of cache. Compare all 64 inputs.
    j0=j1=0
    for z in range(64):
        b=z&3; w=z>>2
        truth=b^(quadratic([(0,1)],w)|(quadratic([(2,3)],w)<<1))
        for key in [0,1]:
            u=key*2; v=u+1
            a=parity(z&(1<<(2+u)))
            got=parity(z&((1<<key)^(a<<(2+v))))
            guess=((b& (3^(1<<key))) | (got<<key))
            j0+=int((guess^truth)&1!=0)
            j1+=int((guess^truth)&2!=0)
    cleans=[F(j,128) for j in (j0,j1)]
    assert cleans==[F(1,8),F(1,8)]
    return dict(m=2, exact_q=4, tested_q=3, randomized_clean_excess=list(map(str,cleans)),
                noisy_risk=str(F(1,8)+F(3,4)*cleans[0]),
                noisy_joint=str(F(3,4)*F(7,8)**2 + F(1,4)*F(1,8)*F(7,8)))

def main():
    assert __debug__
    examples=[
        ('path3',3,[([(0,1)],0), ([(1,2)],0)]),
        ('matching4',4,[([(0,1)],0), ([(2,3)],0)]),
        ('triangle3',3,[([(0,1)],0), ([(1,2)],0), ([(0,2)],0)]),
        ('common_radical_affine_lift',3,[([(0,1)],4), ([(0,1)],1)]),
        ('path6',6,[([(i,i+1)],0) for i in range(5)]),
        ('star6',6,[([(0,i)],0) for i in range(1,6)]),
    ]
    out=dict(scalar=[one_score(t,'full support') for t in range(4)],
             adaptive_DP=[best_state_trees(t) for t in range(3)],
             graph_identity=[graph_relations(d) for d in range(1,6)],
             joint=[dict(name=n,**test_shared(d,polys)) for n,d,polys in examples],
             robust_gap=translations(), sharp_shared_gap=fair_sharp_near_gate())
    a,b=out['joint'][-2:]
    assert a['shared_nonadaptive']==b['shared_nonadaptive']==11
    assert (a['shared_prequery_adaptive'],b['shared_prequery_adaptive'])==(8,6)
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=='__main__':
    main()

