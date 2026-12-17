"""Exact rational checks: geometric subset, matched mute, and phase ledger."""
from fractions import Fraction as F
from itertools import product
from random import Random


def vadd(a,b):
    return a[0]+b[0],a[1]+b[1]


def vsub(a,b):
    return a[0]-b[0],a[1]-b[1]


def scale(a,k):
    return a[0]*k,a[1]*k


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]


def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]


def norm2(a):
    return dot(a,a)


ZERO=(F(0),F(0))


def orth(z):
    return -z[1],z[0]


def chart(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def phase_grid(m):
    base=[chart(F(j,m)) for j in range(m)]
    out=list(base)
    for _ in range(3):
        base=list(map(orth,base))
        out.extend(base)
    return out


def pts_hull(ps):
    points=sorted(set(ps))
    if len(points)<=1:
        return points
    def section(vertices):
        h=[]
        for p in vertices:
            while len(h)>=2 and cross(vsub(h[-1],h[-2]),vsub(p,h[-1]))<=0:
                h.pop()
            h.append(p)
        return h[:-1]
    return section(points)+section(reversed(points))


def seg_dist2(x,a,b):
    v=vsub(b,a); l=norm2(v)
    assert l>0
    c=min(1,max(0,dot(vsub(x,a),v)/l))
    return norm2(vsub(x,vadd(a,scale(v,c))))


def hull_dist2(x,H):
    if len(H)==1:
        return norm2(vsub(x,H[0]))
    edges=list(zip(H,H[1:]+H[:1]))
    if len(H)>=3 and all(cross(vsub(b,a),vsub(x,a))>=0 for a,b in edges):
        return F(0)
    return min(seg_dist2(x,a,b) for a,b in edges)


def delta_subset(X,d):
    # Small exact oracle: prune actual hull vertices and independently
    # check Euclidean error. Not a runtime implementation of the arc bound.
    coords={z:j for j,z in reversed(list(X.items()))}
    selected=[coords[z] for z in pts_hull(list(X.values())+[ZERO]) if z!=ZERO]
    for j in list(selected):
        trial=[k for k in selected if k!=j]
        H=pts_hull([X[k] for k in trial]+[ZERO])
        if all(hull_dist2(z,H)<=d*d for z in X.values()):
            selected=trial
    return {k:X[k] for k in selected}


def support(X,u,omit=None):
    return max([F(0)]+[dot(z,u) for j,z in X.items() if j!=omit])


def best_id(X,u):
    vals=[(dot(z,u),j) for j,z in X.items() if dot(z,u)>0]
    return max(vals)[1] if vals else None


def cert(K,u,gamma):
    j=best_id(K,u)
    if j is not None and support(K,u)-support(K,u,j)>gamma/2:
        return j
    return None


def rq(x,d):
    return ((x/d+F(1,2))//1)*d


def two_layer_check():
    rng=Random(13123)
    ntest=0; isolated=0; below=0
    gamma=F(1,5); d=gamma/16
    U=phase_grid(12)
    cases=[{0:(F(-1),F(0)),1:(F(-1,2),F(-1,10))},
           {0:(F(1),F(0)),1:(F(1),F(0)),2:(F(1,2),F(1,8))}]
    for k in range(14):
        X={i: (F(i,37),F(j,37))
           for i,j in [(rng.randint(-20,20),rng.randint(-20,20)) for _ in range(29)]}
        cases.append({i:z for i,z in enumerate(X.values())})
    for X in cases:
        A=delta_subset(X,d)
        T={j:z for j,z in X.items() if j not in A}
        B=delta_subset(T,d)
        K=A|B
        Q={j:(rq(z[0],d),rq(z[1],d)) for j,z in K.items()}
        for u in U:
            assert norm2(u)==1
            h=support(X,u)
            assert h-d<=support(K,u)<=h
            assert abs(support(Q,u)-h)<=2*d
            exact_id=best_id(X,u)
            predicted=cert(Q,u,gamma)
            if predicted is not None:
                assert h-support(X,u,predicted)>gamma/4
                isolated+=1
            if exact_id is not None and h-support(X,u,exact_id)>=gamma:
                assert predicted==exact_id
            if all(h-support(X,u,j)<=gamma/4 for j in X):
                assert predicted is None
                below+=1
            for j in X:
                g=support(X,u,j)
                assert g-d<=support(K,u,j)<=g
                assert abs(support(Q,u,j)-g)<=2*d
                ntest+=1
    assert below and isolated
    print(f"two-layer support/mute: {len(cases)} parent shapes, {ntest} exact named exclusions, {isolated} certificates and {below} below-gate controls")


def short_table(X,U,T,d):
    idx={i%len(U) for i in range(-T,T+1)}
    ans={}
    for i in idx:
        u=U[i]; j=best_id(X,u)
        ans[i]=(rq(support(X,u),d),rq(support(X,u,j),d),j)
    assert len(ans)<=2*T+1
    return ans


def horizons():
    n_pair=0; bit_cases=0; tests=0; old_audits=0
    for m in range(2,11):
        U=phase_grid(m); K=len(U); g=F(1,16*m*m)
        for i,j in product(range(K),repeat=2):
            if i!=j:
                assert 1-dot(U[i],U[j])>=8*g
                n_pair+=1
        base={j:U[j] for j in range(K)} | {j:ZERO for j in range(K,K+8)}
        # Keep every top-one original ID fixed, hide one near-vs-far competitor.
        for mask in product([0,1],repeat=min(6,K)):
            trial=base.copy()
            for j,b in enumerate(mask):
                trial[K+j]=scale(U[j],1-(2*g if b else g/8))
            for i,u in enumerate(U):
                assert support(trial,u)==1 and best_id(trial,u)==i
                if i<len(mask):
                    assert (1-support(trial,u,i)>=g)==bool(mask[i])
                    bit_cases+=1
                tests+=1
        # Same numeric first/historical facts; future physical IDs differ.
        swap=base.copy(); swap[1],swap[2]=swap[2],swap[1]
        assert best_id(base,U[0])==best_id(swap,U[0])
        assert all(support(base,U[0],j)==support(swap,U[0],j) for j in base)
        path=[0,1,0,K-1,0,1,2,1,0]
        TB=short_table(base,U,len(path)-1,g/16)
        TS=short_table(swap,U,len(path)-1,g/16)
        # Backtrack on the independently recorded historic phase indices,
        # rather than projecting every audit at the final reference.
        for i in reversed(range(len(path))):
            r=path[i]; u=U[r]
            assert support(base,u)==support(swap,u)
            assert (best_id(base,u)!=best_id(swap,u))==(r in (1,2))
            for X,Q in [(base,TB),(swap,TS)]:
                v,r2,j=Q[r]
                assert j==best_id(X,u)
                assert abs(v-support(X,u))<=g/16
                assert abs(r2-support(X,u,j))<=g/16
                old_audits+=1
        # For deletion of one group the accidentally changed other result
        # is rejected by equality of its independent ledger index.
        old0=old1=0
        for group,step in [(0,1),(0,-1),(1,-1),(0,-1),(0,1),(1,1)]:
            new0=(old0+step)%K if group==0 else old0
            new1=(old1+step)%K if group==1 else old1
            for X,o,n in [(base,old0,new0),(swap,old1,new1)]:
                assert support(X,U[o])==support(X,U[n])==1
            assert (new1==old1 if group==0 else new0==old0)
            old0,old1=new0,new1
    print(f"short history/backtracking: {old_audits} old-ID audits from an immutable table")
    print(f"rational phase lattice: {n_pair} separation controls; {bit_cases} near-inward/far-inward masked effects; {tests} unchanged top-one checks")
    print("no captures, models, physical paths or energy measurements")


if __name__=="__main__":
    two_layer_check()
    horizons()
