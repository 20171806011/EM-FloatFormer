"""Exact ambiguity planner for a finite family of exchangeable two-call laws.

No fitted quantities. JSON uses integer or quoted rational inputs exclusively.
All cost and optimality certificates are checked with fractions before export.
See PROOF.md for the finite-dimensional reduction and the two curved families.
"""
from fractions import Fraction as F
import json
import sys

if not __debug__:
    raise SystemExit("Do not disable assertions")

ZERO,ONE,HALF = F(),F(1),F(1,2)
ORDER = "d p l r hE hC hF x t y z w uE uC uF".split()
DUAL = "root l r hE hC hF x+ t+ y+ z+ w+ uE+ uC+ uF+ expected_cost".split()


def qnum(x):
    if type(x) not in (int,str):
        raise ValueError("Use integers or quoted rationals; floats and booleans are not accepted")
    return F(x)


def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),ZERO)


def simplex(A,b,obj):
    """Max objective with A x <= b, x>=0, b>=0. Bland's rule, rational tableau."""
    m,n = len(b),len(obj)
    assert len(A)==m and all(len(row)==n for row in A) and min(b)>=0
    rows = [list(row)+[F(i==j) for j in range(m)]+[rhs] for i,(row,rhs) in enumerate(zip(A,b))]
    cost = [-c for c in obj]+[ZERO]*(m+1)
    basis = list(range(n,n+m))
    iters = 0
    while True:
        j = next((k for k in range(n+m) if cost[k]<0),None)
        if j is None:
            break
        choices = [(r[-1]/r[j],basis[i],i) for i,r in enumerate(rows) if r[j]>0]
        if not choices:
            raise ArithmeticError("Unexpected unbounded LP")
        _,_,i = min(choices)
        pivot = [v/rows[i][j] for v in rows[i]]
        def eliminate(r):
            return [v-r[j]*p for v,p in zip(r,pivot)] if r[j] else r
        cost = eliminate(cost)
        rows = [eliminate(r) if k!=i else pivot for k,r in enumerate(rows)]
        basis[i]=j
        iters+=1
    x = [ZERO]*n
    for k,r in zip(basis,rows):
        if k<n:
            x[k]=r[-1]
    y = cost[n:n+m]
    # Verify from the original LP, independently of the pivot path.
    assert min(x)>=0 and all(dot(r,x)<=t for r,t in zip(A,b))
    assert min(y)>=0 and all(dot(col,y)>=v for col,v in zip(zip(*A),obj))
    assert dot(b,y)==dot(obj,x)==cost[-1]
    return x,y,iters


def unpack(q):
    ee,ec,ef,cc,cf,ff=q
    e,k,f=ee+ec+ef,ec+cc+cf,ef+cf+ff
    if min(q)<0 or e+k+f!=1 or not 0<e<1 or f>k:
        raise ValueError("Require nonnegative normalized upper triangle, 0<dropout<1 and clean >= flip")
    return e,k,f,(k-f)/2,(ec-ef)/2,(cc-cf)/2,ff-cf


def signed(b):
    """Nonnegative keep mass -> signed orientation mass in each slot."""
    d,p,l,r,e,c,f=b[:7]
    scales = (l,d-r,r,r,r,e,c,f)
    return list(b[:7])+[2*m-s for m,s in zip(b[7:15],scales,strict=True)]


def lhs(v,laws):
    d,p,l,r,hE,hC,hF,x,t,y,z,w,uE,uC,uF=signed(v)
    a=list(v[7:15])
    m=[l,d-r,r,r,r,hE,hC,hF]
    e,k,f=unpack(laws[0])[:3]
    cost=d+p+e*(l+hE)+(k+f)*r+k*hC+f*hF
    cols=[d+p,l-d,r-d,hE-p,hC-p,hF-p]+[i-j for i,j in zip(a,m)]+[cost]
    for q in laws:
        _,_,_,g,A,G,B=unpack(q)
        cols.append(v[15]-(g*t+A*(x+y+uE)+G*(z+uC)-B*(w+uF)/2))
    return cols


def simulate(q,b,truth):
    """Reconstruct the actual signed-flow realization on both possible inputs."""
    ee,ec,ef,cc,cf,ff=q
    mat=((ee,ec,ef),(ec,cc,cf),(ef,cf,ff))
    d,p,l,r,hE,hC,hF,x,t,y,z,w,uE,uC,uF=b
    assert 0<=l<=d and 0<=r<=d and 0<=min(hE,hC,hF)<=max(hE,hC,hF)<=p and d+p<=1
    assert all(abs(k)<=m for k,m in zip(b[7:],(l,d-r,r,r,r,hE,hC,hF),strict=True))
    paid=reward=ZERO
    def show(i):
        return None if i==0 else truth^(i-1)
    def score(disp,vote):
        if disp is None:
            return ZERO
        # vote is the total probability of keeping minus that of inverting.
        return (vote if disp==truth else -vote)/2
    for i,row in enumerate(mat):
        for j,mass in enumerate(row):
            paid+=mass*(d+p)
            if show(i) is None:
                paid+=mass*l
                reward+=mass*score(show(j),x)
            else:
                paid+=mass*r
                reward+=mass*score(show(i),t+(y,z,w)[j])
            paid+=mass*(hE,hC,hF)[i]
            reward+=mass*score(show(j),(uE,uC,uF)[i])
    g,A,G,B=unpack(q)[3:]
    assert reward==g*t+A*(x+y+uE)+G*(z+uC)-B*(w+uF)/2
    return paid,reward


def vertices(laws,cap):
    if not laws:
        raise ValueError("An empty ambiguity set is not a sensor model")
    if len({unpack(q)[:3] for q in laws})!=1:
        raise ValueError("All vertices of a task must share the same marginals")
    if cap<0:
        raise ValueError("Negative allowance")
    # 15 nonnegative variables plus the minimum advantage v>=0.
    A=list(zip(*(lhs([F(i==j) for i in range(16)],laws) for j in range(16))))
    b=[ONE]+[ZERO]*13+[cap]+[ZERO]*len(laws)
    x,dual,iters=simplex(A,b,[ZERO]*15+[ONE])
    policy=signed(x)
    scores=[]
    for q in laws:
        out=simulate(q,policy,0)
        assert out==simulate(q,policy,1)
        cost,reward=out
        assert cost<=cap
        scores.append(reward)
    assert min(scores)==x[-1] and sum(dual[15:])==1
    return {"unresolved_error":HALF-x[-1],"expected_calls":cost,"flow":dict(zip(ORDER,policy)),
        "per_vertex_error":[HALF-z for z in scores],"dual":dict(zip(DUAL,dual[:15])),
        "vertex_weights":dual[15:],"pivots":iters}


def path_kernel(path,t):
    if path not in ("rising","falling") or not ZERO<=t<=ONE:
        raise ValueError("Unknown path or parameter outside [0,1]")
    r,s=(1+t)/4,((1+2*t) if path=="rising" else (3-2*t))/4
    v=F(3,16)*(1-r)
    l=(F(3,4)-v)*F(7,64)*(1-s)
    return F(1,4)-v,7*v/8,v/8,F(21,32)-7*v/8-l,l,F(3,32)-v/8-l


def path(path,cap):
    if not ONE<=cap<=2:
        raise ValueError("Built-in curved models require allowance in [1,2]")
    u=min(ONE,4*(cap-1))
    T=(4*(cap-1)-u)/3
    if path=="rising":
        pilot=min(T,F(48,187))
        z=ONE if pilot<=F(48,205) else (144-531*pilot)/(84*pilot)
    elif path=="falling":
        pilot,z=ZERO,ONE
    else:
        raise ValueError("No such curved model")
    q=path_kernel(path,z)
    policy=[ONE,ZERO,u,pilot,ZERO,ZERO,ZERO,u,1-pilot,pilot,pilot,-pilot,ZERO,ZERO,ZERO]
    cost,reward=simulate(q,policy,0)
    assert (cost,reward)==simulate(q,policy,1) and cost<=cap
    # Global lower bound on error from a single admissible law via independent LP.
    support=vertices([q],cap)
    assert HALF-reward==support["unresolved_error"]
    # Quadratic A(t)u+B(t)d, multiplied by 8192, and its exact minimum.
    p0,p1,p2=432*u-195*pilot,-144*u+531*pilot,42*pilot
    # In the falling path d=0 so the same polynomial applies.
    assert p2>=0 and ((z==1 and p1+2*p2<=0) or p1+2*p2*z==0)
    assert F(9,32)+(p0+p1*z+p2*z*z)/8192==reward
    return {"unresolved_error":HALF-reward,"expected_calls":cost,"flow":dict(zip(ORDER,policy)),
        "path":path,"least_favorable_parameter":z,"support_kernel":q,
        "support_dual":support["dual"],"support_weight":support["vertex_weights"],
        "polynomial_times_8192":[p0,p1,p2]}


def plan(data):
    jobs=data["tasks"]
    if not jobs:
        raise ValueError("At least one task is required")
    H=data["profiles"]
    if not H or any(type(h) is not str or set(h)-{"0","1"} or len(h)!=len(jobs) for h in H):
        raise ValueError("Use one nonempty list of binary task-answer profiles")
    hard=[]
    decisions=[]
    for idx,j in enumerate(jobs):
        cap,eps=qnum(j["cap"]),qnum(j["epsilon"])
        if not ZERO<=eps<=ONE or ("path" in j)==("vertices" in j):
            raise ValueError("Require error in [0,1] and exactly one of path, vertices")
        if "path" in j:
            cert=path(j["path"],cap)
        else:
            cert=vertices([tuple(map(qnum,q)) for q in j["vertices"]],cap)
        need=cert["unresolved_error"]>eps
        if need:
            hard.append(idx)
        decisions.append({"task":idx,"epsilon":eps,"cap":cap,"hard":need,
                          "action":"use old answer; no calls" if need else "use flow",
                          "ambiguity_certificate":cert})
    old=["".join(h[i] for i in hard) for h in H]
    profiles=sorted(set(old))
    lookup={p:i for i,p in enumerate(profiles)}
    return {"hard_zero_based":hard,"old_names":len(lookup),"old_bits":(len(lookup)-1).bit_length(),
        "name_by_input_row":[lookup[h] for h in old],"hard_answers_by_name":profiles,"decisions":decisions}


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -B plan.py example.json")
    with open(sys.argv[1],encoding="utf-8") as source:
        print(json.dumps(plan(json.load(source)),sort_keys=True,indent=2,default=str))
