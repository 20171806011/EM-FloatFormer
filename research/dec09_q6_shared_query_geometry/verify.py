"""Rational no-lookback numeric prediction and guarded-ranking controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, floor


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def slope(A,B,x,y):
    return tuple(dot(row,x)+dot(col,y) for row,col in zip(A,B))


def uniform_grid(h):
    edge=ceil(Q(2)/h)
    return tuple(k*h for k in range(-edge,edge+1))


def state(a,x,y,A,B):
    return a,(a,)+tuple(a*k for k in x),slope(A,B,x,y)


def sign_guard(v,margin):
    return (v>margin)-(v < -margin)


def competitor(a,u,t,delta):
    return sign_guard(a*(u-t),delta)


def round_to(x,step):
    return round(x/step)*step


def rank_answer(a,u,t,delta,sgn):
    truth=competitor(a,u,t,delta)
    return not truth or truth==sgn


def card_for_demo(n):
    eps=Q(1,2**n)
    beta=Q(1,4)
    ax=(1+floor(1/(4*eps)))**3
    ny=1+floor((2*beta)/(4*eps))
    return ax*ny,ax*ny**2


def conflict(f,g,eps,delta,menu):
    a,p,u=f
    b,q,v=g
    return (any(abs(x-y)>2*eps for x,y in zip(p,q)) or
            any(competitor(a,x,t,delta)*competitor(b,y,t,delta)==-1
                for x,y in zip(u,v) for t in menu))


def exact_colors(states,eps,delta,menu):
    states=list(set(states))
    N=len(states)
    G=[set() for _ in states]
    for (i,f),(j,g) in combinations(enumerate(states),2):
        if conflict(f,g,eps,delta,menu): G[i].add(j);G[j].add(i)
    out=[-1]*N
    best=N
    def rec(uncolored,k):
        nonlocal best
        if not uncolored:
            best=min(best,k);return
        if k>=best: return
        conflicts=lambda j: {out[i] for i in G[j] if out[i]!=-1}
        j=max(uncolored,key=lambda j:(len(conflicts(j)), len(G[j]), j))
        blocked=conflicts(j)
        for c in range(min(k+1,best)):
            if c not in blocked:
                out[j]=c
                rec(uncolored-{j},max(k,c+1))
                out[j]=-1
    rec(set(range(N)),0)
    return best


def walsh(t,k):
    return 1-2*((t&k).bit_count()%2)


def wave(vals):
    return tuple(sum(q*walsh(t,k) for k,q in enumerate(vals)) for t in range(8))


def extract(w,k):
    return sum(q*walsh(t,k) for t,q in enumerate(w))/8


def code(a,x,y,A,B,eps,delta,h,which):
    # Fixed registered shape bases for the two showcased matrices. The proof
    # uses SVD for arbitrary A,B; this replay needs no floating point geometry.
    a0=round_to(a,eps/8)
    x0=tuple(round_to(v,eps/8) for v in x)
    pred=(a0,)+tuple(a0*v for v in x0)
    u=slope(A,B,x,y)
    offset=slope(A,B,x0,(0,)*len(y))
    d0,d1=(v-off for v,off in zip(u,offset))
    mesh=max(h,delta)/8
    if which=="shared":
        z0,z1=round_to((d0+d1)/2,mesh),round_to((d0-d1)/2,mesh)
        center=(offset[0]+z0+z1,offset[1]+z0-z1)
    else:
        z0,z1=round_to(d0,mesh),round_to(d1,mesh)
        center=(offset[0]+z0,offset[1]+z1)
    sig=(a0,x0,z0,z1)
    if h>delta:
        sig+=tuple(floor(v/h)-floor(w/h) for v,w in zip(u,center))
        assert all(k in [-1,0,1] for k in sig[4:])
        ans=lambda i,t: 1 if floor(t/h)<=floor(center[i]/h)+sig[4+i] else -1
    else:
        ans=lambda i,t: 1 if t<=center[i] else -1
    return sig,pred,center,ans


def main():
    A=((1,0),(0,1));beta=Q(1,4)
    Bshare=((beta,0),(beta,0));Bind=((beta,0),(0,beta))
    margin_checks=0
    for den,mesh,guard in product(range(2,9),range(1,8),range(1,8)):
        h,delta=Q(mesh,8*den),Q(guard,8*den)
        D=max(h,delta)
        menu=uniform_grid(h)
        for u,v in combinations((Q(k,den) for k in range(-2*den,2*den+1)),2):
            if v-u<4*D: continue
            t=h*floor((u+2*D)/h)
            assert t in menu and u+delta<t<v-delta
            assert competitor(Q(1),u,t,delta)==-1 and competitor(Q(2),v,t,delta)==1
            margin_checks+=1

    # Same old recordings, with independently exchangeable y_1,y_2.
    pts=(Q(-1),Q(-2,5),Q(0),Q(1,3),Q(1))
    anchors=(Q(1),Q(13,9),Q(2))
    worlds=[(a,x,y) for a in anchors for x in product(pts,repeat=2)
            for y in product(pts,repeat=2)]
    individual=([Counter() for _ in range(2)],[Counter() for _ in range(2)])
    joint=(Counter(),Counter())
    guard_counts=[0,0]
    for a,x,y in worlds:
        physical=(a,)+tuple(a*v for v in x+y)
        tape=wave(physical)
        assert tuple(extract(tape,k) for k in range(5))==physical
        for idx,(name,B) in enumerate((("shared",Bshare),("independent",Bind))):
            _,p,u=state(a,x,y,A,B)
            for i in range(2): individual[idx][i][(p,u[i])]+=1
            joint[idx][(p,u)]+=1
            for eps,delta,h in ((Q(1,16),Q(1,24),Q(1,48)),
                                (Q(1,12),Q(1,40),Q(1,12))):
                sig,pred,ctr,ans=code(a,x,y,A,B,eps,delta,h,name)
                assert all(abs(v-w)<=eps for v,w in zip(p,pred))
                for i in range(2):
                    for t in uniform_grid(h):
                        assert rank_answer(a,u[i],t,delta,ans(i,t))
                        guard_counts[h>delta]+=1
                if h<=delta:
                    for w in ((Q(1,2),Q(-1,2)),(Q(1,3),Q(2,3)),(0,-1)):
                        for t in uniform_grid(h):
                            sg=1 if dot(w,ctr)>=t else -1
                            assert rank_answer(a,dot(w,u),t,delta,sg)
                            guard_counts[0]+=1
    assert individual[0]==individual[1] and joint[0]!=joint[1]

    small=[]
    for A1,B1,h,delta,eps in product((Q(1),Q(1,2)), (Q(0),Q(1,2)),
                                     (Q(1,5),Q(1,12)),(Q(1,12),Q(1,6)),
                                     (Q(1,8),Q(1,4))):
        rA,rB=((A1,),),((B1,),)
        old=[state(a,(x,),(y,),rA,rB) for a,x,y in
             product((Q(1),Q(4,3)),(Q(-1,2),Q(0),Q(1,2)),(Q(-1),Q(0),Q(1)))]
        small.append(exact_colors(old,eps,delta,uniform_grid(h)))
    assert max(small)>min(small)>=1

    # Scalable separable witnesses. The prediction-group block product is
    # common, and only the # of independent late leakage axes is different.
    earlier=None
    for n in range(5,11):
        lo_c,lo_i=card_for_demo(n)
        e=Q(1,2**n)
        ny=1+floor(2*beta/(4*e))
        assert lo_i==ny*lo_c
        assert all(Q(-1)+i*4*e/beta<=1 for i in range(ny))
        if earlier:
            # The two witness products have asymptotic base-2 slopes 4 and 5.
            assert 8*earlier[0]<lo_c<16*earlier[0]
            assert 16*earlier[1]<lo_i<32*earlier[1]
        earlier=(lo_c,lo_i)

    print("One frozen five-mode coherent source, same post-seal budget: zero physical reads.")
    print(f"{len(worlds)} exact Walsh tapes: identical each (all numeric targets, one rank slope) law, "
          "different joint rank-slope law.")
    print(f"Fixed finite-grid separation checks: {margin_checks}.")
    print(f"Fine / coarse exact guarded comparisons: {guard_counts[0]} / {guard_counts[1]}.")
    print(f"Exact graph-color oracle: {len(small)} finite panels, {min(small)}..{max(small)} "
          "necessary labels (finite lattice fixtures, not exact continuum counts).")
    print("Common vs independent residual: 6 scales of separated product packings; "
          "closing analytical first coefficients 4 vs 5.")
    print("Analytic/rational CPU only; no new acquisition, model call or RF claim.")


if __name__=="__main__":
    main()
