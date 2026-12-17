"""Finite checks by standard-library integers and rationals. No floating-point tests."""
from fractions import Fraction as F
from itertools import combinations,product
from math import ceil,floor,prod
from hashlib import sha256
import json

def check(h):
    if not h:raise ArithmeticError("failed check")

def unit(x):
    return ((1-x*x)/(1+x*x), 2*x/(1+x*x))

def mul(p,q):
    return p[0]*q[0]-p[1]*q[1],p[1]*q[0]+p[0]*q[1]

def diff(p,q):
    return mul(p,(q[0],-q[1]))

def sq(p,q):
    return sum((x-y)**2 for x,y in zip(p,q,strict=True))

def lagrange(sites):
    # At each site the nonzero numerator is a product of positive distances.
    # Every other numerator contains the zero self-distance.
    check(len(set(sites))==len(sites))
    for x in sites:
        ds=[sq(x,z) for z in sites]
        check(ds.count(0)==1 and prod(t for t in ds if t)>0)
    return len(sites)

def direct(sites,x):
    # Off-node evaluation of the distance-product weights
    ds=[sq(x,z) for z in sites]
    pp=[prod(ds[:i]+ds[i+1:]) for i in range(len(ds))]
    check(min(pp)>=0 and sum(pp)>0)
    return [t/sum(pp) for t in pp]

def construction():
    # eps = 1/4.  beta_j = 2 atan(j/48), j=-3...3;
    # |beta_j|<1/8 < pi/24. mu offsets are specified by signs and squares.
    w=F(1,80);delta=w**4; eps=F(1,4)
    R=[unit(F(k,2)) for k in range(3)] # O^T rotations
    B=[unit(F(j,48)) for j in range(-3,4)]
    check(2*F(1,48)/(1+F(3,48)**2)>3*w)
    check(2*F(3,48)==F(1,8) and 3*3*w<1)
    G=range(len(R)); P=range(len(B)); states=list(product(G,P))
    # ambient coordinates: cos beta, sin beta and the four entries of Q^T
    nodes=[B[j]+(R[i][0],-R[i][1],R[i][1],R[i][0]) for i,j in states]
    pairs=[((i,j),(k,l)) for i,k in combinations(G,2) for j,l in product(P,repeat=2)]
    triples=[((i,j),(i,k),(i,l)) for i in G for j,k,l in combinations(P,3)]
    menu=[()]+pairs+triples
    qnodes=[unit(F(h,len(menu)+1)) for h in range(len(menu))]
    qn=lagrange(qnodes); hn=lagrange(nodes)
    ps=[];ts=[];signed=[]
    for items,q in zip(menu,qnodes,strict=True):
        if len(items)==2:
            (i,j),(k,l)=items
            # cos²((beta_j-beta_l)/2) via double-angle; no rounding.
            cc=(1+diff(B[j],B[l])[0])/2
            ss=1-cc
            mu2=eps-ss
            t=sq(mul(R[i],q),mul(R[k],q))/4
            check(t==sq(R[i],R[k])/4 and t>9*delta/4)
            check(0<=ss<=eps/2 and mu2>0)
            gap=mu2+1-max(cc*(1-t),ss*t)-eps
            check(gap>delta)
            ps.append(gap)
            coeff={items[0]:1,items[1]:-1}
        elif len(items)==3:
            (i,j),(_,k),(_,l)=items
            c0,s0=diff(B[k],B[j])
            c2,s2=diff(B[k],B[l])
            check(s0>0>s2 and s0**2<=eps/2 and s2**2<=eps/2)
            check(1-c0>=9*w*w/4 and 1-c2>=9*w*w/4)
            lam=-s2/(s0-s2)
            check(0<lam<1 and lam*s0+(1-lam)*s2==0)
            # center weight z in [1/3,1/2], z(1-z)>=2/9.
            # The outer two points have negative offsets -sqrt(eps-s_i^2).
            # No square root needs numerical evaluation.
            c=lam*c0+(1-lam)*c2
            gap=F(2,9)*(1-c)**2
            check(gap>=F(9,8)*delta)
            ts.append(gap)
            coeff={items[0]:-1,items[1]:1,items[2]:-1}
        else:
            coeff={}
        signed.append([coeff.get(st,0) for st in states])
    # Directly check all 21 state nodes against all other state nodes.
    for h,node in enumerate(nodes):
        weights=direct(nodes,node)
        check(weights==[int(i==h) for i in range(hn)])
    x=unit(F(1,101)); y=unit(F(1,7)); z=unit(F(-1,5))
    X=x+(y[0],-y[1],y[1],y[0])
    wH=direct(nodes,X);wq=direct(qnodes,z)
    check(min(wH)>0 and min(wq)>0 and sum(wH)==sum(wq)==1)
    bounded=sum(wq[i]*sum(wH[h]*row[h] for h in range(hn))
                for i,row in enumerate(signed))
    check(-1<bounded<1)
    # Independent combinational lower and upper on the finite restriction:
    # feasible cells cannot mix frames or contain a same-frame triple.
    admissible=0
    for k in range(1,4):
        for group in combinations(states,k):
            gs=set(group)
            bad=any(set(p)<=gs for p in pairs) or any(set(t)<=gs for t in triples)
            check((not bad)==(len(set(i for i,j in group))==1 and k<=2))
            admissible+=int(not bad)
    blocks=[[(i,j) for j in range(h,min(h+2,len(B)))] for i in G for h in range(0,len(B),2)]
    check(sorted(sum(blocks,[]))==sorted(states))
    check(len(blocks)==len(R)*ceil(F(len(B),2))==12)
    return dict(w=str(w),eps=str(eps),delta=str(delta),history_nodes=hn,question_nodes=qn,
      table_sha256=sha256(json.dumps(signed,separators=(',',':')).encode()).hexdigest(),
      pairs=len(ps),triples=len(ts),least_pair_gap=str(min(ps)),least_triple_bound=str(min(ts)),
      least_triple_in_delta=str(min(ts)/delta),valid_nonempty_grid_cells=admissible,
      grid_J_labels=len(blocks),grid_C_labels=1,compact_continuum_J_lower=len(blocks))

def widths():
    # Coupled elementary upper/lower formula for eps=1/4, w=1/k.
    def at(t):
        z=sum(F((-1)**i,(2*i+1)*t**(2*i+1)) for i in range(18))
        return z,z+F(1,37*t**37)
    a,b=at(5);c,d=at(239)
    lo,hi=16*a-4*d,16*b-4*c
    check(3<lo<hi<4)
    rows=[]
    for k in [2,4,8,16,32,64,80,128,512,4096]:
        def counts(pi):
            P=floor(pi*k/36)+1
            N=k*k
            L=N*ceil(F(P,2))
            U=2*ceil(2*pi*N)*ceil(pi*k/2)
            return P,N,L,U
        result=counts(lo)
        check(result==counts(hi))
        P,N,L,U=result
        check(L<=U and 2*N>=2)
        rows.append({'w':str(F(1,k)),'P':P,'N':N,'lower':L,'upper':U})
    return rows

def retune():
    # Verify the two pieces of the tap in normalized units.
    n=near=far=bound=0
    for i in range(-72,73):
        for j in range(-8,9):
            x=F(i,24);z=F(j,24)
            if abs(x)<=F(2,3):
                v=x;near+=1
            else:
                v=0;far+=1
                check(x*(x-2*z)>=0)
            check(abs(v-z)<=1)
            check((F(3,5)*(v-z)**2)**2+F(1,4)<=F(61,100))
            bound+=int(abs(x)==F(2,3))
            n+=1
    return dict(taps=n,near=near,far=far,boundary=bound)

if __name__=="__main__":
    print(json.dumps(dict(grid=construction(),coupled=widths(),retune=retune()),sort_keys=True,indent=2))
