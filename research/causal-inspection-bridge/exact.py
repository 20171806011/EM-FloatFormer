"""Exact rational checks for the finite inspection bridge; no random simulations."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json


def check(flag):
    if not flag:
        raise ArithmeticError("certificate mismatch")


def dot(x,y):
    check(len(x)==len(y))
    return sum(a*b for a,b in zip(x,y))


def sq(x,y):return sum((a-b)**2 for a,b in zip(x,y))


def proper(p):
    return tuple(F(1,2)+x-dot(p,p)/2 for x in p)


def grid(r,b):
    step=F(1,4*r*b)
    points=[]
    for t in product(range(b),repeat=r):
        q=tuple(F(1,4*r)+step*a for a in t)
        points.append((1-sum(q),)+q)
    return tuple(points)


def cloud(r,b):
    P=grid(r,b)
    n=len(P)
    d=n//2
    check(n>=2*d and d>=1)
    step=F(1,4*r*b)
    U=tuple(map(proper,P))
    check(all(sum(p)==1 and min(p)>0 for p in P))
    check(all(min(u)>=0 and max(u)<=1 for u in U))
    # Reconstruct a strictly positive physical channel with uniform output marginal.
    prior=tuple(sum(p[x] for p in P)/n for x in range(r+1))
    for x in range(r+1):
        law=[p[x]/n/prior[x] for p in P]
        check(sum(law)==1 and min(law)>0)
    G=[[dot(p,u) for u in U] for p in P]
    cost=[]
    for i,p in enumerate(P):
        row=[]
        for j,q in enumerate(P):
            loss=G[i][i]-G[i][j]
            check(loss==sq(p,q)/2)
            z=loss*2/step**2
            check(z.denominator==1 and z>=int(i!=j))
            row.append(int(z))
        cost.append(row)
    # Subsets of at most d reports suffice: with each report set choose a best one per point.
    # Cross-check all d^n quantizers for the smaller cases, optimizing a distinct report per bin.
    from itertools import combinations
    best=min(sum(min(row[j] for j in S) for row in cost) for S in combinations(range(n),d))
    checked=0
    if d**n<=70000:
        other=n**3
        for f in product(range(d),repeat=n):
            checked+=1
            bins=[[] for _ in range(d)]
            for i,y in enumerate(f):bins[y].append(i)
            val=sum(min(sum(cost[i][j] for i in I) for j in range(n)) for I in bins if I)
            other=min(other,val)
        check(other==best)
    gap=step**2*best/(2*n)
    check(gap>=step**2/4)
    return dict(r=r,b=b,n=n,d=d,prior=list(map(str,prior)),maps=checked,
                Brier_gap=str(gap),lower=str(step**2/4))


def sensor(a,w,D):
    # Raw n=4 grid and all d=2 deterministic coarsenings; n=a*w.
    P=grid(1,4)
    n=len(P)
    check(n==a*w)
    U=tuple(map(proper,P))
    alphabet=range(D)
    receipt=tuple(product(alphabet,repeat=w))
    kappa=F(1,2)
    scale=kappa*(1-F(1,D))
    # Conditional full kernel, including arbitrary index switches at the terminal report.
    report={}
    count=0
    for x,act,y in product(range(2),range(a),receipt):
        col=Counter()
        total=F()
        for h in receipt:
            weight=F(1)
            for j in range(w):
                u=U[act*w+j][x]
                weight*=kappa*u*int(h[j]==y[j])+(1-kappa*u)/D
            check(weight>0)
            count+=1
            total+=weight
            for j in range(w):
                col[j,h[j]]+=weight
        check(total==1)
        # Uniform target vector implies this column is exactly its conditional law given y,x,a.
        for j in range(w):
            check(sum(col[j,z] for z in alphabet)==1)
            check(col[j,y[j]]==F(1,D)+scale*U[act*w+j][x])
        report[x,act,y]=col
    def trial(f):
        value=auth=strong=F()
        for m in sorted(set(f)):
            group=[p for i,p in enumerate(P) if f[i]==m]
            mass=F(len(group),n)
            z=tuple(sum(p[x] for p in group)/len(group) for x in range(2))
            opts=[dot(z,u) for u in U]
            v=max(opts)
            act,j=divmod(opts.index(v),w)
            value+=mass*v
            for y in receipt:
                def hit(a,i,t):
                    return sum(z[x]*report[x,a,y][i,t] for x in range(2))
                # Legal decoder uses only the written j and y, cannot see the action.
                auth+=mass/len(receipt)*hit(act,j,y[j])
                # Give even the upper benchmark all possible a, i, t after observing y.
                strong+=mass/len(receipt)*max(hit(*at) for at in product(range(a),range(w),alphabet))
        check(auth==strong==F(1,D)+scale*value)
        return value,auth
    vp,sp=trial(tuple(range(n)))
    tests=[trial(f) for f in product(range(2),repeat=n)]
    vq=max(t[0] for t in tests)
    sqv=max(t[1] for t in tests)
    check(sp-sqv==scale*(vp-vq)>0)
    return dict(actions=a,memory=w,D=D,atoms=count,maps=len(tests),menu=str(vp-vq),
                noisy=str(sp-sqv),ratio=str(scale))


def ordered(n):
    p=[F(2*i+1,2*n) for i in range(n)]
    def s(i,t):
        return 1-F(i*(i+1),n*(n-1))+(-1+F(2*i,n-1))*t
    U=tuple((s(i,0),s(i,1)) for i in range(n))
    check(all(0<=u<=1 for pair in U for u in pair))
    g=lambda t:max(s(i,t) for i in range(n))
    for i,x in enumerate(p):
        for j in range(n):
            check(s(i,x)-s(j,x)==F((i-j)**2,n*(n-1)))
    fixed=[]
    for i in range(n-1):
        z=(p[i]+p[i+1])/2
        check(g(z)==s(i,z)==s(i+1,z))
        gap=(g(p[i])+g(p[i+1])-2*g(z))/n
        check(gap==F(1,n*n*(n-1)))
        line=lambda t:max(z,t)
        v=(line(p[i])+line(p[i+1])-2*line(z))/n
        check(v==F(1,2*n*n))
        fixed.append(v)
    return dict(n=n,adaptive=str(gap),fixed_binary=str(min(fixed)))


def pack(r,n,b):
    # Maximal simplex basis: use all denominator-n barycentric points, including its vertices.
    # Hence it suffices to take its vertices, with coordinates z the barycentric weights.
    p=tuple(tuple(F(z,n) for z in v)+(1-F(sum(v),n),)
            for v in product(range(n+1),repeat=r) if sum(v)<=n)
    U=tuple(map(proper,p))
    classes={}
    for i,t in enumerate(p):
        v=tuple(x-U[i][-1] for x in U[i][:-1])
        key=tuple(min(b-1,int((x+y+2)*b/4)) for x,y in zip(t[:-1],v))
        check(all(0<=k<b for k in key))
        classes.setdefault(key,[]).append(i)
    check(len(classes)<=b**r)
    worst=F()
    for members in classes.values():
        for i,j in product(members,repeat=2):
            reg=dot(p[i],U[i])-dot(p[i],U[j])
            rev=dot(p[j],U[j])-dot(p[j],U[i])
            dv=tuple(x-U[i][-1]-y+U[j][-1] for x,y in zip(U[i][:-1],U[j][:-1]))
            dx=tuple(x-y for x,y in zip(p[i][:-1],p[j][:-1]))
            bound=sum((x+y)**2 for x,y in zip(dx,dv))/4
            check(reg>=0 and rev>=0 and reg+rev==dot(dx,dv)<=bound<=F(4*r,b*b))
            worst=max(worst,reg)
    return dict(r=r,n=n,b=b,size=len(p),used=len(classes),lost=str(worst),
                bound=str(F(4*r,b*b)))


def mixture():
    # Joint x,(axis,bit) packet is convex combination, but neither installed device
    # alone reaches its missing-bit score. Enumerate *all* deterministic head readouts.
    X=tuple(product(range(2),repeat=2))
    Y=X
    q=lambda x,i,t:F(3 if x[i]==t else 1,4)
    cloud={(x,y):q(x,*y)/8 for x,y in product(X,Y)}
    check(sum(cloud.values())==1)
    gaps=[]
    for i in range(2):
        j=1-i
        for x,y in product(X,Y):
            check(cloud[x,y]==sum(q(x,l,y[1])*int(y[0]==l)/8 for l in range(2)))
        def scoreP(f):
            return sum(prob*int(f[2*y[0]+y[1]]==x[j]) for (x,y),prob in cloud.items())
        def scoreQ(f):
            return sum(q(x,i,t)*int(f[t]==x[j])/4 for x,t in product(X,range(2)))
        gap=max(map(scoreP,product(range(2),repeat=4)))-max(map(scoreQ,product(range(2),repeat=2)))
        check(gap==F(1,8))
        gaps.append(str(gap))
    return dict(vertices=len(cloud),fixed_gaps=gaps)


def main():
    data=dict(
        cloud=[cloud(r,b) for r,b in [(1,4),(2,2),(2,3),(3,2),(4,2)]],
        sensor=[sensor(*shape) for shape in [(1,4,2),(2,2,2),(4,1,2),(2,2,3)]],
        ordered=[ordered(n) for n in [2,3,5,9,17,31]],
        packing=[pack(*shape) for shape in [(1,40,16),(2,12,8),(3,6,8),(4,4,16)]],
        mixture=mixture())
    print(json.dumps(data,indent=2,sort_keys=True))


if __name__=="__main__":main()

