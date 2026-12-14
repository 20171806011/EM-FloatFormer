"""Exact three-read atom sums and bounded-width recurrence; standard library only."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F
from random import Random

B=(0,1)
LABEL=range(4)                    # (route, payload), low bit is payload
PAIRS=tuple(product(LABEL,repeat=2))
A=F(63,2048)
EU0=F(877,2048)
EV0=F(5,32)

def rev(edges):
    return tuple(pair for u,v in edges for pair in ((u,v),(v,u)))

def encode(color):
    return tuple((b,2+b) for b in color)

def weights(table):
    out=[0]*4
    for z,l in enumerate(table):
        out[l] += 7 if l//2==z else 1
    return out

def sums(edges,tables):
    atom=[weights(v) for v in tables]
    u=[sum(w) for w in atom]
    return (sum(u),sum(u[i]+u[j] for i,j in edges),
            sum(sum(max(a,b) for a,b in zip(atom[i],atom[j])) for i,j in edges))

def evaluate_stats(n,m,stats):
    S,D,H=stats
    u=F(3*H,128*m)+F(S,128*n)
    w=F(3*D,128*m)+F(S,64*n)
    return F(3,32)*(F(49,64)-u), F(1,4)*(F(7,8)-w)

def fill(tab,b):
    return tuple(tuple(2*z+(l%2 if l//2==z else b) for z,l in enumerate(row)) for row in tab)

def optimal(edges,tab):
    return tuple(tuple(int(weights(tab[v])[l]>weights(tab[u])[l]) for l in LABEL)
                 for u,v in edges)

def physical(edges,n,first,second,last):
    # No use of any reduced formula here.  Fresh faithfulness h is
    # part of the (J,D) step; r and b determined solely by actual tags.
    m=len(edges)
    den=16*m*(4*m)*(4*n)*8**3
    missU=missV=total=premature=0
    for e, (a0,a1) in enumerate(edges):
      for b,w,u,v,z,d,y in product(B,repeat=7):
        gz=7 if z==w else 1
        for x in range(n):
          gx=3*n+1 if (a0,a1)[b]==x else 1
          tag=first(x,z)
          r=tag[0]
          vd=5+2*(r==w)
          gd=vd if d==v else 8-vd
          for h in B:
            for j in (range(m) if not h else [e]):
              gj=3*m if h else 1
              k=second(tag,j,d)
              uy=4+int(bool(h and r==w and k[0]==b))
              gy=uy if y==u else 8-uy
              mass=gx*gz*gj*gd*gy
              lu,lv=last(k,y)
              missU+=mass*(lu!=u); missV+=mass*(lv!=v)
              total+=mass; premature+=mass*h
    assert total==den and F(premature,den)==F(3,4)
    return F(missU,den)-EU0,F(missV,den)-EV0

def graphcheck():
    rng=Random(1407)
    deterministic=nonoptimal=0
    for n, base in [(2,[(0,1)]),(3,[(0,1),(1,2),(2,0)]),
                    (4,[(0,1),(1,2),(2,3),(3,0)]),(4,list(combinations(range(4),2))),
                    (5,[(0,1),(1,2),(2,3),(3,4),(4,0)])]:
        edge=rev(base)
        m=len(edge)
        bestcut=max(sum(c[i]!=c[j] for i,j in edge) for c in product(B,repeat=n))
        expected=A*(1-F(bestcut,m))
        assert physical(edge,n,lambda x,z:(z,x),
                        lambda k,j,d:(int(k[1]==edge[j][1]),d),lambda k,y:(y,k[1]))==(0,0)
        optrows= [encode(c) for c in product(B,repeat=n)]
        optrows+= [tuple(rng.choice(PAIRS) for _ in range(n)) for _ in range(6)]
        for tab in optrows:
            opt=optimal(edge,tab)
            got=physical(edge,n,lambda x,z:divmod(tab[x][z],2),
                         lambda k,j,d:(opt[j][2*k[0]+k[1]],d),lambda k,y:(y,k[1]))
            assert got==evaluate_stats(n,m,sums(edge,tab))
            assert got[0]+got[1]/16>=expected
            deterministic+=1
        for j in range(5):
            tab=tuple(rng.choice(PAIRS) for _ in range(n))
            p2={row:(rng.choice(B),rng.choice(B)) for row in product(product(B,repeat=2),range(m),B)}
            p3={row:(rng.choice(B),rng.choice(B)) for row in product(product(B,repeat=2),B)}
            got=physical(edge,n,lambda x,z:divmod(tab[x][z],2),
                         lambda k,j,d:p2[k,j,d],lambda k,y:p3[k,y])
            bound=evaluate_stats(n,m,sums(edge,tab))
            assert all(got[i]>=bound[i] for i in B)
            assert got[0]+got[1]/16>=expected
            nonoptimal+=1
        # Second probe preselected before J (even allowing D) can do no better than A excess.
        for c in list(product(B,repeat=n))[:4]:
            got=physical(edge,n,lambda x,z:(z,c[x]),lambda k,j,d:(k[1]^d,d),lambda k,y:(y,k[1]))
            assert got==(A,0)
        if n<=4:
            risks=[evaluate_stats(n,m,sums(edge,tab)) for tab in product(PAIRS,repeat=n)]
            assert min(u+v/16 for u,v in risks)==expected
            assert min(u for u,v in risks if not v)==expected
            best_u=min(u for u,v in risks)
            assert best_u==expected
            for tab,(u,v) in zip(product(PAIRS,repeat=n),risks):
                f0=evaluate_stats(n,m,sums(edge,fill(tab,0)))
                f1=evaluate_stats(n,m,sums(edge,fill(tab,1)))
                assert f0[1]==f1[1]==0 and min(f0[0],f1[0])<=u
            print('graph',n,'edges',m,'first tables',len(risks),'cut',F(bestcut,m),
                  'fixed V=0 excess',expected,'unrestricted min U',best_u)
    print('independent atom paths: optimal-policy comparisons',deterministic,'arbitrary decoder probes',nonoptimal)

def satbits(clauses, bits):
    return sum(any(bits[j]^n for j,n in clause) for clause in clauses)

def cutgadget(clauses,n):
    from itertools import combinations
    anchor=2*n+2*len(clauses)
    fragment=[]
    for j,(a,b,c) in enumerate(clauses):
        u=2*n+2*j
        lit=lambda l:2*l[0]+l[1]
        fragment+=list(combinations((lit(a),lit(b),u),2))
        fragment+=list(combinations((u+1,lit(c),anchor),2))
    assert all(i!=j for i,j in fragment)
    pairdegree=Counter(v//2 for e in fragment for v in e)
    edges=fragment+[(2*d,2*d+1) for d,k in sorted(pairdegree.items()) for _ in range(k)]
    assert len(fragment)==6*len(clauses) and len(edges)==18*len(clauses)
    return anchor+2,edges

def gadgets():
    # All truth assignments to the local gates, plus global overlapped examples.
    for a,b,c,f in product(B,repeat=4):
        tri=lambda x,y,z:(x!=y)+(y!=z)+(x!=z)
        assert max(tri(a,b,y)+tri(y^1,c,f) for y in B)==2+2*int(any(x!=f for x in (a,b,c)))
        # Parity is counted independently of the reference anchor f.
        assert sum((a or b or not c, a or not b or c, not a or b or c,
                    not a or not b or not c))==4-(a^b^c)
    rng=Random(1507)
    cases=[(((0,0),(1,0),(2,0)),),(((0,1),(1,0),(2,1)),((1,1),(2,0),(3,0)))]
    cases += [tuple(tuple((i,rng.choice(B)) for i in rng.sample(range(3),3))
                    for j in range(3)) for _ in range(6)]
    for clauses in cases:
        n=1+max(i for row in clauses for i,_ in row)
        opt=max(satbits(clauses,b) for b in product(B,repeat=n))
        N,es=cutgadget(clauses,n)
        mc=max(sum(b[u]!=b[v] for u,v in es) for b in product(B,repeat=N))
        assert mc==14*len(clauses)+2*opt
    gate=A*F(121,1024); margin=A*F(3,512)
    assert A*F(129,1152) < gate-margin < gate+margin < A*F(143,1152)
    print('SAT gadget truth tables and',len(cases),'graph lifts; fixed common gate',gate,'margin',margin)

def path_dp(n, edge_buckets):
    # For paths with possibly repeated oriented edges; separator=one vertex.
    # Return all aggregate triples, not just an optimal scalar.
    dp={s:{(sum(weights(s)),0,0)} for s in PAIRS}
    for e in edge_buckets:
        nxt={s:set() for s in PAIRS}
        for s,old in dp.items():
            a=weights(s)
            for t in PAIRS:
                b=weights(t); A0=sum(a); B0=sum(b)
                extra=(len(e)*(A0+B0),len(e)*sum(max(x,y) for x,y in zip(a,b)))
                nxt[t].update((i+B0,j+extra[0],k+extra[1]) for i,j,k in old)
        dp=nxt
    return set().union(*dp.values())

def bag_check():
    n=4
    edge=[(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(2,3)]
    got=path_dp(n,[[(i,j) for i,j in edge if {i,j}=={k,k+1}] for k in range(n-1)])
    ref={sums(edge,t) for t in product(PAIRS,repeat=n)}
    assert got==ref
    print('bounded-width path DP exact attainable triple count',len(got))

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    graphcheck(); gadgets(); bag_check()

