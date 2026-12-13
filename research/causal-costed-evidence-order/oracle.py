#!/usr/bin/env python3
"""Independent checker: raw truth-specific transports and finite matrix games.
No knot splits, thresholds, interpolation of unknown future values, or external LP package.
"""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import lcm
import hashlib
import json

I = range(3)
ND = 240
# Conditional old receipt: erasure, confirmed, challenged.
A = ((48,168,24),(12,30,18))
B = ((80,95,65),(20,5,35))
C = (A,B)
SET = tuple(product(I,I))
UNIT = F(1)
ZERO = F(0)

def transports(a,b):
    """Every extremal 3x3 transport has acyclic support in some spanning tree."""
    assert sum(a)==sum(b)
    result=set()
    for support in combinations(SET,5):
        rem=list(a)+list(b)
        table=[0]*9
        edges=[(i,j+3) for i,j in support]
        while edges:
            flat=sum(map(list,edges),[])
            k=next((i for i in range(6) if flat.count(i)==1),None)
            if k is None: break
            edge=next(e for e in edges if k in e)
            i,j=edge
            val=rem[k]
            if val<0: break
            table[3*i+j-3]=val
            rem[i]-=val
            rem[j]-=val
            edges.remove(edge)
        if not edges and not any(rem):
            assert tuple(sum(table[3*i:3*i+3]) for i in I)==a
            assert tuple(sum(table[j::3]) for j in I)==b
            result.add(tuple(table))
    return sorted(result)

def bytruth(m,h):
    if h:return m[1]
    return tuple(n-k for n,k in zip(*m))

VERT=[transports(bytruth(A,h),bytruth(B,h)) for h in (0,1)]
WORLDS=list(product(*VERT))
N=len(WORLDS)
# Action symbols k=evaluate old, -=decline, f=reverse old bit.
ACT='k-f'
# A stop is one symbol; a purchase is a 3-symbol table for the second receipt.
CHOICES=tuple(ACT)+tuple(''.join(x) for x in product(ACT,repeat=3))
ALL=tuple(range(30))

@lru_cache(None)
def rowgross(first,i,d):
    # Work in units of 1/(3*ND). Independent cells, including an erasure row.
    r=CHOICES[d]
    keys=[3*i+j if not first else 3*j+i for j in I]
    weights=[ACT.index(r[0] if d<3 else r[j]) for j in I]
    return tuple(sum(obs[h][ix]*(0,3*h-1,6*h-3)[j]
                     for h in (0,1) for ix,j in zip(keys,weights)) for obs in WORLDS)

@lru_cache(None)
def pay(p):
    k,d=p
    if k==2:return (0,)*N,0
    gross=tuple(map(sum,zip(*(rowgross(k,i,d[i]) for i in I))))
    attempts=ND+sum(C[k][0][i] for i in I if d[i]>=3)
    return gross,attempts

def weighted(a,w):
    return sum((a[j]*p for j,p in w if p),ZERO)

def simplex(mat):
    """Solve a strictly positive payoff subgame. Max sum y s.t. M y<=1.
    Dual slack prices give the row lottery. Bland pivots; all checks exact."""
    m,n=len(mat),len(mat[0])
    assert all(z>0 for row in mat for z in row)
    T=[list(map(F,row))+[F(k==i) for k in range(m)]+[UNIT] for i,row in enumerate(mat)]
    T.append([-UNIT]*n+[ZERO]*(m+1))
    basis=[n+i for i in range(m)]
    count=0
    while True:
        col=next((j for j,x in enumerate(T[-1][:-1]) if x<0),None)
        if col is None: break
        _,_,r=min((T[i][-1]/T[i][col],basis[i],i) for i in range(m) if T[i][col]>0)
        T[r]=[x/T[r][col] for x in T[r]]
        for i in range(m+1):
            if i==r:continue
            c=T[i][col]
            if c:T[i]=[v-c*w for v,w in zip(T[i],T[r])]
        basis[r]=col
        count+=1
        assert count<2000
    z=T[-1][-1]
    p=[x/z for x in T[-1][n:n+m]]
    q=[ZERO]*n
    for i,j in enumerate(basis):
        if j<n:q[j]=T[i][-1]/z
    assert min(p+q)>=0 and sum(p)==sum(q)==1
    res=UNIT/z
    assert max(sum(x*w for x,w in zip(row,q)) for row in mat)==res
    assert min(sum(x*w for x,w in zip(col,p)) for col in zip(*mat))==res
    return res,p,q,count

STOP=(2,())
MENUS={'A':((0,),range(3)), 'B':((1,),range(3)), 'A→B':((0,),ALL),
       'B→A':((1,),ALL), 'private':((0,1),ALL), 'both':((0,),range(3,30))}

def plan_name(p):
    k,d=p
    return 'skip' if k==2 else ('A','B')[k]+':'+'/'.join(CHOICES[x] for x in d)

def game(label,c):
    """Double oracle; best replies exhaust full strategy spaces by rowwise maximization."""
    starts,options=MENUS[label]
    pool,cols=[STOP],[0]
    qcost=3*c
    shift=5000
    pivots=0
    while True:
        M=[[pay(p)[0][k]-qcost*pay(p)[1]+shift for k in cols] for p in pool]
        v0,x,y,it=simplex(M)
        pivots+=it
        value=v0-shift
        mix=[(p,r) for p,r in zip(pool,x) if r]
        nature=[(k,r) for k,r in zip(cols,y) if r]
        # Best response to the adversarial mixed table: pricing 30 alternatives
        # independently on each first-result row is identical to taking 30^3 maxima.
        den=lcm(*(w.denominator for _,w in nature),qcost.denominator)
        iw=[(k,int(w*den)) for k,w in nature]
        icost=int(qcost*den)
        best=(0,STOP)
        for k in starts:
            row_max=[]
            for i in I:
                row_max.append(max((sum(rowgross(k,i,d)[j]*w for j,w in iw)
                                  -icost*C[k][0][i]*(d>=3),d) for d in options))
            best=max(best,(sum(t[0] for t in row_max)-icost*ND,(k,tuple(t[1] for t in row_max))))
        best=F(best[0],den),best[1]
        # Worst response to the controller lottery among every truth transport pair.
        dx=lcm(*(w.denominator for _,w in mix))
        scores=[0]*N
        reads=0
        for p,r in mix:
            a,b=pay(p)
            scale=int(r*dx)
            reads+=scale*b
            scores=[z+scale*q for z,q in zip(scores,a)]
        worst=F(min(scores),dx)-qcost*F(reads,dx),scores.index(min(scores))
        assert worst[0]<=value<=best[0]
        if worst[0]==value==best[0]:break
        if worst[0]<value:
            assert worst[1] not in cols
            cols.append(worst[1])
        if best[0]>value:
            assert best[1] not in pool
            pool.append(best[1])
        assert len(pool)+len(cols)<200
    # Any single policy lottery has the same expected cost on all admissible
    # tables because continuation is decided before the second symbol is seen.
    assert all(weighted(pay(p)[0],nature)-qcost*pay(p)[1]==value for p,_ in mix)
    return dict(value=value/(3*ND),attempts=F(reads,ND*dx),
        controller={plan_name(p):r for p,r in mix},
        nature={str(k):r for k,r in nature},pivots=pivots,
        final_restricted_game=[len(pool),len(cols)])

def proposed(label,c):
    A1=F(1,20)-c;B1=F(1,18)-c;J=F(23,360)
    return max(ZERO,{'A':A1,'B':B1,'A→B':max(A1,J-F(29,15)*c),
      'B→A':max(B1,J-F(109,72)*c),'private':max(B1,J-F(533,360)*c),'both':J-2*c}[label])


def extension():
    # Known law: auxiliary measurement Z with A/Z pass indicators linked,
    # independent B pass. All valid reports are exact; cache error = 1/4.
    worlds=[]
    for (ea,ez),k in { (1,1):11,(1,0):1,(0,1):1,(0,0):3 }.items():
        for eb,h in product((0,1),repeat=2):
            worlds.append((h,ea,eb,ez,F(k*(1 if h else 3),128)))
    assert sum(w[-1] for w in worlds)==1
    def val(indices):
        cells={}
        for row in worlds:
            key=tuple(row[0] if row[i] else 2 for i in indices)
            v=cells.setdefault(key,[ZERO,ZERO])
            v[row[0]]+=row[-1]
        return sum(min(a,b,(a+b)/3) for a,b in cells.values())
    c=F(3,128)
    g={str(i):val(())-val((i,)) for i in [1,2]}
    h={str(i):val((3,))-val((i,3))-c for i in [1,2]}
    assert g=={'1':F(3,16),'2':F(1,8)}
    assert h=={'1':F(-1,128),'2':F(1,128)}
    return dict(alone_gross=g,with_free_Z_net=h,order='1=A, 2=B')


def calibration(X):
    n,h=X
    assert sum(n)==ND and sum(h)==ND//4
    assert h[0]*ND==n[0]*sum(h)
    # Of the eligible rows, errors are old-wrong agreements plus old-right challenges.
    return F(ND-n[0],ND), F(h[1]+n[2]-h[2],ND-n[0]), F(h[1],ND-n[0])

def raw_panel(W):
    # Symmetric nature is a legal subset and suffices for this upper bound.
    # Rows 1,2 are now absolute sign 0,1. Stop is not a fourth hidden observation.
    idx=(0,2,1)
    q=[[0,0] for _ in range(9)]
    for c,h,i,j in product((0,1),(0,1),I,I):
        r=idx[i] if c else i
        s=idx[j] if c else j
        q[3*r+s][c^h]+=W[h][3*i+j]
    assert sum(map(sum,q))==2*ND
    return q

def empty_cache():
    # Solve a separate free-both problem without the cache. Lower: always
    # follow A when present, otherwise abstain. Upper: find a common coupling
    # where even the entire pair does not improve this lower value.
    W=[raw_panel(x) for x in WORLDS]
    def scores(x):
        return [(3*b,a+b,3*a) for a,b in x]
    g=[scores(x) for x in W]
    answerA=(1,1,1,0,0,0,2,2,2)
    answerB=(1,0,2)*3
    # Use 9*2*ND as a shift; integer score in thirds, common to all outcomes.
    @lru_cache(None)
    def positive(p):
        return tuple(9*2*ND-sum(row[j] for j,row in zip(p,x)) for x in g)
    pool=[answerA,answerB]
    pivots=0
    while True:
        gain,_,q,count=simplex([positive(x) for x in pool])
        pivots+=count
        nature=[(k,p) for k,p in enumerate(q) if p>0]
        best=tuple(min((sum(g[k][i][j]*p for k,p in nature),j) for j in I)[1] for i in range(9))
        v=weighted(positive(best),nature)
        if gain==v:break
        assert v>gain and best not in pool
        pool.append(best)
    risk=(9*2*ND-gain)/(3*2*ND)
    directA={F(9*2*ND-z,3*2*ND) for z in positive(answerA)}
    directB={F(9*2*ND-z,3*2*ND) for z in positive(answerB)}
    assert directA=={risk}=={F(13,60)} and directB=={F(37,144)}
    explicit=((28,1,7,32,89,17,0,0,6),(0,0,12,17,5,8,3,0,15))
    for h,t in enumerate(explicit):
        assert tuple(sum(t[3*i:3*i+3]) for i in I)==bytruth(A,h)
        assert tuple(sum(t[j::3]) for j in I)==bytruth(B,h)
    rows=scores(raw_panel(explicit))
    assert all(min(t)==t[d] for t,d in zip(rows,answerA))
    assert F(sum(map(min,rows)),3*2*ND)==risk
    return dict(full_pair_error_including_abstention=risk,B_only_loss=next(iter(directB)),
        independent_symmetric_nature={str(k):p for k,p in nature},pivots=pivots,
        signed_terminal_counts=raw_panel(explicit),possible_decoders=3**9)

def shape_grid():
    q=F(1,4)
    def build(e,p,j):
        # (mass, old-error mass) on each observable cell
        return ((1-e,(1-e)*q),(e*(1-p-q+2*j),e*j),(e*(p+q-2*j),e*(q-j)))
    shapes=[]
    branch=0
    for e,k in product((F(i,4) for i in range(1,5)),range(1,5)):
        p=F(k,16)
        for j in (F(i,16) for i in range(k+1)):
            x=build(e,p,j)
            assert sum(w for w,_ in x)==1 and sum(h for _,h in x)==q
            for r in [q,F(1,3),F(2,5),F(1,2)]:
                brute=max(q-sum((h,r*w,w-h)[d] for d,(w,h) in zip(dec,x))
                    for dec in product(I,repeat=3))
                formula=e*max(q-p,(1-r)*q-r*p-(1-2*r)*j)
                assert brute==formula
                branch+=1
            if j!=q:
                lo=x[1][1]/x[1][0]
                hi=x[2][1]/x[2][0]
                z=x[2][1]-q*x[2][0]
                assert lo<q<hi and z==q*x[1][0]-x[1][1]>0
                shapes.append((x,lo,hi,z))
    def call(x,t):
        return sum(max(ZERO,h-w*t) for w,h in x)-max(ZERO,q-t)
    count=passed=gcount=0
    for (a,l,h,d),(b,L,H,D) in product(shapes,repeat=2):
        knots=sorted({ZERO,l,L,q,h,H,UNIT})
        test=knots+[(x+y)/2 for x,y in zip(knots,knots[1:])]
        vals=[(call(a,t),call(b,t)) for t in test]
        ok=l<=L and H<=h and D<=d
        assert ok==all(u>=v for u,v in vals)
        # Explicit stochastic postprocessor in mass form. Split the two extremes
        # down to D/d; pool all unused outputs at the old prior and redistribute.
        if ok:
            f=D/d
            retained={i:(a[i][0]*f,a[i][1]*f) for i in (1,2)}
            pool=(1-sum(x for x,_ in retained.values()),q-sum(y for _,y in retained.values()))
            assert pool[1]==q*pool[0]
            needs=[b[i][0]-retained.get(i,(0,0))[0] for i in I]
            assert min(needs)>=0 and sum(needs)==pool[0]
            assert all(retained.get(i,(0,0))[1]+q*needs[i]==b[i][1] for i in I)
            gcount+=1
        for ca,cb in product((ZERO,F(1,12),F(1,4)),repeat=2):
            rate=all(u>=v and cb*u>=ca*v for u,v in vals)
            pred=ok and cb*d>=ca*D
            assert pred==rate
            count+=1;passed+=pred
    return dict(one_read_scores=branch,informative_laws=len(shapes),
        paid_pair_tests=count,paid_orders=passed,constructed_simulations=gcount)

def retention(c):
    if c<=F(3,173):return (11-173*c)/360
    if c<=F(1,18):return F(1,45)
    if c<=F(7,60):return c-F(1,30)
    return F(1,12)

def main():
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    assert list(map(len,VERT))==[12,15] and N==180
    assert calibration(A)==(F(4,5),F(3,16),F(5,32))
    assert calibration(B)==(F(2,3),F(7,32),F(1,32))
    cache0=empty_cache()
    panels={}
    prices=[ZERO,F(1,120),F(5,336),F(3,185),F(1,60),F(3,173),F(1,40),
        F(23,720),F(1,20),F(1,18),F(1,12),F(7,60),F(1,8)]
    count=0
    sums=0
    for c in prices:
        ans={k:game(k,c) for k in MENUS}
        assert all(d['value']==proposed(k,c) for k,d in ans.items())
        count+=len(ans)
        sums+=sum(d['pivots'] for d in ans.values())
        bit=min(F(1,3),cache0['full_pair_error_including_abstention']+c)-(F(1,4)-ans['private']['value'])
        assert bit==retention(c)
        panels[str(c)]={'net':{k:d['value'] for k,d in ans.items()},'bit':bit}
        if c==F(1,60):
            panels[str(c)]['proof']=ans
            assert ans['private']['value']-ans['B']['value']==F(7,21600)
            assert ans['private']['attempts']==F(533,360)
            assert ans['private']['controller']=={'A:kk-/kk-/f':F(1,3),'B:k/k/--f':F(2,3)}
    out=dict(candidates=[calibration(A),calibration(B)],raw_counts=C,
        transport_vertices=list(map(len,VERT)),paired_vertices=N,
        vertices_sha256=hashlib.sha256(json.dumps(WORLDS,separators=(',',':')).encode()).hexdigest(),
        pure_plans_covered_per_private_game=2*30**3+1,
        retained_games=count,retained_pivots=sums,blind=cache0,
        check=shape_grid(),cost_curves=panels,known_law=extension())
    print(json.dumps(out,default=str,ensure_ascii=False,sort_keys=True,indent=2))

if __name__=='__main__':
    main()
