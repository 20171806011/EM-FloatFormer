"""Synthetic finite populations and independent exact geometry checks. No data/network."""
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
from collections import defaultdict
import json

Q=F(3,4)
CAP=F(1,2)
PM=(-1,1)
def check(cond,*w):
    if not cond:
        raise AssertionError(w)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))
def cross(u,v):
    x,y,z=u
    a,b,c=v
    return (y*c-z*b,z*a-x*c,x*b-y*a)

def vertex3(rows,rhs):
    # Cramer's rule. Fraction conversion on integer as well as rational data.
    u,v,w=rows
    L=cross(v,w)
    d=dot(u,L)
    if d==0: return None
    X,Y,Z=rhs
    return tuple(F(a*X+b*Y+c*Z,d) for a,b,c in zip(L,cross(w,u),cross(u,v)))

def projected(G,H):
    a,b=G
    c,d=H
    check(-Q<=a<=b<=Q and -Q<=c<=d<=Q)
    l=max(-CAP,-Q,a+c-Q,-b-d-Q)
    h=min(CAP,Q,Q+b-c,Q-a+d)
    if h<l: return None
    return (l,h),(max(0,l,-h),max(-l,h))

def cell(f,g,h):
    # Independent construction of the 8-state inversion and each observable.
    D={(a,b,r):(1+a*b*f+a*r*g+b*r*h)/8 for a,b,r in product(PM,repeat=3)}
    check(min(D.values())>=(1-Q)/8 and sum(D.values())==1 and abs(f)<=CAP,(f,g,h))
    def avg(fun): return sum(p*fun(*x) for x,p in D.items())
    check([avg(lambda a,b,r:a),avg(lambda a,b,r:b),avg(lambda a,b,r:r)]==[0]*3)
    check([avg(lambda a,b,r:a*b),avg(lambda a,b,r:a*r),avg(lambda a,b,r:b*r)]==[f,g,h])
    for c in PM:
        p=avg(lambda a,b,r:a*r==c)
        d=avg(lambda a,b,r:b*r if a*r==c else 0)
        check((2*p,2*d,c*(2*d-h))==(1+c*g,h+c*f,f))
    return D

def vertex_projection():
    # A grid of intervals; polytope bounds are NOT restricted to that grid.
    y=tuple(F(k,4) for k in range(-3,4))
    ranges=list(combinations_with_replacement(y,2))
    # variables f,g,h; halfspaces for C,D positive, then the coordinate box.
    signs=tuple(product(PM,repeat=2))
    normal=[(-c*d,-c,-d) for c,d in signs]+[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    bases=[]
    for ii in combinations(range(len(normal)),3):
        A=[normal[i] for i in ii]
        if dot(A[0],cross(*A[1:])):
            bases.append((ii,A))
    cases=empty=attained=0
    for G,H in product(ranges,repeat=2):
        a,b=G; c,d=H
        rhs=[Q]*4+[CAP,CAP,b,-a,d,-c]
        valid=[]
        for ii,A in bases:
            p=vertex3(A,[rhs[i] for i in ii])
            if all(dot(u,p)<=v for u,v in zip(normal,rhs)):
                valid.append(p)
        cases+=1
        interval=projected(G,H)
        check(bool(valid)==bool(interval),G,H)
        if not valid:
            empty+=1; continue
        lo,hi=min(valid),max(valid)
        check((lo[0],hi[0])==interval[0],G,H)
        for v in (lo,hi): cell(*v)
        if lo[0]<0<hi[0]:
            # Interpolate the zero crossing, whose absolute value isn't a vertex extremum.
            w=hi[0]/(hi[0]-lo[0])
            mid=tuple(w*x+(1-w)*y for x,y in zip(lo,hi))
            check(mid[0]==0)
            cell(*mid)
            valid.append(mid)
        check((min(abs(p[0]) for p in valid),max(abs(p[0]) for p in valid))==interval[1])
        attained+=1
    return dict(boxes=cases,empty_boxes=empty,attained=attained,bases_per_box=len(bases))

def pop(pi,rows,g,h):
    # Enumerate all raw target triples, not just their three correlations.
    law=defaultdict(F)
    target=defaultdict(F)
    pair=defaultdict(F)
    ref=defaultdict(F)
    mu=F(0)
    menus=set()
    M=len(rows)
    for m,row in enumerate(rows):
        check(len(row)==len(pi))
        for s in PM: menus.add(tuple(s*(1 if e>=0 else -1) for e in row))
        for j,f in enumerate(row):
            for (a,b,r),v in cell(f,g,h).items():
                p=pi[j]*v/M
                law[m,a]+=p
                pair[j,m,a,r]+=p
                ref[j,m,b,r]+=p
                target[m,a,j,b]+=p
                mu+=p*a*b
    check(sum(law.values())==1 and set(law.values())=={F(1,2*M)})
    def best(m,a):
        yy=PM if a==0 else (a,)
        return max(sum(target[m,z,j,c] for z in yy for j,c in enumerate(action))
                   for action in menus)
    old=sum(best(m,a) for m in range(M) for a in PM)
    new=sum(best(m,0) for m in range(M))
    value=sum(dot(pi,[abs(v) for v in row]) for row in rows)/(2*M)
    check(old-new==value and new==F(1,2))
    return pair,ref,value,mu/2

def transfer_witness():
    pi=(F(1,6),F(1,3),F(1,2))
    src_pi=pi[::-1]
    src=((0,0,F(3,16)),)
    target=((F(1,16),F(1,16),F(1,4)),)
    worlds=[((F(0),)*3,),((F(1,16),)*3,),((F(-1,16),)*3,),target]
    sols=[pop(pi,w,F(0),F(1,2)) for w in worlds]
    check(all(q[:2]==sols[0][:2] for q in sols))
    check(sols[1][2]==sols[2][2]==F(1,32) and sols[1][3]==-sols[2][3]==F(1,32))
    check(max(abs(f-e) for f,e in zip(src[0],target[0]))==F(1,16))
    check(dot(src_pi,src[0])/2==F(1,64) and sols[-1][2]==F(5,64))
    mixed=pop(pi,((F(1,8),0,F(-1,4)),(F(-1,4),F(1,8),0)),F(0),F(1,2))
    # Unknown h, identical AR even with full linked B on the less common stratum.
    example=[]
    for f in (F(1,4),F(1,2)):
        e=cell(f,F(1,2),f)
        example.append({(x,y,r):v for (x,y,r),v in e.items() if x*r==-1})
    check(example[0]==example[1] and sum(example[0].values())==F(1,4))
    f=h=F(3,8);g=F(1,16)
    cell(f,g,h)
    variance=[(1+c*g)**2-(h+c*f)**2 for c in PM]
    check(variance[1]-variance[0]==4*(g-h*f)<0)
    return dict(observable_tables_equal=len(sols),loss_and_signed_gain=[u[2:] for u in sols],
                source_upper=F(1,64),mixed_example=mixed[2:],
                rare_only_unknown_h="same linked table at f=h=1/4 and f=h=1/2",
                conditional_variance_factors_minus_plus=variance)

def bounds(I,B):
    """Rows (source weight, target weight, drift, low abs, high abs).
    B=2*source upper. Returns twice the two target loss endpoints, primal and dual."""
    base=[min(u,max(l,d)) for a,b,d,l,u in I]
    remain=B-sum(a*max(x-d,0) for (a,b,d,l,u),x in zip(I,base))
    if remain<0: return None
    y=base[:]
    def rank(i):
        a,b,_,_,_=I[i]
        return (a==0,b/a if a else 0)
    left=remain
    for i in sorted(range(len(I)),key=rank,reverse=True):
        a,b,d,l,u=I[i]
        r=min(u-base[i],left/a) if a else u-base[i]
        y[i]+=r
        left-=a*r
    duals={}
    for price in {F(0)} | {b/a for a,b,*_ in I if a}:
        duals[price]=price*remain+sum(b*x+(u-x)*max(b-price*a,0) for (a,b,d,l,u),x in zip(I,base))
    hi=sum(b*z for (a,b,d,l,u),z in zip(I,y))
    check(hi==min(duals.values()))
    check(all(l<=z<=u for (a,b,d,l,u),z in zip(I,y)))
    check(sum(a*max(z-d,0) for (a,b,d,l,u),z in zip(I,y))<=B)
    return sum(b*l for a,b,d,l,u in I),hi,tuple(y),min(duals,key=lambda p:(duals[p],p))

def segments(I,B):
    # Each product of affine price segments is a box cut by one budget plane.
    # Its vertices have at most one coordinate off a segment endpoint.
    cuts=[sorted({l,u,min(u,max(l,d))}) for a,b,d,l,u in I]
    ans=[]
    for k,(a,b,d,l,u) in enumerate(I):
        sets=cuts[:]; sets[k]=(l,)
        for y in product(*sets):
            rest=B-sum(ai*max(z-di,0) for (ai,bi,di,li,ui),z in zip(I,y))
            if rest<0: continue
            part=sum(bi*z for (ai,bi,*_),z in zip(I,y))
            ans.append(part)
            r=min(u,max(l,d)+rest/a) if a else u
            ans.append(part+b*(r-l))
    return (min(ans),max(ans)) if ans else None

def erase(I,S):
    return tuple((a,b,d,l,l if i in S else u) for i,(a,b,d,l,u) in enumerate(I))

def designs():
    # Independent stress including zero source weights, zero budget, saturated and infeasible.
    masks=bad=0
    for t in range(25):
        a=[(3*i+t)%5 for i in range(4)]
        b=[1+(i+3*t)%7 for i in range(4)]
        d=[F(((i+1)*(t+2))%9,16) for i in range(4)]
        low=[F((t+2*i)%5,16) for i in range(4)]
        high=[l+F((t+i)%5,16) for i,l in enumerate(low)]
        rows=[(F(a[i],sum(a)),F(b[i],sum(b)),d[i] if a[i] else CAP,low[i],high[i])
              for i in range(4)]
        B=F((7*t)%17,32)
        for mask in range(16):
            I=erase(rows,[i for i in range(4) if mask>>i & 1])
            bounds1=bounds(I,B)
            bounds2=segments(I,B)
            check((bounds1[:2] if bounds1 else None)==bounds2,t,mask,bounds1,bounds2)
            masks+=1;bad+=int(bounds1 is None)
    return dict(masks=masks,infeasible=bad)


def best_by_units(I,B,parts):
    ans=[]
    for k in range(len(parts)+1):
        all_k=[]
        for labels in combinations(range(len(parts)),k):
            S=sorted(i for t in labels for i in parts[t])
            J=erase(I,S)
            l,u,y,p=bounds(J,B)
            check((l,u)==segments(J,B))
            all_k.append(((u-l)/2,S,y,p))
        width,S,y,p=min(all_k)
        ans.append(dict(k=k,calibrated_cells_1_based=[i+1 for i in S],width=width,
                        primal_of_residual=y,dual_price=p))
    return ans

def canonical(v):
    t=next((x for x in v if x),0)
    return tuple(F(x,t) for x in v) if t else None

def audit3(I,B,mixed=False):
    # Tiny independent LP: classes are 3 physical cells. Fallback transcript
    # is the *same* lowest-magnitude world before every adaptive contrast.
    # Inspect all one- and two-row zero fibres from {-1,0,1}^3 (up to line/plane).
    un=best_by_units(I,B,[(0,),(1,2)] if mixed else [(0,),(1,),(2,)])
    per=best_by_units(I,B,[(0,),(1,),(2,)])
    b=[x[1] for x in I]
    rowset={v for u in product((-1,0,1),repeat=3) if (v:=canonical(u))}
    rowset.add(canonical((b[0],0,0)))
    if mixed: rowset.add(canonical((0,b[1],b[2])))
    planes={}
    for u,v in combinations(sorted(rowset),2):
        n=canonical(cross(u,v))
        if n is not None: planes[n]=(u,v)
    # v_i are deviations from lowest magnitude, absorb any known minus sign
    # into the coefficient. Directed cells (1,2) have v_i>=0 only.
    faces=[]
    for i,(a,t,d,l,u) in enumerate(I):
        e=tuple(int(j==i) for j in range(3))
        faces.extend([(e,u-l),(tuple(-v for v in e),F(0))])
    for mask in range(1,8):
        ids=[i for i in range(3) if mask>>i&1]
        faces.append((tuple(a*int(i in ids) for i,(a,*_) in enumerate(I)),
                      B+sum(I[i][0]*(I[i][2]-I[i][3]) for i in ids)))
    orthants=[(s,1,1) for s in PM] if mixed else list(product(PM,repeat=3))
    def ker(A):
        best=F(0)
        for sign in orthants:
            eq=[(tuple(x*y for x,y in zip(u,sign)),F(0)) for u in A]
            for choice in combinations(faces,3-len(A)):
                rows=eq+list(choice)
                z=vertex3([x for x,r in rows],[r for x,r in rows])
                if z is None or any(dot(v,z)>r for v,r in faces): continue
                check(all(dot(v,z)==0 for v,r in eq))
                best=max(best,dot(b,z)/2)
        return best
    for_k={}
    for k,mats in [(1,[(v,) for v in rowset]),(2,list(planes.values()))]:
        vals=[ker(A) for A in mats]
        check(min(vals)==un[k]["width"],k,min(vals),un[k])
        for_k[k]=dict(distinct_kernels=len(mats),min_zero_fibre=min(vals),max_zero_fibre=max(vals))
    return dict(rows=I,source_budget=B,units=un,individual=per,adaptive_zero_fibre=for_k)

def exact_cases():
    a=(F(1,2),F(1,3),F(1,6)); b=a[::-1]
    I=[(x,y,F(1,16),F(0),F(1,4)) for x,y in zip(a,b)]
    main=audit3(I,F(1,32))
    check([r["width"] for r in main["units"]]==[F(5,64),F(1,32),F(1,96),0])
    # Mixed sign case: g=0,h=1/2 for first; g=1/2,h=+/-1/2 for others.
    # Verify that the physical amplitude constraints in the LP really are available.
    g=(F(0),F(1,2),F(1,2)); h=(F(1,2),F(1,2),F(-1,2))
    drift=(F(1,16),F(1,4),F(1,4))
    rows=[]
    for i,(x,y) in enumerate(zip(a,b)):
        signed,(l,u)=projected([g[i]]*2,[h[i]]*2)
        check(signed==[(-F(1,4),F(1,4)),(F(1,4),F(1,2)),(-F(1,2),-F(1,4))][i])
        for f in signed: cell(f,g[i],h[i])
        rows.append((x,y,drift[i],l,u))
    mixed=audit3(rows,F(1,16),True)
    return dict(shift=main,directed=mixed)

def asym():
    a,b=F(1,16),F(1,4)
    check(projected((F(19,32),)*2,(F(3,32),)*2)==((-a,b),(0,b)))
    grid=[F(k,64) for k in range(-4,17)]
    stats=defaultdict(list)
    for x,y in product(grid,repeat=2):
        stats[x+y].append((abs(x)+abs(y))/4)
    check(max(max(z)-min(z) for z in stats.values())==F(1,32))
    check(b/4==F(1,16))
    probes=0
    for u,v in product(range(-17,18),repeat=2):
        den=abs(u)+abs(v)
        t=min(b,2*a)/den if den else 0
        x,y=(v*t,-u*t) if den else (min(b,2*a),F(0))
        if x+y<0: x,y=-x,-y
        check(-a<=x<=b and -a<=y<=b and u*x+v*y==0 and (abs(x)+abs(y))/4==F(1,32))
        probes+=1
    return dict(lower_witnesses=probes,sum_grid=len(grid)**2,mix_width=F(1,32),axis_width=F(1,16))

def state_scores(g,h,f,c,d):
    p=(1+d*(h+c*f)/(1+c*g))/2
    y=c*((1+c*g)*d-h)
    v=(1+c*g)**2-(h+c*f)**2
    derivative=c*d/(2*(1+c*g))
    check(p>0 and v>0 and p*(y-f)==v*derivative)
    return p,y,v,(y-f)/v

def gold_audit(g,h,x,beta,rho,r,direction,grid,value):
    # Two cells. Compare all deterministic two-label trees when only paid signs
    # condition the next action. A continuous seed gives a mixture of such trees.
    check(sum(r)==1 and all(p>0 for p in r))
    queries=list(product(range(2),PM))
    totals=[]
    single={}
    for i,c in queries:
        z=[]
        for d in PM:
            p,y,v,score=state_scores(g[i],h[i],x[i],c,d)
            z.append((p,score*direction[i]))
        check(sum(p*t for p,t in z)==0)
        single[i,c]=sum(p*t*t for p,t in z)
    cap=max(single.values())
    check(dot(beta,direction)**2==cap*value)
    for first,left,right in product(queries,repeat=3):
        info=path_score=prob=0
        for d,e in product(PM,repeat=2):
            P=F(1)
            S=F(0)
            for (i,c),j in [(first,d),(left if d==-1 else right,e)]:
                p,y,v,s=state_scores(g[i],h[i],x[i],c,j)
                P*=p
                S+=s*direction[i]
            info+=P*S*S
            path_score+=P*S
            prob+=P
        check(prob==1 and path_score==0 and info<=2*cap)
        totals.append(info)
    check(max(totals)==2*cap)
    def receipt(f):
        target=dot(beta,f)
        center=dot(beta,x)
        rows=[]
        for i,c in queries:
            w=r[i]*(rho[i] if c>0 else 1-rho[i])
            for d in PM:
                p,y,v,s=state_scores(g[i],h[i],f[i],c,d)
                rows.append((p*w,center+beta[i]*(y-x[i])/r[i],beta[i]*y/r[i]))
        check(sum(row[0] for row in rows)==1)
        for k in (1,2): check(sum(row[0]*row[k] for row in rows)==target)
        return [sum(row[0]*(row[k]-target)**2 for row in rows) for k in (1,2)]
    observed=[receipt(f)[0] for f in grid]
    z,u=receipt(x)
    check(z==value==max(observed) and u>=value)
    check(all(0<=p<=1 for p in rho))
    return dict(total_two_label_trees=len(totals),max_info_per_label=cap,active_information=sorted(single.values()),
                supports=len(observed),worst_at=x,centered_variance=z,uncentered_at_worst=u,
                excess_of_uncentered=u-z,sampling_probability=r,p_agree_given_cell=rho)

def gold():
    # Coupled case. Source bound excludes putting both cells at magnitude 1/2.
    g=(F(1,2),F(1,2))
    h=(F(1,2),F(-1,2))
    beta=(F(1,4),F(-1,4))
    x=(F(3,8),F(-3,8))
    grid=[(F(i,64),F(-j,64)) for i,j in product(range(16,33),repeat=2) if i+j<=48]
    for f in grid:
        for i in range(2):
            cell(f[i],g[i],h[i])
    coupled=gold_audit(g,h,x,beta,(0,0),(F(1,2),F(1,2)),(1,-1),grid,F(15,256))
    # Independent box. Here q=4/5; choose a rational crossing
    # giving exact square roots with both strata active. The first lower
    # endpoint must still be positive on this box.
    g=(F(3,13),F(1,2))
    h=(F(3,5),F(1,2))
    beta=(F(1,4),F(1,4))
    x=(F(5,13),F(1,2))
    # q=4/5 in this box only. Verify all joint atoms directly.
    q=F(4,5)
    grid=[(F(i,65),F(j,40)) for i,j in product(range(2,29),range(8,21))]
    for f in grid:
        for i in range(2):
            atoms=[(1+a*b*f[i]+a*r*g[i]+b*r*h[i])/8 for a,b,r in product(PM,repeat=3)]
            check(sum(atoms)==1 and min(atoms)>=(1-q)/8)
    box=gold_audit(g,h,x,beta,(F(7,39),0),(F(96,161),F(65,161)),
                   (F(48,65),F(1,2)),grid,F(161,520)**2)
    check(box["excess_of_uncentered"]>0)
    return dict(box=box,coupled=coupled)

if __name__=="__main__":
    result=dict(exact_projection=vertex_projection(),heldout=transfer_witness(),budget_lp=designs(),
                calibration=exact_cases(),asymmetric=asym(),gold=gold())
    print(json.dumps(result,ensure_ascii=True,sort_keys=True,indent=2,default=str))
