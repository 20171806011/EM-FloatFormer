"""Exact finite checks for the ranked common-update result (Python 3.10+)."""
from fractions import Fraction as Q
from itertools import combinations, product
from json import dumps
from random import Random

if not __debug__:
    raise SystemExit("enable assertions")

B=(0,1)
PI=Q(5,16)


def spec(w,k):
    assert 1<=k<w
    n=min(2*k,w)
    g,r=divmod(w-1,k)
    ell=g+int(r>0)
    u,v=(n-1).bit_length(),(g-1).bit_length()
    common=1<<(1+u+v)
    L=common*(2 if r else 1)
    assert g>=1 and k*g+r+1==w and n>k and ell+1<=w and L<=32*w
    def tags(a):
        priv=tuple(1+(a<<1)+(b<<(1+u)) for b in range(g))
        return priv+((common+((a%r)<<1),) if r else ())
    f=tuple(tags(a) for a in range(n))
    assert len({b for t in f for b in t})==n*g+r
    return n,g,r,ell,L,common,f


def bit(m,z):
    return (m>>z)&1


def parity(m,z):
    return (m&z).bit_count()&1


def flip(a,r,common,z):
    x=z^(parity(a<<1,z))
    return x ^ (common*parity((a%r)<<1,z) if r else 0)


def delta(t):
    return (8+3*t-t*t)/32


def base(t):
    return (3+4*t)/16


def best(t):
    return (32-3*t+t*t)/128,(1+t)/4


def slope(t):
    return (3-2*t)/32


def hot_rows(t,masks,z):
    return tuple(Q(1,2)+delta(t)*(2*parity(m,z)-1) for m in masks)


def phys(t,masks,z):
    # Probability mass of the pilot symbols and T=1 conditional on z,
    # here written as (pilot mass, probability T=1 given that pilot).
    v=hot_rows(t,masks,z)
    cold=Q(1,4)-sum(x-Q(1,2) for x in v)/(3*len(v))
    return ((Q(3,4),cold),)+tuple((Q(1,4*len(v)),x) for x in v)


def worlds(masks):
    # Sample T,Z and every potential pilot BEFORE either action.
    # Just the width-two case here.
    assert len(masks)==2
    out={}
    for t,z,y in product(B,range(4),product(B,repeat=2)):
        prior=PI if t else 1-PI
        prob=prior/4
        for a in B:
            q,p=phys(Q(a),masks[a],z)[y[a]]
            prob*=q*(p if t else 1-p)/prior
        out[t,z,y]=prob
    assert min(out.values())>0 and sum(out.values())==1
    return out


def integer(x):
    assert x.denominator==1
    return int(x)


def binary(masks):
    # Raw complete machines, including noninjective entrance, both
    # writes and final decoder. No assumption that a held-off receipt
    # is always answered with the better constant.
    law=worlds(masks)
    labels=tuple(product(B,repeat=2))
    jobs=tuple(product(B,repeat=1))+tuple(product(B,repeat=4))
    atom={}
    for a,d,g in product(B,labels,product(jobs,repeat=2)):
        risk=fee=alt=0
        for (t,z,y),p in law.items():
            word=g[y[a]]
            paid=len(word)>1
            terminal=word[z if paid else 0]
            risk+=p*(d[terminal]!=t)
            fee+=p*(base(Q(a))+Q(1,4)*paid)
            alt+=p*(Q(1,4)+Q(1,8**(2-a))+Q(1,64)*paid)
        atom[a,d,g]=integer(risk*512),integer(fee*512),integer(alt*512)
    all_scores=set()
    alt_scores=set()
    count=0
    for d,bank in product(labels,product(jobs,repeat=2)):
        val={(a,gate):atom[a,d,tuple(bank[i] for i in gate)]
             for a,gate in product(B,labels)}
        for acts,write in product(labels,product(labels,repeat=2)):
            pair=tuple(val[acts[i],write[i]] for i in B)
            for entry in labels:
                x,y=pair[entry[0]],pair[entry[1]]
                all_scores.add(x[:2]+y[:2])
                alt_scores.add((x[0],x[2],y[0],y[2]))
                count+=1
    assert count==331776
    need=(128,128,120,256)
    diff={tuple(x-y for x,y in zip(point,need,strict=True)) for point in all_scores}
    det=min(max((0,)+v) for v in diff)
    val=min(4*lo_r+lo_c+12*hi_r for lo_r,lo_c,hi_r,hi_c in diff)
    costs=[Q(r-128)+Q(c-138,4)+Q(h-120)+Q(d-194,32) for r,c,h,d in alt_scores]
    if masks[0]==masks[1]:
        assert min(costs)==0 and (128,138,120,194) in alt_scores
    else:
        assert min(costs)>=2
    return all_scores,dict(atoms=len(law),machines=count,score_arrays=len(all_scores),
        geometric_arrays=len(alt_scores),geometric_min_pair_price_gap=str(min(costs)/512),
        det=str(Q(det,512)),dual=str(Q(val,17*512)))

def tiny_check():
    n,g,r,ell,L,common,masks=spec(2,1)
    A,sa=binary((masks[0],)*2)
    B,sb=binary(masks)
    assert {s[:2] for s in A}=={s[:2] for s in B}
    stop=(160,96)
    low,high=(128,128),(120,256)
    points=(stop,low,high)
    for data in (A,B):
        for p in data:
            assert any(r<=p[0] and c<=p[1] for r,c in points)
            assert any(r<=p[2] and c<=p[3] for r,c in points)
        for x,y in product(points,repeat=2):
            assert ((x+y) in data)==(data is A or {x,y}!={low,high})
    assert sb['dual']=='3/272' and sb['det']=='1/64'
    assert min(max(0,r-128,h-120) for r,c,h,d in B if c<=128 and d<=256)==8
    choices=(low+low,high+high,stop+high)
    assert set(choices)<=B
    target=low+high
    for weights,eps,ex in [((60,8,17),Q(3,272),False),((15,1,4),Q(3,256),True)]:
        avg=tuple((Q(sum(a*b for a,b in zip(weights,c)),sum(weights))-m)/512
                  for c,m in zip(zip(*choices),target))
        assert max(avg)==eps
        if ex:
            assert max(avg[1::2])<=0
    for r,c,h,d in B:
        assert 4*r+c+12*h>=272*8
        assert h>=16*8 or 4*r+c>=92*8
    return dict(G=sa,F=sb,single_rows=len({s[:2] for s in A}),
                strict_budget_public='3/256',strict_budget_det='1/64',
                public_mix=[60,8,17],strict_budget_mix=[15,1,4])


def finite_checks(w,k):
    n,g,r,ell,L,common,f=spec(w,k)
    all_ids=sorted({v for row in f for v in row})
    patterns={v:sum(parity(v,z)<<z for z in range(L)) for v in all_ids}
    assert all(mask.bit_count()*2==L for mask in patterns.values())
    assert all((a^b).bit_count()*2==L for a,b in combinations(patterns.values(),2))
    for a,row in enumerate(f):
        t=Q(a,n-1)
        assert len(row)==ell and len(set(row))==ell
        assert {flip(a,r,common,z) for z in range(L)}==set(range(L))
        risk=fee=skip=0
        for z in range(L):
            terms=phys(t,row,z)
            assert terms==phys(t,f[0],flip(a,r,common,z))
            assert sum(x*y for x,y in terms)==PI
            for bit_ in B:
                cond=tuple(x*(y if bit_ else 1-y)/(PI if bit_ else 1-PI) for x,y in terms)
                assert all(0<t<1 for t in cond) and sum(cond)==1
            for j,(q,p) in enumerate(terms):
                assert 0<q<1 and 0<p<1
                if j==0:
                    assert Q(7,48)<=p<=Q(17,48)
                else:
                    assert (p>Q(1,2))==bool(parity(row[j-1],z))
                risk+=q*min(p,1-p)/L
                fee+=q*(base(t)+Q(j!=0,4))/L
                skip+=q*p/L
        assert (risk,fee)==best(t) and skip==PI
        for b in range(n):
            u=Q(b,n-1)
            x,y=best(u)
            assert x+slope(t)*y-(risk+slope(t)*fee)==(t-u)**2/128
    extra=Q(1,8**n)
    step=Q(1,128*(n-1))
    for i in range(n):
        h=Q(1,8**(n-i))
        price=step/(2*h)
        assert 0<extra<=h and Q(1,4)+h+extra<1 and price*extra<=Q(1,256)
        for j in range(n):
            gap=best(Q(j,n-1))[0]-best(Q(i,n-1))[0]+price*(Q(1,8**(n-j))-h)
            assert (gap==0 if i==j else gap>=step/2)
    h=(k+1)//2
    assert Q(w-k,(w-h)*h)<=4*Q(w-k,w*k)
    assert step/8>=Q(1,2048*k)
    # For k entrances, all patterns that could be needed at once fit;
    # wrong guesses and extra paid idle moves need not be imitated.
    subsets=0
    for js in combinations(range(n),k):
        need=set().union(*(set(f[j]) for j in js))
        assert len(need)+1<=w
        subsets+=1
    # Any BUY function is near at most one ID. Pad partial coverage to
    # w-1 IDs. The all-BUY case has a separate, stronger idle penalty.
    total=0
    min_aggregate=n*ell
    min_peak=ell
    for hit in combinations(all_ids,w-1):
        which=set(hit)
        missed=tuple(sum(v not in which for v in row) for row in f)
        assert sum(missed)>=g*(n-k)
        assert 4*w*sum(missed)>=n*ell*(w-k)
        assert 4*max(missed)>=ell
        min_aggregate=min(min_aggregate,sum(missed))
        min_peak=min(min_peak,max(missed))
        total+=1
    return dict(ordered_price_pairs=n*n,W=w,k=k,n=n,g=g,r=r,ell=ell,alphabet=L,
                proper_subsets=subsets,dictionaries=total,
                min_missed=min_aggregate,min_peak=min_peak)


def two_dimensional(rows,h):
    # rows ordered as (risk,charge), choose representatives by risk bins
    # for deterministic remapping with no charge increase.
    buckets={}
    for i,(r,c) in enumerate(rows):
        j=min(h-1,int(r*h))
        if j not in buckets or c<rows[buckets[j]][1]:
            buckets[j]=i
    for r,c in rows:
        j=min(h-1,int(r*h))
        a,b=rows[buckets[j]]
        assert a<=r+Q(1,h) and b<=c
    assert len(buckets)<=h


def price_net(rows,h):
    # Build the descending convex Pareto chain in (cost,risk).
    # The first elements of each triple are ordered coordinates.
    out=[]
    for x,y,i in sorted((c,r,i) for i,(r,c) in enumerate(rows)):
        if out and out[-1][1]<=y:
            continue
        while len(out)>=2:
            a,b,_=out[-2]
            u,v,_=out[-1]
            if (v-b)*(x-u)<(y-v)*(u-a):
                break
            out.pop()
        out.append((x,y,i))
    if h==1:
        return [out[0][2]],Q(1)
    if len(out)<=h:
        selected=out
        bound=Q(0)
    else:
        m=(h+1)//3
        s=[x+1-y for x,y,i in out]
        angles=[(out[i+1][0]-out[i][0])/(s[i+1]-s[i]) for i in range(len(out)-1)]
        assert all(a<b for a,b in zip(angles,angles[1:]))
        selected={0,len(out)-1}
        for z in range(1,m):
            pos=Q(2*z,m)
            idx=next((j for j,t in enumerate(s) if t>=pos),None)
            if idx is not None:
                selected.add(idx)
                if idx>0 and s[idx]!=pos:
                    selected.add(idx-1)
            vtx=next((j for j,t in enumerate(angles) if t>=Q(z,m)),None)
            if vtx is not None:
                selected.add(vtx)
        assert len(selected)<=3*m-1<=h
        selected=[out[j] for j in sorted(selected)]
        bound=Q(1,2*m*m)
        assert bound<=Q(8,h*h)
    # Check each arbitrary row, not only the vertices. It suffices to
    # minimize the risk at a charge not exceeding the row's charge+bound.
    for risk,charge in rows:
        t=charge+bound
        assert t>=selected[0][0]
        if t>=selected[-1][0]:
            y=selected[-1][1]
        else:
            j=max(i for i,(x,y,a) in enumerate(selected) if x<=t)
            a,b,_=selected[j]
            u,v,_=selected[j+1]
            y=b+(v-b)*(t-a)/(u-a)
        assert y<=risk+bound
    return [z[2] for z in selected],bound


def planar_checks():
    rng=Random(177)
    w=41
    data=[
        [best(Q(i,w-1)) for i in range(w)],
        [(Q(i,w-1)**2,Q(w-1-i,w-1)**2) for i in range(w)],
        [(Q(w-1-i,w-1),Q(2**i,2**(w-1))) for i in range(w)],
        [(Q(0),Q(1))]*w]
    data.extend([[(Q(rng.randrange(w),w),Q(rng.randrange(w),w))
                   for _ in range(w)] for _ in range(4)])
    records=0
    for rows in data:
        for k in range(1,w):
            two_dimensional(rows,k)
            selected,b=price_net(rows,max(1,k//2))
            used=len(selected)
            assert used<=k and len(set(selected))==used
            # A cyclic padding schedule. Test the number of exclusions
            # for each original slot, regardless of duplicate profiles.
            remaining=[i for i in range(w) if i not in selected]
            z=len(remaining)
            missing=[0]*w
            for t in range(z):
                panel=set(selected)|{remaining[(t+j)%z] for j in range(k-used)}
                assert len(panel)==k
                for i in range(w):
                    missing[i]+=int(i not in panel)
            assert all(missing[i]==(0 if i in selected else w-k) for i in range(w))
            assert b*Q(w-k,z)<=100*Q(w-k,w*k*k)
            records+=1
    return records


if __name__=='__main__':
    results=[finite_checks(w,k) for w in range(2,9) for k in range(1,w)]
    print(dumps(dict(two=tiny_check(),geometry=results,planar=planar_checks(),
                     price_pairs=sum(q['ordered_price_pairs'] for q in results),
                     subsets=sum(q['proper_subsets'] for q in results),
                     dictionaries=sum(q['dictionaries'] for q in results)),
                sort_keys=True,indent=2))
