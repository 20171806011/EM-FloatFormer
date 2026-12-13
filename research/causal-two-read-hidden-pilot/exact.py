"""Offline rational cross-checks. No Lean import. Python 3.10+, no third-party packages."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache
from hashlib import sha256
import json
if not __debug__:
    raise RuntimeError('Assertions required')
SIG=(-1,1)
STATES=tuple(product(SIG,repeat=2))
G=(Q(0),Q(1,4),Q(511,1024),Q(1,2),Q(513,1024),Q(3,4),Q(31,32),Q(4095,4096))
ONE=Q(1)

def quoted(mode,m,k,l,g):
    if k==1:return Q(0)
    if m==1:return g
    if k==2:return ONE
    if k>=4:return Q(2) if mode and m>=4 else 1+g
    if mode and m>=4:return Q(3,2)
    if mode and m==3 and l>=5:return max(ONE,3*g/(1+g))
    return max(ONE,Q(1,2)+g)

def compiler(mode,m,k,l,g):
    # All later stages are blind to h,c except as encoded in these maps.
    if k==1: plan='fixed'
    elif m==1: plan='blind'
    elif k==2:plan='history'
    elif k>=4: plan='full' if mode and m>=4 else ('full_pilot' if g else 'history')
    elif mode and m>=4:plan='all_three'
    elif g<=Q(1,2):plan='history'
    elif mode and m==3 and l>=5:plan='diagonal'
    else:plan='three_pilot'
    def encode(h,c):
        if plan in ('blind','fixed'):return 0
        if plan in ('full','all_three'):return (h,c)
        if plan=='diagonal':return h if h==c else 0
        return h
    E={s:encode(*s) for s in STATES}
    if not mode:
        assert all(E[h,-1]==E[h,1] for h in SIG)
    def wire(old,z,b):
        if plan=='fixed':return 1,Q(0)
        if plan=='blind':return (b*z if g else 1),Q(0)
        if plan=='history':return 1,Q(old*z)
        if plan in ('full','all_three'):h,c=old
        elif plan=='diagonal':
            h,c=(old,old) if old else (-b,b)
        else:h,c=old,b
        a=c*z
        if a==1 or plan in ('full','full_pilot'):return a,Q(h*z)
        return -1,(3*(1-g)/(1+g) if plan=='diagonal' else Q(0))
    J={(old,z,b):wire(old,z,b) for old in set(E.values()) for z,b in STATES}
    if not g:
        assert all(J[o,z,1]==J[o,z,-1] for o in set(E.values()) for z in SIG)
    def answer(j,y):
        u=j[1]
        if abs(u)==1:return u,y
        assert 0<=u<1
        return (ONE if y>0 else 2*u-1),y
    D={(j,y):answer(j,y) for j in set(J.values()) for y in SIG}
    assert len(set(E.values()))<=m and len(set(J.values()))<=k and len(set(D.values()))<=l
    assert all(-1<=u<=1 and -1<=v<=1 for u,v in D.values())
    return E,J,D,plan

@lru_cache(None)
def raw(h,c,g,branch):
    """Start with fair T,V; no posterior or triangle formula is used here."""
    mass=r1=r2=Q(0)
    for T,V,z,b,y in product(SIG,repeat=5):
        a,answers=branch[2*(z>0)+(b>0)]
        u,v=answers[int(y>0)]
        pz=Q(2+z*T,4)
        pb=(1+b*c*g)/2
        py=Q(4+y*V*(2+c*a*T),8)
        assert 0<pz<1 and 0<pb<1 and 0<py<1
        prob=pz*pb*py/4
        mass+=prob
        r1+=prob*abs(h*T-u)/2
        r2+=prob*abs(V-v)/2
    assert mass==1
    return 6-20*(r1+4*r2)/5

def measure(table,h,c,g):
    E,J,D,_=table
    jj=[J[E[h,c],z,b] for z,b in STATES]
    key=tuple((j[0],tuple(D[j,y] for y in SIG)) for j in jj)
    return raw(h,c,g,key)

def witness_checks():
    rows=[]
    out=[]
    for g in G:
        scores={}
        for mode,m,k,l in product((0,1),range(1,5),range(1,5),(4,5,6)):
            table=compiler(mode,m,k,l,g)
            gains=[measure(table,h,c,g) for h,c in STATES]
            target=quoted(mode,m,k,l,g)
            assert min(gains)==target,(mode,m,k,l,g,table[-1],gains,target)
            scores[mode,m,k,l]=target
            if m==k==4:
                assert all(w==(2 if mode else 1+g) for w in gains)
            if table[-1]=='history':
                assert all(w==1 for w in gains)
            if table[-1]=='diagonal':
                assert set(gains)=={3*g/(1+g)}
                assert list(map(lambda d:len(set(d.values())),table[:3]))==[3,3,5]
            rows.append([str(g),mode,m,k,l,table[-1],*map(str,gains)])
        for key,w in scores.items():
            for pos in range(4):
                nxt=key[:pos]+(key[pos]+1,)+key[pos+1:]
                if nxt in scores:assert scores[nxt]>=w
        if out:
            assert all(w>=prev[key] for key,w in scores.items())
        prev=scores
        out.append(dict(g=str(g),blind_full=str(scores[0,4,4,5]),informed=str(scores[1,4,4,5]),
                        H3=str(scores[0,3,3,5]),HC334=str(scores[1,3,3,4]),HC335=str(scores[1,3,3,5]),
                        HC435=str(scores[1,4,3,5]),HC345=str(scores[1,3,4,5])))
    return dict(packets=len(rows),states=4*len(rows),raw_latent_cells=4*32*len(rows),
        distinct_latent_cells=32*raw.cache_info().currsize,
        digest=sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),values=out)

def partitions(seq):
    if not seq:yield ();return
    z,*tail=seq
    for rest in partitions(tail):
        yield ((z,),)+rest
        for i in range(len(rest)):
            yield rest[:i]+((z,)+rest[i],)+rest[i+1:]

def upper_scan(g):
    """Continuous x, deterministic choices; independent of the dual inequality.
    Slot relaxation (u,a)=(1,1),(-1,1),(1-2x,-1); 0<=x<=1.
    The third row's interpolation is NOT a discrete grid. Min/max envelopes
    can switch only where two affine functions coincide.
    """
    # (constant, slope, action)
    labels=[(1,0,1),(-1,0,1),(1,-2,-1)]
    d=sorted({tuple(Q(v-w,2) for v,w in zip(i,j)) for i,j in product(labels,repeat=2)})
    assert len(d)==7
    policies=list(product(d,repeat=2))
    def line(s,choice):
        h,c=s
        return tuple(sum((1+g*b*c)/2*(h*du[i]+(c*du[2] if not i else 0))
                 for b,du in zip(SIG,choice)) for i in range(2))
    lines=[[line(s,policy) for policy in policies] for s in STATES]
    unique=sorted({v for row in lines for v in row})
    knots={Q(0),Q(1)}
    for (v,dv),(w,dw) in combinations(unique,2):
        if dv!=dw:
            x=(v-w)/(dw-dv)
            if 0<x<1:knots.add(x)
    parts=list(partitions(range(4)))
    assert len(parts)==15
    groups=set(cell for part in parts for cell in part)
    assert len(groups)==15
    best={part:Q(-10) for part in parts}
    hits={part:[] for part in parts}
    for x in sorted(knots):
        mat=[[v+dv*x for v,dv in row] for row in lines]
        caps={group:max(min(mat[i][p] for i in group) for p in range(49)) for group in groups}
        for part in parts:
            w=min(caps[group] for group in part)
            if w>best[part]:
                best[part]=w
                hits[part]=[]
            if w==best[part]:hits[part].append(x)
    bycap=[max(w for part,w in best.items() if len(part)<=m) for m in range(1,5)]
    h_only=best[((0,1),(2,3))]
    assert h_only==quoted(False,2,3,5,g)
    assert bycap==[quoted(True,m,3,5,g) for m in range(1,5)],(g,bycap)
    optimal=[part for part,w in best.items() if len(part)<=3 and w==bycap[2]]
    levels=[]
    if Q(1,2)<g<1:
        assert len(optimal)==2 and all(any(len(group)==2 and sum(group)==3 for group in part)
                                        for part in optimal)
        for part in optimal:
            assert len(hits[part])==1
            t=1-2*hits[part][0]
            assert t==(-1 if (0,3) in part else 1)*3*(1-g)/(1+g)
            levels.append(str(t))
    return dict(midpoints=levels,g=str(g),lines=len(unique),knots=len(knots),partitions=15,all_old=list(map(str,bycap)),
                best_M3=optimal if Q(1,2)<g else 'no strict gain')

def four_outputs():
    # Discrete incidence certificate. Strictly ordered means must be produced by three distinct
    # pairs. With disjoint signs a gap >1 would force coordinatewise strict domination in both
    # columns. The third row would then use only those extremes.
    split=distinct=checks=0
    for labels in product(range(4),repeat=6):
        rows=list(zip(labels[::2],labels[1::2]))
        if set(labels[::2])&set(labels[1::2]):continue
        split+=1
        if len(set(rows))<3:continue
        distinct+=1
        for l,m,r in (rows,rows[::-1]):
            if l[0]!=m[0] and l[1]!=m[1]:
                assert r[0] in (l[0],m[0]) and r[1] in (l[1],m[1])
                checks+=1
    return dict(assignments=4**6,sign_separated=split,distinct_pairs=distinct,wide_gap_obstructions=checks)

def private_last_write():
    # Only D gets a coin; the same E and J, D has exactly four possible outputs.
    # Compute from primitive kernel and both branches of that *last* Bernoulli draw.
    records=[]
    for g in G:
        E,J,_,_=compiler(True,3,3,5,g)
        for h,c in STATES:
            risk=mass=Q(0)
            for T,V,z,b,y,s in product(SIG,repeat=6):
                a,t=J[E[h,c],z,b]
                coin=(1+s*t)/2
                assert 0<=coin<=1
                p=Q(2+z*T,4)*(1+b*c*g)/2*Q(4+y*V*(2+c*a*T),8)/4*coin
                mass+=p
                risk+=p*Q(abs(h*T-s)+4*abs(V-y),10)
            assert mass==1
            assert 6-20*risk==quoted(True,3,3,5,g)
            records.append([str(g),h,c,str(risk)])
    return dict(states=len(records),branches=64*len(records),
                digest=sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest())

if __name__=='__main__':
    result=dict(witnesses=witness_checks(),independent_relaxation=[upper_scan(g) for g in G],
                four_last=four_outputs(),private_last=private_last_write())
    print(json.dumps(result,sort_keys=True,indent=2))
