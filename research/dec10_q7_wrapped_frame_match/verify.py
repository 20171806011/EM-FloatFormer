"""Exact arithmetic audit: periodic transmitter and interval-slope receiver clocks."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import ceil, floor
import json
import random

@dataclass(frozen=True)
class Rx:
    clock_min: F
    clock_max: F
    anchors: tuple  # (receiver time, lower master time, upper master time)
    packets: tuple  # (receiver time, original residue, master-time inversion radius)

@dataclass(frozen=True)
class Case:
    period: F
    modulus: int
    nlo: int
    nhi: int
    radios: tuple
    equal: tuple = () # sourced externally; observation identities as (receiver, ordinal)

def names(c):
    return [None]+[(r,i) for r,rx in enumerate(c.radios) for i in range(len(rx.packets))]

def residue(c, x):
    r,i = x
    return c.radios[r].packets[i][1]

def allowed_counts(c,x):
    return range(ceil(F(c.nlo-residue(c,x),c.modulus)),
                 floor(F(c.nhi-residue(c,x),c.modulus))+1)

def clock_edges(c):
    # d[u,v] means q[v] - q[u] <= d[u,v]. The None node pins origin.
    ns=names(c)
    edges={x:{y:(0 if x==y else None) for y in ns} for x in ns}
    def impose(x,y,bound):
        if edges[x][y] is None or bound < edges[x][y]:
            edges[x][y]=bound
    T=c.period*c.modulus
    assert c.period>0 and c.modulus>0 and c.nlo<=c.nhi
    for x in ns[1:]:
        assert 0<=residue(c,x)<c.modulus
        span=allowed_counts(c,x)
        impose(None,x,span.stop-1)
        impose(x,None,-span.start)
    for ri, rx in enumerate(c.radios):
        assert 0<rx.clock_min<=rx.clock_max
        assert all(a[0]<b[0] for a,b in zip(rx.packets,rx.packets[1:]))
        assert all(l<=u for _,l,u in rx.anchors)
        assert all(e>=0 for _,_,e in rx.packets)
        points = [(None,z,l,u) for z,l,u in rx.anchors]
        for i,(z,h,e) in enumerate(rx.packets):
            points.append(((ri,i),z,c.period*h-e,c.period*h+e))
        for i,zi,Li,Ui in points:
            for j,zj,Lj,Uj in points:
                slope=rx.clock_min if zi<=zj else rx.clock_max
                impose(j,i,floor((Uj-Li-slope*(zj-zi))/T))
        for j in range(1,len(rx.packets)):
            i=j-1
            x,y=(ri,i),(ri,j)
            lo=ceil(F(1-(residue(c,y)-residue(c,x)),c.modulus))
            impose(y,x,-lo)
    for x,y in c.equal:
        assert residue(c,x)==residue(c,y)
        impose(x,y,0); impose(y,x,0)
    return edges

def closure(c):
    d=clock_edges(c)
    ns=list(d)
    for k in ns:
        for i in ns:
            if d[i][k] is None: continue
            for j in ns:
                if d[k][j] is None: continue
                z=d[i][k]+d[k][j]
                if d[i][j] is None or z<d[i][j]:
                    d[i][j]=z
    if any(d[i][i]<0 for i in ns): return None
    assert all(d[i][j] is not None for i in ns for j in ns)
    return d

def independent_clock_feasible(rx, boxes):
    # Always propagate the entire reachable continuous interval from oldest to newest;
    # doesn't call the all-pairs inequalities, rounding or integer closure.
    other=list(rx.anchors)+boxes
    if not other: return True
    prev,lo,hi=sorted(other)[0]
    for z,L,U in sorted(other)[1:]:
        dt=z-prev
        lo,hi=max(L,lo+rx.clock_min*dt),min(U,hi+rx.clock_max*dt)
        if lo>hi: return False
        prev=z
    return lo<=hi

def physically_possible(c,q):
    for ri,rx in enumerate(c.radios):
        sends=[h+c.modulus*q[ri,i] for i,(z,h,e) in enumerate(rx.packets)]
        if not all(c.nlo<=n<=c.nhi for n in sends): return False
        if any(a>=b for a,b in zip(sends,sends[1:])): return False
        bands=[(z,c.period*n-e,c.period*n+e) for (z,h,e),n in zip(rx.packets,sends)]
        if not independent_clock_feasible(rx,bands): return False
    return all(q[a]==q[b] for a,b in c.equal)

def all_worlds(c):
    xs=names(c)[1:]
    for p in product(*(allowed_counts(c,x) for x in xs)):
        q=dict(zip(xs,p))
        if physically_possible(c,q): yield q

def pair_interval(d,a,b):
    return -d[b][a],d[a][b]

def tags(c,d,a,b,K,ca,cb):
    assert 0<=ca<K and 0<=cb<K
    a0,a1=pair_interval(d,None,a)
    b0,b1=pair_interval(d,None,b)
    d0,d1=pair_interval(d,a,b)
    ea,fa=ceil(F(a0-ca,K)),floor(F(a1-ca,K))
    eb,fb=ceil(F(b0-cb,K)),floor(F(b1-cb,K))
    off=cb-ca
    L=max(eb-fa,ceil(F(d0-off,K)))
    U=min(fb-ea,floor(F(d1-off,K)))
    return set() if ea>fa or eb>fb else set(off+K*w for w in range(L,U+1))

def category(diffs):
    if not diffs: return "inconsistent"
    if diffs=={0}: return "same"
    return "ambiguous" if 0 in diffs else "different"

def full_pot(d,a,b,v):
    w={j:min(d[a][j],v+d[b][j]) for j in d}
    q={j:w[j]-w[None] for j in w}
    assert q[b]-q[a]==v
    assert q[None]==0 and all(q[j]-q[i]<=d[i][j] for i in q for j in q)
    return q

def three_pot(d,a,b,x,y):
    q={j:min(d[None][j],x+d[a][j],y+d[b][j]) for j in d}
    assert q[None]==0 and q[a]==x and q[b]==y
    assert all(q[j]-q[i]<=d[i][j] for i in q for j in q)
    return q

def audit_case(c,ct):
    d=closure(c)
    ws=list(all_worlds(c))
    ct["cases"]+=1
    ct["physically_feasible_assignments"]+=len(ws)
    assert (d is None)==(not ws)
    if d is None:
        ct["inconsistent_cases"]+=1
        return
    xs=names(c)[1:]
    for a,b in combinations(xs,2):
        L,U=pair_interval(d,a,b)
        ia=pair_interval(d,None,a)
        ib=pair_interval(d,None,b)
        observed={(w[a],w[b]) for w in ws}
        expected={(x,y) for x in range(ia[0],ia[1]+1) for y in range(ib[0],ib[1]+1)
                  if L<=y-x<=U}
        assert observed==expected
        ds={y-x for x,y in observed}
        assert ds==set(range(L,U+1))
        ct["pair_interval_checks"]+=1
        for v in ds:
            q=full_pot(d,a,b,v)
            assert physically_possible(c,q)
            ct["attained_difference_witnesses"]+=1
        for x,y in expected:
            assert physically_possible(c,three_pot(d,a,b,x,y))
            ct["attained_endpoint_pair_witnesses"]+=1
        if residue(c,a)!=residue(c,b): continue
        ct["untagged_"+category(ds)]+=1
        for k in (1,2,3,4):
            eq_obs={y-x for (x,y) in observed if x%k==y%k}
            assert eq_obs=={v for v in ds if v%k==0}
            if 0 in ds: assert (eq_obs=={0})==(-k<L and U<k)
            ct["equality_only_tag_checks"]+=1
            for ca,cb in product(range(k),repeat=2):
                delta={y-x for (x,y) in observed if x%k==ca and y%k==cb}
                got=tags(c,d,a,b,k,ca,cb)
                assert got==delta
                ct["observed_tag_checks"]+=1
                ct["tag_"+category(delta)]+=1

def stable(packets,anchor=(0,0,0)):
    return Rx(F(1),F(1),(anchor,),packets)

def chosen():
    a,b=(0,0),(1,0)
    def fmt(c,a=a,b=b):
        w=list(all_worlds(c))
        d=closure(c)
        return {"possible_true_epoch_pairs":sorted({(q[a],q[b]) for q in w}),
                "difference_interval":None if d is None else pair_interval(d,a,b)}
    near=Case(F(1),8,0,24,(stable(((8,0,0),)),stable(((F(11999,1000),0,F(3999,1000)),))))
    edge=Case(F(1),8,0,24,(stable(((8,0,0),)),stable(((12,0,4),))))
    drift=Case(F(1),8,7992,8024,(stable(((8008,0,0),)),
        Rx(F(8000,8005),F(8008,8005),((0,0,0),),((8005,0,0),))))
    witness_pair=tuple(stable(((6,0,0),(7,1,0)),(0,-2,2)) for _ in range(2))
    plain=Case(F(1),4,0,12,witness_pair)
    tied=Case(F(1),4,0,12,witness_pair,((a,b),))
    da,db=(0,1),(1,1)
    boxed=Case(F(1),4,0,12,tuple(stable(((4,0,0),),(0,-4,4)) for _ in range(2)))
    dbx=closure(boxed)
    assert dbx
    assert fmt(near)["possible_true_epoch_pairs"]==[(1,1)]
    assert fmt(edge)["possible_true_epoch_pairs"]==[(1,1),(1,2)]
    assert fmt(drift)["possible_true_epoch_pairs"]==[(1001,1000),(1001,1001)]
    assert fmt(plain,da,db)["difference_interval"]==(-1,1)
    assert fmt(tied,da,db)["difference_interval"]==(0,0)
    assert tags(boxed,dbx,a,b,2,1,1)=={0}
    assert tags(boxed,dbx,a,b,2,0,0)=={-2,0,2}
    consistency=Rx(F(1),F(1),(),())
    ledger=[(0,F(-1,2),F(1,2)),(2,F(5,2),F(7,2)),(4,F(11,2),F(13,2))]
    assert independent_clock_feasible(consistency,ledger[:2])
    assert independent_clock_feasible(consistency,ledger[1:])
    assert not independent_clock_feasible(consistency,ledger)
    return ([near,edge,drift,plain,tied,boxed],
            {"half_wrap_edge":fmt(edge),"strict_below_half_absolute_box":fmt(near),
             "non_tie_nearest_fails_small_drift":fmt(drift),
             "before_authentic_common_frame":fmt(plain,da,db),
             "after_authentic_common_frame":fmt(tied,da,db),
             "actual_tags_11":sorted(tags(boxed,dbx,a,b,2,1,1)),
             "actual_tags_00":sorted(tags(boxed,dbx,a,b,2,0,0)),
             "each_adjacent_feasible_but_full_clock_inconsistent":True})

def random_cases():
    rng=random.Random(44073)
    for i in range(720):
        mod=rng.randrange(2,6)
        P=rng.choice((F(1,2),F(1),F(3,2)))
        radios=[]
        for ri in (0,1):
            n=2+(i+ri)%2
            sends=sorted(rng.sample(range(13),n))
            offset=rng.choice((F(-2),F(-1,2),F(0),F(1,2),F(2)))
            clock_rate=rng.choice((F(1,2),F(3,4),F(1),F(5,4),F(3,2)))
            regs=[]
            for s in sends:
                jitter=rng.choice((F(0),F(1,8),F(-1,8)))
                z=(P*s-offset)/clock_rate+jitter
                error=rng.choice((F(0),F(1,4),F(3,4),F(2)))
                regs.append((z,s%mod,error))
            cert=rng.choice((F(0),F(1,2),F(3)))
            bias=rng.choice((F(-1),F(0),F(0),F(1)))
            anchor=(F(0),offset+bias-cert,offset+bias+cert)
            # Multiple independent calibration constraints, not always compatible.
            zr=F(4)
            second=(zr,clock_rate*zr+offset+bias-2*cert,clock_rate*zr+offset+bias+2*cert)
            radios.append(Rx(clock_rate-F(1,8),clock_rate+F(1,8),
                             (anchor,second) if i%2 else (anchor,),tuple(regs)))
        pairs=[((0,k),(1,l)) for k,a in enumerate(radios[0].packets)
               for l,b in enumerate(radios[1].packets) if a[1]==b[1]]
        tied=(rng.choice(pairs),) if pairs and i%5==0 else ()
        yield Case(P,mod,0,12,tuple(radios),tied)

def main():
    c=Counter()
    samples,illustrations=chosen()
    for panel in samples: audit_case(panel,c)
    for panel in random_cases(): audit_case(panel,c)
    print(json.dumps({"checks":c,"explicit":illustrations,"scope":"exact_synthetic_periodic_transmitter"},
                     indent=2,sort_keys=True))

if __name__=="__main__":
    main()
