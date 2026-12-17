"""Exhaustive small exact tests, then synthetic end-to-end falsification only."""
import hashlib, itertools, json, math, random, tempfile
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import field as f

def geometry():
    checked = 0
    for mask in range(1,1<<16):
        s = mask.bit_count()
        d = sum(2*(q:=(mask&p).bit_count())*(s-q) for p in (0xaaaa,0xcccc,0xf0f0,0xff00))
        assert d>=s*(s-1) and d>=2*s*(s-2) and 2*d>=3*s*s-4*s
        checked += 1
    counts = []
    for L in (1,2,3):
        n = 0
        for centers in itertools.product((-4,0,4),repeat=L):
            for tags in itertools.product(range(L),repeat=2*L):
                r = sorted(abs(2*i-(2*L-1)-centers[t]) for i,t in enumerate(tags))
                assert min(r[j]+r[-j-1] for j in range(L))>=2
                n+=1
        counts.append(n)
    return dict(nonempty_subsets=checked,assignments_by_L=counts)

def two_packets():
    # 16 equiprobable records. For every one-bit old code up to inversion
    # optimize the arbitrary per-question reply over its scalar nearest split.
    denom = math.lcm(*range(1,17))
    full = (1<<16)-1
    cuts = []
    for q in range(4):
        vals = [f.mean20('R',i,q) for i in range(16)]
        assert sorted(set(vals))==[-17,-7,7,17]
        cuts.append([sum(1<<i for i,v in enumerate(vals) if v<=k) for k in (-17,-7,7)])
    sums = []
    for q in range(4):
        t = [0]*(full+1)
        w = [0]*(full+1)
        for m in range(1,full+1):
            t[m] = t[m&(m-1)]+f.mean20('R',(m&-m).bit_length()-1,q)
            w[m] = t[m]**2*(denom//m.bit_count())
        sums.append(w)
    def gain(mask):
        return sum(max(w[mask&u]+w[mask&~u] for u in ar) for w,ar in zip(sums,cuts))
    pre = 169*16*4*denom
    scale = 400*16*4*denom
    no_old = F(pre-gain(full),scale)
    vals = [gain(m)+gain(full^m) for m in range(1<<15)]
    one_old = F(pre-max(vals),scale)
    assert (no_old,one_old)==(F(1,16),F(1,32))
    return dict(binary_partitions=len(vals),old_budget_0=str(no_old),
                old_budget_1=str(one_old),best_count=vals.count(max(vals)))

def witness():
    out = {}
    for k in f.TEMPLATES:
        out[k] = {}
        for m in f.ARMS:
            cost = 0
            for y,q in itertools.product(range(64),range(6)):
                tag = f.tag_of(k,y,m)
                assert tag < 2**max(0,m)
                z = f.controller(k,m,tag,q,f.sign(y,0 if m==-1 else q))
                cost += (z-f.mean20(k,y,q))**2
            r = F(cost,400*384)
            assert r == (F(169,480) if m==-1 else F(0) if k=='W' else F(3-m,48))
            out[k][str(m)] = str(r)
    def mean(fn):
        return F(sum(fn(f.mean20('W',y,q),f.mean20('R',y,q))
                     for y,q in itertools.product(range(64),range(6))),384*400)
    assert mean(lambda w,r:w*(w-r))==F(13,400)
    assert mean(lambda w,r:r*(w-r))==-F(13,400)
    assert mean(lambda w,r:(w-r)**2)==F(13,200)
    assert mean(lambda w,r:(w-r)**2)/4==F(13,800)>F(1,200)
    # If one drops both scalar separation and the raw-coordinate restriction:
    # singleton split on +7/8 beats major-coordinate output 4/8.
    alt = sum((F(v,8)+F(7,24))**2 for v in (-7,-1,1))/4
    assert F(9,64)-alt==F(1,192)
    return dict(excess=out,signed_contrast='±13/400',template_squared_gap='13/200',
                old_4_to_3_singleton_advantage='1/192')

def hamming():
    # Perfect binary parity-vector code, d=4, J=15.
    cost = 0
    counts = Counter()
    for x in range(1<<15):
        s = 0
        for j in range(15):
            if (x>>j)&1:
                s ^= j+1
        y = x ^ ((1<<(s-1)) if s else 0)
        counts[y]+=1
        e = (x^y).bit_count()
        assert e<=1
        cost += e*30**2+(15-e)*2**2
    assert len(counts)==2048 and set(counts.values())=={16}
    assert F(cost,16**2*32768)==F(225,64)
    return dict(w=15,labels=len(counts),normalised_total='225/64',lower='7/2',uncoded=4)

def thresholds():
    d0,t,N,S = F(1,200),F(1,1000),f.N,f.S
    a,b = F(16,N)+F(12*S,N*(N-1)),F(2*S,N*(N-1))
    v = a*d0+b
    bad,miss = v/(v+(d0-t)**2),b/(b+t*t)
    vd = v+F(16,N*(N-1)**2)
    bd = vd/(vd+(d0-t-F(1,N-1))**2)
    md = (b+F(16,N*(N-1)**2))/(b+F(16,N*(N-1)**2)+t*t)
    assert bad <= bd < F(1,25) and miss <= md < F(43,1000)
    assert F(1,25)*(d0-t-F(1,N-1))*2 > F(24,25)*a
    assert 2*(F(1,192)+d0) < F(1,48)
    exp = 2*f.C*F(13,400)**2/F(3,5)**2
    assert (1+exp/2048)**2048>100000
    return dict(bad=str(bad),miss=str(miss),pooled_bad=str(bd),pooled_miss=str(md),cal_exponent=str(exp),cal_fail_lt='1/100000')

def synth_row(i,y,q,b,m=None,k=None):
    stamp = 16*(i+(f.C+1 if m is not None else 0))
    r = dict(i=i,id=hashlib.sha256(str(stamp).encode()).hexdigest(),
             parent=hashlib.sha256(str(stamp+1).encode()).hexdigest(),
             start=stamp,seal=stamp+2,query=stamp+(4 if m==-1 else 3),
             outcome=stamp+7,y=y,q=q,b=b)
    if m is not None:
        addr = 0 if m==-1 else q
        old,echo = f.tag_of(k,y,m),f.sign(y,addr)
        r.update(m=m,tag=old,addr=addr,echo=echo,paid=1,cap_time=stamp+1,
                 reply=stamp+(3 if m==-1 else 4),forecast=stamp+6,
                 pred20=f.controller(k,m,old,q,echo))
    return r

def bad(fn):
    try:
        fn()
    except ValueError:
        return 1
    raise AssertionError('mutation accepted')

def mutations():
    r = synth_row(0,47,1,-1,2,'R')
    f.Guard().validate(r,0,'R')
    n = 0
    for k,v in dict(tag=4,echo=-r['echo'],pred20=0,query=r['seal'],reply=r['query'],
                    paid=2,y=64,m=7,i=1,b=False,addr=0,id='bad',hidden_log=42).items():
        n+=bad(lambda:f.Guard().validate(dict(r,**{k:v}),0,'R'))
    n+=bad(lambda:f.Guard().validate({k:v for k,v in r.items() if k!='q'},0,'R'))
    n+=bad(lambda:f.parse(b'{"a":2,"a":2}\n'))
    g = f.Guard()
    g.validate(r,0,'R')
    rr = synth_row(1,22,2,1,0,'R')
    n+=bad(lambda:g.validate(dict(rr,parent=r['parent']),1,'R'))
    return n

def facets():
    def curve(x):
        return max(F(0),2-2*x,3-4*x,4-8*x)
    # Linear interpolation certified for time-shared prefix sizes.
    knots = [(F(0),4),(F(1,4),2),(F(1,2),1),(F(1),0)]
    checks = 0
    for (x,y),(u,v) in zip(knots,knots[1:]):
        for k in range(129):
            p = F(k,128)
            assert curve(p*x+(1-p)*u)==p*y+(1-p)*v
            checks+=1
    # A non-independent hidden episode coin can mimic either endpoint;
    # 13/800 is the gap from the pooled mean to the selected endpoint.
    assert F(13,800)>F(1,200)
    return dict(interpolation_checks=checks,example_first_window=str(4+curve(F(3,8))),
                example_second_window=[str(8+curve(F(1,2))),str(8+curve(F(1,4)))])

def synthetic():
    """Simulator for parser/power sanity only, not a measurement."""
    rng = random.Random(20261214)
    def draw(kind):
        y,q = rng.randrange(64),rng.randrange(6)
        b = 1 if rng.randrange(40)<20+f.mean20(kind,y,q) else -1
        return y,q,b
    ans = {}
    with tempfile.TemporaryDirectory(prefix='field-fixture-') as d:
        c,l,s = [Path(d)/name for name in ('C','lock','D')]
        for old,new in [('W','W'),('R','R'),('W','R')]:
            with c.open('wb') as t:
                for i in range(f.C):
                    t.write(f.canonical(synth_row(i,*draw(old))))
            freeze = f.seal(c,16*f.C,f.Guard())
            assert freeze['kind']==old
            l.write_bytes(f.canonical(freeze))
            if not ans:
                s.write_bytes(b'')
                bad(lambda:f.score(c,l,s))
                l.write_bytes(f.canonical(dict(freeze,score20=0)))
                bad(lambda:f.score(c,l,s))
                l.write_bytes(f.canonical(freeze))
            arms = list(Counter(f.ARMS).elements())
            rng.shuffle(arms)
            with s.open('wb') as t:
                for i,m in enumerate(arms):
                    t.write(f.canonical(synth_row(i,*draw(new),m,old)))
            got = f.score(c,l,s)
            expected = ('W:0' if new=='W' else 'R:3') if old==new else 'ABSTAIN'
            assert got['certificate']==expected
            ans[old+'_'+new] = {k: got[k] for k in ('n','candidate','certificate','discrepancy_estimate')}
    return ans

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    print(json.dumps(dict(scope='EXACT_AND_SYNTHETIC_ONLY_NO_FIELD_ROWS',geometry=geometry(),facets=facets(),
        two_packets=two_packets(),witness=witness(),hamming=hamming(),thresholds=thresholds(),
        malformed_rows_blocked=mutations(),synthetic=synthetic()),indent=2,sort_keys=True))
