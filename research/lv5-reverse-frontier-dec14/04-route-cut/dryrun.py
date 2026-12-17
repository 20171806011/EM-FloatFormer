"""ROUTE-CUT v1. Synthetic transcript generator and fail-closed audit.
This is neither an RF driver nor evidence of a trusted physical boundary.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import cos, sin, pi, exp
from typing import NamedTuple

ARMS = ('FULL','CUT','FIX','DROP','FRESH','PLAY','SWAP','ZERO')
SEEDS = {1:'ROUTE-CUT-v1-A', 6:'ROUTE-CUT-v1-B'}
N = 16384
EPS, PREC, HALF = F(17,1000), F(20,1000), F(1,8)
SIG = ('selected_bit',)
PAIR = ('control_bit', 'selected_bit')
G, L = F(49,512), F(11,64)


class Invalid(Exception):
    pass


def check(cond, reason):
    if not cond:
        raise Invalid(reason)


class Truth(NamedTuple):
    key: str
    r0: int
    r: int
    x: int
    z: int
    h: int
    p: int
    pilot: int
    donor: int
    ports: tuple
    order: tuple
    q: int


class Row(NamedTuple):
    key: str
    arm: str
    slot: int
    old_wire: str
    inputs: tuple
    ctrl_tx: object
    ctrl_rx: object
    reg: int
    port: int
    selected_tx: int
    selected_rx: int
    end: int
    queries: tuple
    times: tuple


# The policy functions below do not accept a Truth object, episode ID or
# counterfactual data. Storage width is a simulated wire cap, not Python bytes.
def encode(arm, h, p):
    if arm in ('FULL','FIX'):
        return f'{p}{h}'
    return str(h if arm=='DROP' else p)


def steer(arm, wire, ctrl):
    old = 0 if arm=='DROP' else int(wire[0])
    if arm in ('FULL','DROP'):
        a = int(wire[-1])
    elif arm in ('CUT','FIX'):
        a = 0
    else:
        a = ctrl
    return 2*old+a


def seal(reg, v):
    return 2*(reg//2)+v


def answer(end, q):
    return (end//2, end%2)[q]


def rng(age, i, tag):
    return sha256(f'{SEEDS[age]}|{i}|{tag}'.encode('ascii')).digest()


def source(age, i):
    o, new = rng(age,i,'old'), rng(age,i,'after-cut')
    r0, x = o[0]%2, o[1]%2
    h, p = r0 ^ int(o[2]<16), x ^ int(o[3]<16)
    r = r0 ^ (sum(byte<32 for byte in new[:age])%2)
    z, d = new[6]%2, new[7]%2
    pilot = r ^ int(new[8]<16)
    donor = (new[9]%2) ^ int(new[10]<16)
    zt, dt = z ^ int(new[11]<16), d ^ int(new[12]<16)
    order = tuple(sorted(ARMS, key=lambda a:rng(age,i,'slot-'+a)))
    return Truth(rng(age,i,'key')[:16].hex(),r0,r,x,z,h,p,pilot,donor,
                 (zt,dt) if r==0 else (dt,zt),order,rng(age,i,'query')[0]%2)


def schedule():
    for block in range(2):
        cases = [(t, i) for t in SEEDS for i in range(block*N//2,(block+1)*N//2)]
        yield from sorted(cases, key=lambda v:rng(*v,'order'))


def make(s, j, h, p, fault=False):
    a = s.order[j]
    w = encode(a,h,p)
    intended = {'FRESH':s.pilot,'PLAY':int(w[0]),'SWAP':s.donor,'ZERO':0}.get(a)
    receipt = intended
    reg = steer(a,w,receipt)
    port = reg % 2
    v = s.ports[port]
    read = v ^ int(fault)
    end = seal(reg,read)
    trace = tuple(answer(end,k) for k in (s.q,1-s.q,1-s.q,s.q))
    offset = 12+8*j
    return Row(s.key,a,j,w,SIG if intended is None else PAIR,intended,receipt,
               reg,port,v,read,end,trace,(offset+1,offset+3,offset+5,offset+7))


def audit(s, h, p, rows):
    # Redundant table is intentional: do not call controller functions here.
    check(len(rows)==8, 'missing_arm')
    check(h in (0,1) and p in (0,1),'old_receipt')
    bad = []
    if h!=s.h: bad.append('common.H')
    if p!=s.p: bad.append('common.P')
    for j, row in enumerate(rows):
        a = s.order[j]
        check((row.key,row.arm,row.slot)==(s.key,a,j),'binding')
        check(row.times==tuple(13+8*j+2*d for d in range(4)), 'latency')
        one = a in ('FULL','CUT','FIX','DROP')
        check(row.inputs==(SIG if one else PAIR),'side_channel')
        expect_w = { 'FULL':str(p)+str(h), 'FIX':str(p)+str(h),
                     'DROP':str(h) }.get(a,str(p))
        check(row.old_wire==expect_w,'old_width_or_content')
        tx = None if one else dict(FRESH=s.pilot,PLAY=p,SWAP=s.donor,ZERO=0)[a]
        check(row.ctrl_tx==tx,'pilot_origin')
        u = row.ctrl_rx
        check(u is None if one else u in (0,1),'control_receipt')
        if u != tx: bad.append(a+'.control')
        want = {'FULL':h,'DROP':h,'CUT':0,'FIX':0}.get(a,u)
        old = p if a!='DROP' else 0
        check((row.reg,row.port)==(old*2+want,want),'port_or_register')
        check(row.selected_tx==s.ports[want],'wrong_tx_port')
        v = row.selected_rx
        check(v in (0,1),'data_receipt')
        if v!=row.selected_tx: bad.append(a+'.data')
        check(row.end==2*old+v,'seal')
        y, z = (old,v) if s.q==0 else (v,old)
        check(row.queries==(y,z,z,y),'query_contamination')
    return bad


def ideal(t):
    c = G*F(3,4)**t
    return dict(FULL=L-c,CUT=L,FIX=L,DROP=F(25,64)-c,FRESH=L-G,PLAY=L,SWAP=L,ZERO=L)


class Stats:
    def __init__(self):
        self.totals = Counter()
        self.bad = Counter()
        self.seen = set()
        self.digest = sha256()
        self.first = None

    def add(self,t,i,s,h,p,rows):
        check(s.key not in self.seen,'duplicate_case')
        self.seen.add(s.key)
        errors = audit(s,h,p,rows)
        self.bad.update((t,b) for b in errors)
        if errors and self.first is None:
            self.first = (t,i,errors[0])
        self.digest.update(repr((t,i,s,h,p,rows)).encode('ascii')+b'\n')
        z = self.totals
        z[t] += 1
        by = {r.arm:r for r in rows}
        check(by['CUT'].end//2 == by['FULL'].end//2, 'old_answer_pair')
        check(by['DROP'].port == by['FULL'].port, 'port_pair')
        for row in rows:
            a = row.arm
            le = (row.end//2!=s.x)+(row.end%2!=s.z)
            z[t,a] += le
            z[t,a,'x'] += row.end//2!=s.x
            z[t,a,'z'] += row.end%2!=s.z
            z[t,a,'block',i//(N//2)] += le
            z[t,a,'slotN',row.slot] += 1
            z[t,a,'slotE',row.slot] += le
        moved = int(s.r!=s.r0)
        z[t,'moved',moved] += 1
        z[t,'FRESH',moved] += by['FRESH'].end%2 != s.z
        z[t,'stale',moved] += s.ports[h]!=s.z
        z[t,'logical_play'] += (p!=s.x)+(s.ports[p]!=s.z)

    def evaluate(self,verbose=True):
        verdict = {}
        z = self.totals
        for t in SEEDS:
            check(z[t]==N,'missing_case')
            check(all(n*512<=N for (age,_),n in self.bad.items() if age==t),'rf_gate')
            d = ideal(t)
            r = {a:F(z[t,a],2*N) for a in ARMS}
            if verbose:
                print(f'age={t}, n={N}, mean risk and error counts | first and second block risk')
            for a in ARMS:
                err = r[a]-d[a]
                verdict[t,a,'point'] = abs(err)<=PREC
                if a!='DROP':
                    low = (a=='FULL' and t==1) or a=='FRESH'
                    verdict[t,a,'cliff'] = r[a]+EPS<HALF if low else r[a]-EPS>HALF
                if verbose:
                    blocks = [z[t,a,'block',k]/N for k in range(2)]
                    slotrisk = [z[t,a,'slotE',k]/(2*z[t,a,'slotN',k]) for k in range(8)]
                    print(f" {a:5s} {z[t,a]:5d}/{2*N}: {float(r[a]):.7f} nominal={float(d[a]):.7f} "
                          f"X={z[t,a,'x']:5d} Z={z[t,a,'z']:5d}; blocks {blocks[0]:.6f}/{blocks[1]:.6f}; "
                          f"slot range {min(slotrisk):.6f}..{max(slotrisk):.6f}")
            delta = r['PLAY']-r['FRESH']
            verdict[t,'paired'] = delta-2*EPS>F(40,1000)
            if verbose:
                print('  PLAY-FRESH %.7f interval [%.7f, %.7f]' %
                    (float(delta),float(delta-2*EPS),float(delta+2*EPS)))
                print("  logic duplicate ideal data: %d/%d (not a physical read)" % (z[t,'logical_play'],2*N))
                for m in (0,1):
                    print("  route changed=%d: Z errors FRESH=%d vs illicit stale H=%d, n=%d" %
                          (m,z[t,'FRESH',m],z[t,'stale',m],z[t,'moved',m]))
        if verbose:
            print('transcript sha256',self.digest.hexdigest())
            print('emission mismatches',sum(self.bad.values()),'first', self.first)
            print('joint script:', 'PASS' if all(verdict.values()) else 'NOT CONFIRMED',
                  [k for k,v in verdict.items() if not v])
        return verdict


def demod(samples):
    # Tone-energy comparison: -1/16 cycles/sample vs +1/16.
    check(len(samples)==512,'symbol_length')
    e = []
    for sign in (-1,1):
        c = sum(samples[j] * complex(cos(sign*pi*j/8),-sin(sign*pi*j/8))
                for j in range(192,320))
        e.append(c.real*c.real+c.imag*c.imag)
    return int(e[1]>e[0])


def tone_check():
    def ph(x):
        return complex(cos(x),sin(x))
    n = 0
    for bit in (0,1):
        for k in range(16):
            for gain in (0.0,0.125):
                x = [ph((2*bit-1)*pi*j/8+pi*k/8)+gain*ph((1-2*bit)*pi*j/8+pi/3)
                     if 192 <= j < 320 else 10*ph((1-2*bit)*pi*j/8)
                     for j in range(512)]
                check(demod(x)==bit,'tone_decision')
                n += 1
    check(demod([0j]*512)==0,'tie')
    print(f'Synthetic tone fixture: {n} phase/interference cases + exact zero tie; no RF measurement.')


def expect(reason, fn):
    try:
        fn()
    except Invalid as e:
        if str(e)!=reason:
            raise
        print('fault caught:', reason)
    else:
        raise AssertionError('Missed fault '+reason)


def attacks():
    # Deliberate canaries, not success-selected episodes or score replacements.
    s = Truth('canary',0,1,1,1,0,1,1,0,(0,1),ARMS,0)
    rows = tuple(make(s,j,s.h,s.p) for j in range(8))
    run = lambda r:audit(s,s.h,s.p,r)
    check(run(rows)==[], 'canary')
    expect('missing_arm',lambda:run(rows[:-1]))
    for j,why,kwargs in (
        (0,'binding',dict(key='other_episode')),
        (1,'old_width_or_content',dict(old_wire='10')),
        (2,'side_channel',dict(inputs=SIG+('truth',))),
        (3,'latency',dict(times=(0,0,0,0))),
        (4,'pilot_origin',dict(ctrl_tx=s.h,ctrl_rx=s.h)),
        (4,'port_or_register',dict(port=0)),
        (5,'query_contamination',dict(queries=(1,0,1,0))),
        (6,'wrong_tx_port',dict(selected_tx=1-rows[6].selected_tx)),
        (7,'seal',dict(end=0))):
        altered = rows[:j]+(rows[j]._replace(**kwargs),)+rows[j+1:]
        expect(why,lambda:run(altered))
    faulty = (make(s,0,s.h,s.p,True),)+rows[1:]
    check(run(faulty)==['FULL.data'],'front_end_discrepancy')
    b = Stats()
    b.add(1,0,s,s.h,s.p,faulty)
    expect('duplicate_case',lambda:b.add(1,1,s,s.h,s.p,faulty))
    expect('missing_case',lambda:b.evaluate(False))
    print('fault observed: one residual event retained, exact equivalence refuted:', b.first)


def main():
    if not __debug__:
        raise RuntimeError('No -O mode')
    union = 32*exp(-2*N*float(EPS)**2)
    check(union<0.01, 'confidence')
    print('Scripted synthetic validation only | two questions per episode | Hoeffding union %.8f' % union)
    tone_check()
    attacks()
    sim = Stats()
    for t, i in schedule():
        s = source(t,i)
        rows = tuple(make(s,j,s.h,s.p) for j in range(8))
        sim.add(t,i,s,s.h,s.p,rows)
    v = sim.evaluate()
    # Exercise both sides of the separate mismatch gate without changing scores.
    sim.bad[1,'FULL.data'] = 32
    check(sim.evaluate(False)==v, 'boundary_equality')
    sim.bad[1,'FULL.data'] = 33
    expect('rf_gate',lambda:sim.evaluate(False))
    sim.bad[1,'FULL.data'] = 0
    z = sim.totals
    z[1,'FULL'] = 2*N//8
    tampered = sim.evaluate(False)
    check(not tampered[1,'FULL','cliff'] and not tampered[1,'FULL','point'],'cliff_guard')
    print('fault caught: point and cliff gates at an injected 1/8 mean (separate aggregate test).')
    print('No physical reads, no hardware, no external services.')


if __name__ == '__main__':
    main()
