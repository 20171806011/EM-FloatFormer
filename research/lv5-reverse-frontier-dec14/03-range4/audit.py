"""Nominal full-history recursion, external controls, and independent stage restriction runs."""
from fractions import Fraction as Q
from itertools import product
from copy import deepcopy
from pathlib import Path
import json
import reverse
import forward

BASE = Path(__file__).resolve().parent
CUTS=(1,2,3)

def full(R,active,bad=1):
    def continue_after(weights,t,pre):
        if t==R:
            # Independent answers, each a weighted majority.
            return sum(min(sum(w for x,w in enumerate(weights) if (x>>q)&1==bit)
                           for bit in (0,1)) for q in (0,1))
        def if_cut(a):
            rows=[tuple(v*(bad if (x>=a)!=y else 8-bad) for x,v in enumerate(weights)) for y in (0,1)]
            return sum(continue_after(row,t+1,pre) for row in rows)
        return min(if_cut(a) for a in (CUTS if active else [pre[t]]))
    plans=[()] if active else product(CUTS,repeat=R)
    return Q(min(continue_after([1]*4,0,pr) for pr in plans),8**(R+1))

def illicit():
    # R=3,M1=2,M2=1,L=4. Illegally retain the previous action (1 or 3)
    # after receipt 2. It encodes receipt 1, despite the sole official label.
    risk=0
    for x,bits in reverse.patterns(3):
        y1=(x>=2)^bits[0]
        action2=1+2*y1
        y2=(x>=action2)^bits[1]
        state2=0
        assert y2 in (0,1) and state2==0
        y3=(x>=action2)^bits[2]
        d=action2-1+y3
        risk+=7**(3-sum(bits))*(x^d).bit_count()
    return Q(risk,8**4)

def early_question():
    # Illegally let the query determine what to write into a terminal bit.
    risk=0
    for x,bits in reverse.patterns(2):
        y1=(x>=2)^bits[0]
        y2=(x>=(1+2*y1))^bits[1]
        for q in (0,1):
            one_bit=(y2,y1)[q]
            risk+=7**(2-sum(bits))*(one_bit!=((x>>q)&1))
    return Q(risk,8**3)

def timing_solver(early):
    # Forward-only integer check: first allowed to depend on state at read #2
    # OR only at read #3. Both unrestricted initial cuts and all label writes.
    out=[]
    for cap in (2,3,4):
        opt=10**9
        for rows,_ in forward.prefixes((2,cap),early):
            val,_,_=forward.finish(rows,4,not early,1)
            opt=min(opt,val)
        out.append(Q(opt,8**4))
    return out

def reject(r):
    try:reverse.replay(r)
    except (AssertionError,IndexError):return
    raise AssertionError('invalid controller accepted')

def audit():
    if not __debug__:raise SystemExit('requires Python without -O')
    records=json.loads((BASE/'evidence/grid.json').read_bytes())['grid']
    bykey={(tuple(row['widths']),row['active']):row for row in records}
    assert len(bykey)==len(records)==88
    print('R=0 no reads:', full(0,True))
    for R in [1,2,3]:
        lo,hi=full(R,False),full(R,True)
        longest=tuple(2**i for i in range(1,R))+(4,)
        assert lo==Q(bykey[longest,False]['loss'])
        assert hi==Q(bykey[longest,True]['loss'])
        passes=[]
        for (w,a),r in bykey.items():
            if len(w)!=R:continue
            delta=Q(r['loss'])-hi
            assert delta>=0 and Q(r['excess'])==delta
            assert r['pass']==(delta<=Q(1,64))
            if r['pass']:passes.append(('active' if a else 'fixed')+':'+''.join(map(str,w)))
        print('R=%s full-history open-loop %s active %s' % (R,lo,hi))
        print('  pass excess<=1/64:',', '.join(passes))
        for a in [False,True]:assert full(R,a,4)==Q(1,2)
    print('Forward literal prefix table counts (four L share these tables):')
    for (w,a),r in bykey.items():
        if w[-1]!=4:continue
        n=1;before=1
        for m in w[:-1]:
            n*=3**(before if a else 1)*m**(2*before)
            before=m
        assert n==r['prefix_tables']
        print('  active' if a else '  fixed', w[:-1],n)
    null=[r for R in (1,2,3) for a in (False,True) for r in forward.grid(R,a,bad=4)]
    assert len(null)==88 and all(Q(r['loss'])==Q(1,2) for r in null)
    print('No-signal p=1/2 fixture 88/88 cells exactly 1/2.')
    legal=Q(bykey[(2,1,4),True]['loss'])
    assert illicit()==Q(19,128)<legal==Q(5,16)
    print('Illicit prior action retained, active 214: legal',legal,'cheat',illicit())
    legal=Q(bykey[(2,2),True]['loss'])
    assert early_question()==Q(19,128)<legal==Q(5,16)
    print('Illicit query before terminal write, active 22: legal',legal,'cheat',early_question())
    bad=deepcopy(bykey[(2,3,4),True]);bad['widths'][1]=2;reject(bad)
    bad=deepcopy(bykey[(2,3,4),True]);bad['active']=False;reject(bad)
    bad=deepcopy(bykey[(2,3,4),True]);bad['numerator']+=1;reject(bad)
    bad=deepcopy(bykey[(2,3,4),True]);bad['tables'][1][0][0]=4;reject(bad)
    print('Rejected four corruptions: undersized memory, action leak, changed loss and invalid cut.')
    early,late=timing_solver(True),timing_solver(False)
    print('Timing extension, p=1/8, M1=2,L=4, M2=2/3/4')
    print('  only second adaptive:',','.join(map(str,early)))
    print('  only third adaptive:',','.join(map(str,late)))
    assert early==[Q(19,128),Q(283,2048),Q(131,1024)]
    assert late==[Q(19,128),Q(131,1024),Q(131,1024)]

if __name__=='__main__':
    audit()
