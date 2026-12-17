"""Fixed-denominator diagnostic for the precommitted C/F comparison.

Offline only. The caller must independently verify source receipts and
the timestamped precommitment. A local digest is NOT a signature.
"""
from collections import Counter
from hashlib import sha256
import argparse,csv,io,json,re
from pathlib import Path

N=2048
def check(b,name):
    if not b: raise ValueError(name)

def rows(raw,keys):
    reader=csv.reader(io.StringIO(raw.decode('ascii'),newline=''),strict=True)
    check(next(reader,None)==keys.split(','),'header')
    for r in reader:
        check(len(r)==len(keys.split(',')),'field count')
        yield r

def token(s):
    return bool(re.fullmatch('[A-Za-z0-9_-]{1,100}',s))

def sign(s):
    check(s in ('1','-1'),'sign')
    return int(s)

def score(roster,receipts,pinned):
    check(sha256(roster).hexdigest()==pinned,'roster digest')
    schedules={}
    used=set()
    frames=set()
    roles=set()
    for sid,role,frame,slot,x,y in rows(roster,'session,role,frame,slot,x,y'):
        check(token(sid) and token(frame) and sid not in used,'session')
        frames.add(frame);used.add(sid);roles.add(role)
        if role=='diagnostic':
            check(slot in list(map(str,range(16))),'slot')
            schedules[sid]=int(slot),sign(x),sign(y)
        else:
            check(role in ['calibration','deployment'] and slot==x==y=='','reserved row')
    check(roles=={'calibration','diagnostic','deployment'},'splits')
    check(len(frames)==1,'frame')
    check(Counter(t for t,_,_ in schedules.values())=={t:N for t in range(16)},'denominators')
    sums=[[0,0,0] for _ in range(16)]
    seen=set()
    for sid,frame,slot,xs,ys,bs,stamp,receipt in rows(receipts,'session,frame,slot,x,y,b,time,receipt'):
        check(sid in schedules and frame in frames,'membership')
        t,x,y=schedules.pop(sid)
        check(slot==str(t) and sign(xs)==x and sign(ys)==y,'binding')
        check(token(stamp) and re.fullmatch('[a-f0-9]{64}',receipt) and receipt not in seen,'receipt')
        seen.add(receipt); b=sign(bs)
        for i,z in enumerate((x,y,x*y)): sums[t][i]+=b*z
    check(not schedules,'missing')
    dominant=[]
    for r in sums:
        a=sorted(range(3),key=lambda j:abs(r[j]),reverse=True)
        if abs(r[a[0]])==abs(r[a[1]]):
            dominant.append('?')
        else:
            dominant.append('XYZ'[a[0]])
    counts=tuple(dominant.count(c) for c in 'XYZ')
    return dict(scope='CONDITIONAL_ON_EXACT_C_OR_F_PROMISE',N=N,numerators=sums,
                dominant=dominant,decision={(8,8,0):'C',(6,6,4):'F'}.get(counts,'ABSTAIN'))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('roster',type=Path)
    p.add_argument('receipts',type=Path)
    p.add_argument('precommitted_roster_sha256')
    a=p.parse_args()
    print(json.dumps(score(a.roster.read_bytes(),a.receipts.read_bytes(),a.precommitted_roster_sha256),sort_keys=True))

