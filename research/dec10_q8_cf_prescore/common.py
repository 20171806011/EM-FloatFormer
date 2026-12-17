"""Exact JSON receipts and frozen numerical conventions."""
from hashlib import sha256
import json
import math
from pathlib import Path

ROOT=Path(__file__).resolve().parent
ARMS=('A','D')
PAIRS={'A':(10,12),'D':(15,11)}
CAL='cf13'
HOLD=('cf14','cf15')
AGE_MAX=.50
GAP_MAX=.20
MIN_GAIN=.05

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def load(p):
    return json.loads(p.read_bytes())

def export(p,obj):
    with p.open('x',encoding='utf-8') as f:
        f.write(json.dumps(obj,separators=(',',':'),sort_keys=True,allow_nan=False)+'\n')
    return digest(p)

def eid(x):
    return json.dumps(x['id'],separators=(',',':'),sort_keys=True)

def average(seq):
    z=list(seq)
    return math.fsum(z)/len(z)

def truth_y(record):
    age=record['age']
    x=record['x']
    return x if x is not None and age is not None and 0.<=age<=AGE_MAX else None

def fitmean(query,refs,k=3):
    if len(refs)<k:
        raise ValueError('insufficient calibration references')
    # Ref tuples are (vector, original source ordinal, scalar target).
    d=lambda v:math.fsum((a-b)**2 for a,b in zip(query,v))
    near=sorted(refs,key=lambda r:(d(r[0]),r[1]))[:k]
    return average(r[2] for r in near)

def choose_min(cost):
    return min(ARMS,key=lambda a:cost[a])

def choose_max(cert):
    return max(ARMS,key=lambda a:cert[a])
