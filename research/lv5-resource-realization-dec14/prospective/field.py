"""Prospective, precommitted two-stage scorer. No networking, fitting or hardware."""
from collections import Counter
from fractions import Fraction as F
import hashlib, json, re, sys
from pathlib import Path

C, N, S = 2048, 131072, 384
ARMS = {-1: N//2, 0: N//8, 1: N//8, 2: N//8, 3: N//8}
TEMPLATES = {'W': (13, 0), 'R': (12, 5)}
COMMON = {'i','start','seal','query','outcome','y','q','b','id','parent'}
DEPLOY = COMMON | {'cap_time','reply','forecast','m','tag','addr','echo','pred20','paid'}
CONDITIONS = ('Conditional on prospectively attested independent physical sessions, '
              'uniform record and late query, hidden verifiers, no side channels, '
              'arm-invariant verifier, prescribed target and externally immutable enrollment/lock.')

def require(ok, why):
    if not ok:
        raise ValueError(why)

def canonical(x):
    return (json.dumps(x, sort_keys=True, separators=(',',':')) + '\n').encode('ascii')

def parse(buf):
    require(len(buf) <= 4096, 'overlong line')
    data = json.loads(buf)
    require(isinstance(data,dict) and canonical(data)==buf, 'noncanonical or duplicate keys')
    return data

def sign(y, i):
    return 1 if (y >> i)&1 else -1

def mean20(kind,y,q):
    a,c = TEMPLATES[kind]
    return a*sign(y,q) + (c if q%2==0 else -c)*sign(y,q^1)

def tag_of(kind, y, m):
    if kind=='W' or m<=0:
        return 0
    return sum(int(sign(y,2*j)!=sign(y,2*j+1)) << (j-(3-m)) for j in range(3-m,3))

def controller(kind, m, old, q, echo):
    """Inputs at inference contain neither the hidden old record nor the truth."""
    a,c = TEMPLATES[kind]
    if m==-1:      # early control: latch X_0 only
        return (a if q==0 else -c if q==1 else 0)*echo
    j = q//2
    if kind=='W' or j<3-m:
        return a*echo
    par = (old >> (j-(3-m))) & 1
    return a*echo+(c if q%2==0 else -c)*echo*(1-2*par)

def protocol():
    p = Path(__file__).resolve().parent
    return {f: hashlib.sha256((p/f).read_bytes()).hexdigest()
            for f in ('field.py','FIELDLOCK.md')}

class Guard:
    def __init__(self):
        self.ids = set()
        self.time = -1

    def validate(self,row,i,kind):
        deploy = kind is not None
        require(row.keys()==(DEPLOY if deploy else COMMON), 'missing/extra fields')
        for key,v in row.items():
            if key in ('id','parent'):
                require(isinstance(v,str) and re.fullmatch('[0-9a-f]{64}',v), 'lineage format')
                require(v not in self.ids, 'repeated session or parent')
                self.ids.add(v)
            else:
                require(type(v) is int, 'noninteger')
        require(row['i']==i, 'out of order')
        y,q,b = row['y'],row['q'],row['b']
        require(0<=y<64 and 0<=q<6 and abs(b)==1, 'alphabet')
        if deploy:
            m = row['m']
            require(m in ARMS, 'arm')
            require(row['paid']==1, 'receipt budget')
            require(row['addr']==(0 if m==-1 else q), 'address')
            require(row['echo']==sign(y,row['addr']), 'wrong sign')
            require(row['tag']==tag_of(kind,y,m), 'noncanonical old state')
            p = controller(kind,m,row['tag'],q,row['echo'])
            require(row['pred20']==p, 'wrong witness')
            middle = ('reply','query') if m==-1 else ('query','reply')
            order = ('start','cap_time','seal')+middle+('forecast','outcome')
        else:
            order = ('start','seal','query','outcome')
        for key in order:
            require(self.time < row[key] < 2**63, 'noncausal or overlapping times')
            self.time = row[key]

def source(path,count,guard,kind,h):
    with open(path,'rb') as file:
        for i in range(count):
            raw = file.readline(4097)
            require(raw, 'incomplete split')
            row = parse(raw)
            try:
                guard.validate(row,i,kind)
            except ValueError as e:
                raise ValueError(f'row {i}: {e}') from e
            h.update(raw)
            yield row
        require(file.read(1)==b'', 'extra rows')

def seal(path,issued,guard):
    h = hashlib.sha256()
    score = sum(r['b']*(mean20('W',r['y'],r['q'])-mean20('R',r['y'],r['q']))
                for r in source(path,C,guard,None,h))
    require(type(issued) is int and guard.time < issued < 2**63,'lock time')
    guard.time = issued
    return dict(version='pair-cut-v1',issued=issued,csha=h.hexdigest(),n=C,score20=score,
                kind=('W' if score>0 else 'R'),protocol=protocol())

def score(cpath,lockpath,dpath):
    lock = parse(Path(lockpath).read_bytes())
    guard = Guard()
    frozen = seal(cpath,lock.get('issued'),guard)
    require(canonical(frozen)==canonical(lock), 'changed lock or calibration inputs')
    kind = frozen['kind']
    h = hashlib.sha256()
    counts, err400 = Counter(),Counter()
    partial, diag = [0]*S, [0]*S
    for r in source(dpath,N,guard,kind,h):
        y,q,b,m = (r[k] for k in ('y','q','b','m'))
        counts[m] += 1
        err400[m] += (20*b-r['pred20'])**2
        cell = y*6+q
        e = 20*b-mean20(kind,y,q)
        partial[cell] += e
        diag[cell] += e*e
    require(counts==ARMS,'unbalanced arm assignments')
    u = F(S*sum(s*s-v for s,v in zip(partial,diag)),400*N*(N-1))
    certificate = ('W:0' if kind=='W' else 'R:3') if u < F(1,1000) else 'ABSTAIN'
    return dict(condition=CONDITIONS,certificate=certificate,discrepancy_estimate=str(u),
                sha256=h.hexdigest(),lock_sha256=hashlib.sha256(canonical(lock)).hexdigest(),
                n=N,candidate=kind,mean_loss={str(m):str(F(err400[m],400*counts[m])) for m in ARMS})

if __name__=='__main__':
    arg = sys.argv[1:]
    if len(arg)==3 and arg[0]=='seal':
        result = seal(arg[1],int(arg[2]),Guard())
    elif len(arg)==4 and arg[0]=='score':
        result = score(*arg[1:])
    else:
        raise SystemExit('field.py seal C.jsonl LOCK_NS | field.py score C.jsonl lock.json D.jsonl')
    sys.stdout.buffer.write(canonical(result))
