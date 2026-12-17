import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
Q=17
n=6
p=F(1,4)
A=[[pow((n+j-i)%Q,-1,Q) for i in range(n)] for j in range(2)]
groups=[(0,1,2),(3,4,5)]
def erasures(mode):
    L=6 if mode=='iid' else 2
    for bits in product((0,1),repeat=L):
        yield (bits if L==6 else tuple(bits[i//3] for i in range(6)),
               p**sum(bits)*(1-p)**(L-sum(bits)))
class IO:
    def __init__(self,payload,mask,R,installed=(),late=True):
        # Reader interacts only through metered interface; judge has independent truth.
        self._live=[None if m else a for a,m in zip(payload,mask)]
        self._source=tuple(payload)
        self._installed=tuple(installed)
        self.cap=R
        self.reads=0
        self.ops=Counter()
        self.late=late
    def ticket(self,kind):
        self.reads+=1
        assert self.reads<=self.cap
        self.ops[kind]+=1
    def read(self,i):
        a=self._live[i]
        self.ticket('volatile_miss' if a is None else 'volatile_hit')
        return a
    def inspect(self,i):
        self.ticket('status_only')
        return self._live[i] is not None
    def durable(self,i):
        self.ticket('durable_read')
        return self._installed[i]
    def source(self,i,stale=False):
        self.ticket('paid_source')
        return (self._source[i]+int(stale))%Q
    def refresh(self,i):
        self._live[i]=self.source(i)
        self.ops['volatile_write']+=1
    def mul(self,x,y):
        self.ops['mul']+=1
        return x*y%Q
    def sub(self,x,y):
        self.ops['sub']+=1
        return (x-y)%Q
    def inv(self,x):
        self.ops['inv']+=1
        return pow(x,-1,Q)

def serve(io,q,policy,scope=None,copies=()):
    if policy=='guess': return 0,False
    if policy=='maintain':
        unknown=[i for i in scope if i not in copies]
        if unknown:
            j,*rest=unknown
            a=not io.inspect(j)
            if a or rest: io.refresh(j if a else rest[0])
        val=io.durable(copies.index(q)) if q in copies else io.read(q)
        return val,val is not None
    if policy=='early_target':
        io.refresh(q)
        return io.read(q),True
    got=io.read(q)
    if got is not None: return got,True
    if policy in ('recall','stale'): return io.source(q,stale=policy=='stale'),True
    if policy=='local':
        g=q//3
        got=[]
        for j in groups[g]:
            if j==q: continue
            x=io.read(j)
            if x is None: return None,False
            got.append(x)
        total=io.durable(g)
        for x in got: total=io.sub(total,x)
        return total,True
    assert policy=='dense'
    f=io.cap-n-1
    if f<0: return None,False
    good={}
    misses=0
    for i in range(n):
        if i==q: continue
        x=io.read(i)
        if x is None:
            misses+=1
            if misses>f: return None,False
        else:
            good[i]=x
            if len(good)==4: break
    if len(good)!=4: return None,False
    r=next(i for i in range(n) if i not in good and i!=q)
    rhs=[]
    for j in range(2):
        z=io.durable(j)
        for i,x in good.items(): z=io.sub(z,io.mul(A[j][i],x))
        rhs.append(z)
    det=io.sub(io.mul(A[0][q],A[1][r]),io.mul(A[1][q],A[0][r]))
    num=io.sub(io.mul(rhs[0],A[1][r]),io.mul(rhs[1],A[0][r]))
    return io.mul(num,io.inv(det)),True

cases={
 'local_R4':('local','iid',4,'none',2,3),
 'local_R8':('local','iid',8,'none',2,3),
 'dense_R4':('dense','iid',4,'none',2,0),
 'dense_R7':('dense','iid',7,'none',2,6),
 'dense_R8':('dense','iid',8,'none',2,6),
 'local_latch_R4':('local','latch',4,'none',2,3),
 'matched_source_R2':('recall','iid',2,'none',0,1),
 'stale_source_R2':('stale','iid',2,'none',0,1),
 'no_read_constant':('guess','iid',0,'none',0,0),
 'unknown_late_item':('maintain','iid',3,'none',2,1),
 'group_after_placement':('maintain','iid',3,'group',2,1),
 'group_before_placement':('maintain','iid',3,'before',2,1),
 'target_before_actions':('early_target','iid',2,'target',0,1),
}
want=['57/64','57/64','3/4','849/1024','465/512','3/4','1','3/4','0',
      '29/32','47/48','1','1']
def score_case(item):
    policy,mode,R,timing,k,buf=item
    M=Counter()
    cap=0
    for root,q in product(range(Q),range(n)):
        z=tuple((root+2*i)%Q for i in range(n))
        copies=()
        scope=None
        if policy=='local':
            used=tuple(sum(z[i] for i in g)%Q for g in groups)
        elif policy=='dense':
            used=tuple(sum(a*x for a,x in zip(g,z))%Q for g in A)
        elif policy=='maintain':
            scope=tuple(range(6)) if timing=='none' else groups[q//3]
            copies=scope[:2] if timing=='before' else (0,3)
            used=tuple(z[i] for i in copies)
        else:
            used=()
        assert len(used)==k
        for mask,w in erasures(mode):
            prob=w/(Q*n)
            io=IO(z,mask,R,used)
            got,receipt=serve(io,q,policy,scope,copies)
            if got==z[q]:
                M['value_agrees']+=prob
                if receipt: M['qualified']+=prob
            if receipt and got!=z[q]: M['false_claim']+=prob
            if got is None: M['abstained']+=prob
            for key,val in io.ops.items(): M[key]+=val*prob
            cap=max(cap,io.reads)
    keys=('qualified','value_agrees','false_claim','abstained','volatile_hit','volatile_miss',
          'durable_read','status_only','paid_source','volatile_write','mul','sub','inv')
    return dict({key:str(M[key]) for key in keys},cap=R,worst_actual_calls=cap,
                resident_word_epochs=k,logical_operand_buffer_reservation=buf,
                timing=timing,hazard=mode)
out={name:score_case(x) for name,x in cases.items()}
assert [a['qualified'] for a in out.values()]==want
assert out['no_read_constant']['value_agrees']=='1/17'
assert out['matched_source_R2']['paid_source']==out['stale_source_R2']['false_claim']=='1/4'
assert out['local_R4']['worst_actual_calls']==4 and out['dense_R8']['worst_actual_calls']==8
assert all(sum(w*mask[i] for mask,w in erasures(model))==p for i in range(n) for model in ('iid','latch'))
print(json.dumps(out,indent=2))
