import json
from pathlib import Path
from itertools import product
from collections import Counter
P=json.loads(Path(__file__).with_name('PLAN.json').read_text())
def dot(a,b):
    return (a&b).bit_count()&1
def ev(A,x):
    return (A[0] if x&1 else 0)^(A[1] if x&2 else 0)
class PrivateScorer:
    def __init__(self,A):
        self.__A=A
    def acquire(self,x):
        y=ev(self.__A,x)
        return tuple(int(y==j)^dot(1,x) for j in range(4))
    def withheld_gate(self,A):
        return all([ev(A,x)==ev(self.__A,x) for x in P['withheld_contexts']])
    def score(self,word,x,recover):
        a=x|(ev(self.__A,x)<<2)
        return recover(a), (word&1)^dot(a,word>>1)
def install(rows):
    if any(source!=x for x,source,_ in rows):
        return None
    mapping={}
    for x,_,ticket in rows:
        minority=min((0,1),key=ticket.count)
        assert ticket.count(minority)==1
        mapping[x]=ticket.index(minority)
    A=[mapping[1],mapping[2]]
    assert all(ev(A,x)==mapping[x] for x,_,_ in rows)
    return A
def split(raw,width):
    x=raw&1
    u=raw>>1
    mask=(1<<width)-1
    cells=[x^dot(j,u&mask) for j in range(1<<width)]
    cells += [dot(j,u>>width) for j in range(1<<width)]
    return cells
def production(disposition,A,maxbits,scorer):
    if disposition=='NO_COVERAGE':
        return (0,0,0,0)
    reads=wrong=tasks=0
    cap=0
    for raw in range(32):
        if disposition=='AMBIENT':
            width=2
            cells=split(raw,width)
        else:
            width=1
            uv=raw>>1
            projected=sum(dot(a,uv)<<i for i,a in enumerate([1|(A[0]<<2),2|(A[1]<<2)]))
            cells=split((raw&1)|(projected<<1),width)
        cap=len(cells)
        assert cap<=maxbits
        for x in range(4):
            accessed=[]
            def rec(a):
                if width==1:
                    if a>>2!=ev(A,a&3):
                        assert disposition=='UNQUALIFIED_NEGATIVE'
                        return 0
                    a&=3
                i=a&((1<<width)-1)
                j=(1<<width)+(a>>width)
                accessed.extend([i,j])
                return cells[i]^cells[j]
            pred,answer=scorer.score(raw,x,rec)
            assert len(accessed)<=P['late_paid_read_cap']
            reads+=len(accessed)
            wrong+=pred!=answer
            tasks+=1
    return cap,tasks,wrong,reads
scorer=PrivateScorer(P['trusted_graph'])
Xs=P['qualification_contexts']
swap=P['hidden_receiver_partner_swap']
tickets=[scorer.acquire(x) for x in Xs]
assert Counter(tickets)==Counter(tickets[i] for i in swap)
out={}
for tag,perm,ids,maxbits,use_gate in [('clean',Xs,True,8,True),('visible_mismatch',swap,True,8,True),
        ('hidden_mismatch',swap,False,8,True),('hidden_no_room',swap,False,4,True),
        ('no_audit_negative',swap,False,4,False)]:
    rows=[(x,partner if ids else x,tickets[partner]) for x,partner in zip(Xs,perm)]
    A=install(rows)
    withheld=0
    if A is None:
        status='AMBIENT' if maxbits>=8 else 'NO_COVERAGE'
    elif not use_gate:
        status='UNQUALIFIED_NEGATIVE'
    else:
        withheld=len(P['withheld_contexts'])
        status='COMPACT' if scorer.withheld_gate(A) else ('AMBIENT' if maxbits>=8 else 'NO_COVERAGE')
    cap,n,wrong,reads=production(status,A,maxbits,scorer)
    out[tag]=[status,cap,len(rows)*4,withheld,n,wrong,reads]
assert out==P['expected']
# Exhaust whole-ticket invariance, all basis-verified errors and exact uniform-rank formula.
pairs=cases=0
for A in product(range(4),repeat=2):
    base=PrivateScorer(A)
    for L in product(range(1,4),repeat=2):
        if L[0]==L[1]:continue
        wrong_A=[ev(A,z) for z in L]
        orig=[base.acquire(x) for x in range(4)]
        shuffled=[base.acquire(ev(L,x)) for x in range(4)]
        assert Counter(orig)==Counter(shuffled)
        diffs={ev(A,x)^ev(wrong_A,x) for x in range(4)}
        rank=len(diffs).bit_length()-1
        assert base.withheld_gate(wrong_A)==(rank==0)
        for J in (1,2,3):
            misses=sum(all(ev(A,x)==ev(wrong_A,x) for x in xs) for xs in product(range(4),repeat=J))
            assert misses==2**((2-rank)*J)
            cases+=4**J
        pairs+=1
print(json.dumps(dict(policy_ledger=out,full_ticket_marginals_equal=True,
    immutable_tickets=tickets,qualification_address_routing_bits_per_case=16*(2+2),
    withheld_response_bits_per_certified_attempt=2*2,pairing_maps=pairs,
    independent_heldout_patterns=cases),indent=2))
