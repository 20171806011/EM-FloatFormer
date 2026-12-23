from fractions import Fraction as F
from itertools import product
from collections import defaultdict,Counter
import json
pg=(F(1,16),F(3,8))
def events(eps,tag_error):
    out=[]
    for c,a,b,p,h0 in product(range(2),repeat=5):
        for z in (range(2) if eps is not None else (0,)):
            w=F(1,8)*(pg[c] if p else 1-pg[c])*(tag_error if h0 else 1-tag_error)
            if eps is not None: w*=eps if z else 1-eps
            if w:
                out.append((a,b,p,c^h0,p^z if eps is not None else None,w))
    assert sum(e[-1] for e in out)==1
    return out
def enum(eps,q,early):
    E=events(eps,q); pairs={}
    # Mode-specific Bayes error contributions for every installed map and H.
    for m,h,j in product(range(16),range(2),range(2)):
        store=defaultdict(lambda:[F(0),F(0)])
        for a,b,p,g,w,a_weight in E:
            if g!=h: continue
            label=m>>(2*a+b)&1
            wanted,opp=(a,b) if j==0 else (b,a)
            store[label,opp^p,w][wanted]+=a_weight
        pairs[m,h,j]=sum(min(x) for x in store.values())
    best=F(1)
    for ms in (product(range(16),repeat=2) if early else ((m,m) for m in range(16))):
        worst=max(sum(pairs[ms[h],h,j] for h in (0,1)) for j in (0,1))
        best=min(best,worst)
    return best
rows=[]
for label,e,q,pred in (
    ('no_phase_ticket',None,F(0),(F(5,32),F(7,32))),
    ('weak',F(3,10),F(0),(F(5,32),F(29,160))),
    ('strong',F(1,8),F(0),(F(3,32),F(3,32))),
    ('trusted_true',F(0),F(0),(F(0),F(0))),
    ('no_phase_ticket_noisy_K1',None,F(1,4),(F(25,128),F(7,32)))):
    got=enum(e,q,True),enum(e,q,False)
    assert got==pred
    rows.append([label,*map(str,got)])
def diagnose(root,selected_id,selected_sign,u,true_p,has_truth=True):
    if not has_truth: return 'NO_COVERAGE',None
    rel=u^selected_sign^true_p
    if root!=selected_id: return 'SOURCE_MISMATCH',rel
    return ('ABSTRACTION_RESIDUAL' if rel else 'VALID_ON_ROOT'),rel
counts={label:Counter() for label in ('wrong_source','invalid_abstraction','without_truth')}
miss=F(0); cases=0
for a,b,p,c,z,twin,j in product(range(2),repeat=7):
    val,opp=(a,b) if j==0 else (b,a)
    Fflip=opp^twin
    u0=twin^p
    u1=opp^p^Fflip
    assert u0==u1
    pilot=p^z; label=a^b
    guess0,guess1=label^u0^pilot,label^u1^pilot
    assert guess0==guess1
    w=F(1,32)*(pg[c] if p else 1-pg[c])*(F(3,10) if z else F(7,10))
    miss+=w*(guess0!=val)
    d0=diagnose('R','T',twin,u0,p)
    d1=diagnose('R','R',opp,u1,p)
    d2=diagnose('R','R',opp,u1,p,False)
    for name,result in zip(counts,(d0,d1,d2)):
        counts[name][result[0]]+=w
        if result[1] is not None: counts[name]['relative_phase_residual']+=w*result[1]
    assert d0[1]==0 and d1[1]==Fflip
    cases+=1
assert miss==F(1,2)
assert counts['wrong_source']['SOURCE_MISMATCH']==1
assert counts['invalid_abstraction']['ABSTRACTION_RESIDUAL']==F(1,2)
assert counts['without_truth']['NO_COVERAGE']==1
print(json.dumps(dict(columns=['case','early_context_minimax','late_context_minimax'],
     frontier=rows,two_bit_no_phase_ticket_error='0',pointwise_paired_fault_cases=cases,
     pooled_equal_error=str(miss),diagnoses={k:{x:str(t) for x,t in v.items()} for k,v in counts.items()}),indent=2))
