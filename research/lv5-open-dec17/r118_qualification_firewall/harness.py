from dataclasses import dataclass
from fractions import Fraction as F
from random import Random
from pathlib import Path
import itertools as it,json
PLAN=json.loads(Path(__file__).with_name('plan.json').read_text())
ARMS=('fresh','latched','wire_inversion','reader_inversion','weak_positive','weak_negative')
@dataclass(frozen=True)
class Raw:
    root: int
    banks: tuple
@dataclass(frozen=True)
class Sealed:
    root: int
    code: tuple
@dataclass(frozen=True)
class Truth:
    root: int
    target: tuple
@dataclass(frozen=True)
class Proxy:
    root: int
    label: tuple

def pair(evaluated_root, packet):
    return None if evaluated_root!=packet.root else packet

def majority(values):
    return int(sum(values)>len(values)//2)
def raw_first(raw, j):
    a,b=raw.banks[j]
    return a[0]^b[0]
def seal(raw):
    return Sealed(raw.root,tuple(majority(a)^majority(b) for a,b in raw.banks))
def read(packet,j,reader_fault=False):
    return packet.code[j]^(reader_fault and j==1)

def generator(phys,arm):
    rng=Random(PLAN['seed_base']+phys)
    truth=[];bank_data=[];weak=[]
    for j in range(PLAN['banks']):
        T,K=rng.randrange(2),rng.randrange(2)
        noise=[[rng.randrange(4)==0 for _ in range(PLAN['copies_per_link'])] for _ in range(2)]
        qdraw=rng.randrange(16)
        truth.append(T)
        if arm.startswith('weak'):
            g=1 if arm=='weak_positive' else -1
            # Common fair agreement and common conditional draw across both
            # arms; the true source T is the same, direction of X can change.
            agreement=1 if qdraw%2==0 else -1
            x=1 if qdraw//2 < 4+g+agreement else -1
            z=agreement*x
            bits=(K,T^K^(x==-1))
            bank_data.append(tuple((int(b),)*3 for b in bits))
            weak.append(T^(z==-1))
        else:
            bits=(K,T^K)
            bank_data.append(tuple(tuple(int(b^ns[0 if arm=='latched' else i]^(arm=='wire_inversion' and j==1 and link==0))
                                              for i in range(3))
                                        for link,(b,ns) in enumerate(zip(bits,noise))))
    return Raw(phys,tuple(bank_data)), Truth(phys,tuple(truth)), (Proxy(phys,tuple(weak)) if weak else None)

def show(n,k):
    return dict(hits=k,eligible=n,rate=str(F(k,n)) if n else "no_coverage")
def run(arm):
    t=PLAN['slots']; packets={}; raws={}; vault={}; proxies={};seen=set()
    counters=dict(attempted=t,independent_reset=0,transport_missing=0,duplicate_rejected=0,usable_report_roots=0,
                  score_copies=0,anchor_attempted=0,anchor_delivered=0,anchor_missing=0,
                  matched_truth_pairs=0,unpaired_anchor=0,weak_pairs=0,weak_missing=0,
                  stale_challenges=0,stale_routes_rejected=0,stale_partner_unavailable=0)
    # All seals constructed before the late bank request is consulted.
    for slot in range(t):
        phys=PLAN['duplicate_root'] if slot==PLAN['duplicate_slot'] else slot
        if phys in seen:
            counters['duplicate_rejected']+=1; continue
        seen.add(phys)
        raw,key,proxy=generator(phys,arm)
        counters["independent_reset"]+=1
        if slot%PLAN['truth_anchor_period']==0:
            counters['anchor_attempted']+=1
            if slot%PLAN['truth_missing_period']==0:counters['anchor_missing']+=1
            else:counters['anchor_delivered']+=1;vault[slot]=key
        if slot in PLAN['missing_transport']:
            counters['transport_missing']+=1;continue
        counters['usable_report_roots']+=1;raws[slot]=raw;packets[slot]=seal(raw)
        counters['score_copies']+=sum(len(y) for bank in raw.banks for y in bank)
        if proxy is not None:
            if slot%PLAN['weak_missing_period']==0:counters['weak_missing']+=1
            else:proxies[slot]=proxy
    matched=retained=one=swap=swap_n=stale=stale_n=weak=rep=rep_n=0
    for slot,x in raws.items():
        j=slot%2;p=packets[slot]
        for bank in x.banks:
            for n in bank:
                rep+=n[0]==n[1]; rep_n+=1
        if slot in proxies:
            pr=pair(p.root,proxies[slot]);assert pr is not None
            counters['weak_pairs']+=1
            weak+=read(p,j,arm=='reader_inversion')==pr.label[j]
        if slot not in vault:continue
        k=vault[slot]; assert pair(k.root,p) is not None
        counters['matched_truth_pairs']+=1
        one+=raw_first(x,j)==k.target[j]
        retained+=read(p,j)==k.target[j]
        matched+=read(p,j,arm=='reader_inversion')==k.target[j]
        if k.target[0]!=k.target[1]:
            swap_n+=1
            swap+=read(p,1-j,arm=='reader_inversion')==k.target[1-j]
        alt=packets.get(slot^PLAN['stale_partner_xor'])
        if alt is None:
            counters['stale_partner_unavailable']+=1;continue
        counters['stale_challenges']+=1
        assert pair(k.root,alt) is None
        counters['stale_routes_rejected']+=1
        stale_n+=1
        stale+=read(alt,j,arm=='reader_inversion')==k.target[j]
    counters['unpaired_anchor']=counters['anchor_delivered']-counters['matched_truth_pairs']
    n=counters['matched_truth_pairs']
    return dict(ledger=counters, scores=dict(raw_one=show(n,one),retained=show(n,retained),
           reader=show(n,matched),counterfactual_other_bank=show(swap_n,swap),
           first_two_repeat_agreement=show(rep_n,rep),weak=show(counters['weak_pairs'],weak),
           isolated_wrong_root_control=show(stale_n,stale)))

def exact():
    fresh=latched=one=rep=F(0)
    for bits in it.product((0,1),repeat=6):
        a,b=bits[:3],bits[3:];w=F(3**(6-sum(bits)),4**6)
        fresh+=w*(majority(a)==majority(b));latched+=w*(a[0]==b[0])
        one+=w*(a[0]==b[0]);rep+=w*(a[0]==a[1])
    assert (fresh,latched,one,rep)==(F(377,512),F(5,8),F(5,8),F(5,8))
    wb={}
    for g in (1,-1):
        joint={z:F(0) for z in it.product((1,-1),repeat=2)}; true=F(0)
        for x,z,T in it.product((1,-1),repeat=3):
            w=F(4+g*x+z,32)
            joint[T*x,T*z]+=w;true+=w*(x==1)
        assert set(joint.values())=={F(1,4)}
        wb[str(g)]=dict(weak_match='1/2',truth_match=str(true))
    return dict(fresh_retained=str(fresh),latched_retained=str(latched),one_copy=str(one),
                fresh_repeat_agreement=str(rep),latched_repeat_agreement='1',independent_stale='1/2',
                wire_retained='1/2',reader_fault_retained=str(fresh),
                either_fault_final='1/2',weak_orientations=wb)
records={arm:run(arm) for arm in ARMS}
for phys in range(PLAN['slots']):
    wire,key,_=generator(phys,'wire_inversion')
    normal,k2,_=generator(phys,'reader_inversion')
    assert key==k2
    assert all(read(seal(wire),j)==read(seal(normal),j,True) for j in (0,1))
    wp,t1,lp=generator(phys,'weak_positive')
    wn,t2,ln=generator(phys,'weak_negative')
    assert t1==t2
    assert all((read(seal(wp),j)^lp.label[j])==(read(seal(wn),j)^ln.label[j]) for j in (0,1))
assert records['weak_positive']['scores']['weak']==records['weak_negative']['scores']['weak']
assert records['wire_inversion']['scores']['reader']==records['reader_inversion']['scores']['reader']
assert records['wire_inversion']['scores']['retained']!=records['reader_inversion']['scores']['retained']
assert all(v['ledger']['stale_challenges']==v['ledger']['stale_routes_rejected'] for v in records.values())
assert all(v['ledger']['unpaired_anchor']==1 and v['ledger']['stale_partner_unavailable']==1 for v in records.values())
print(json.dumps(dict(exact=exact(),fixed_realization=records),sort_keys=True,indent=2))
