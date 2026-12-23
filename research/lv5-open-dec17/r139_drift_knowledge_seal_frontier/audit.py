from itertools import product,combinations
import json

def images(S,t):
    v=(1<<t)-1
    return len({i&v for i in S}),len({i>>t for i in S})
def best_partition(t,B):
    # Arbitrary nonlinear partitions for one metadata bit.
    F=list(range(1<<(2*t)))
    best=1<<(2*t); n=0
    for mask in range(1<<(len(F)-1)):
        a=[0]+[j for j in F[1:] if mask>>(j-1)&1]
        b=[j for j in F[1:] if not(mask>>(j-1)&1)]
        z=max(max(images(g,t)) for g in (a,b) if g)*(1<<t)
        best=min(best,z)
        n+=1
    assert best==1<<(2*t)
    return n
def mul(H,x): return sum(((h&x).bit_count()%2)<<i for i,h in enumerate(H))
def hmat(m,spaces,k):
    for H in product(range(1<<m),repeat=k):
        if all(len({mul(H,x) for x in S})==len(S) for S in spaces): return H
    raise AssertionError('missing common code')
def coordinate_span(indices):
    return tuple(sum(w<<i for w,i in zip(bits,indices)) for bits in product((0,1),repeat=len(indices)))
checks=0
tables={}
for t in (1,2):
    m=2*t; N=1<<m
    for known_case in (False,True):
        widths=[]
        for b in range(m+1):
            row=[]
            for K in range(m+1):
                records=[]
                for late in (0,1):
                    overwrite=tuple(range(late*t,(late+1)*t))
                    other=tuple(i for i in range(m) if i not in overwrite)
                    trained=(other[:b] if known_case else
                             tuple(range((b+1)//2))+tuple(range(t,t+b//2)))
                    free_phase=overwrite+tuple(i for i in other if i not in trained)
                    audited=free_phase[:K]
                    resid=tuple(i for i in free_phase if i not in audited)
                    records.append((trained,free_phase,audited,resid))
                k=max(len(x[-1]) for x in records)
                want=max(0,(max(t,m-b) if known_case else m-b//2)-K)
                assert k==want
                row.append(m+k)
                Hset=(hmat(m,[coordinate_span(x[-1]) for x in records],k),) if not known_case else tuple(
                    hmat(m,[coordinate_span(x[-1])],k) for x in records)
                for idx,(trained,phase,aud,resid) in enumerate(records):
                    H=Hset[idx if known_case else 0]
                    lookup={}
                    for a,b0 in product(range(N),repeat=2):
                        M=(a^b0,mul(H,b0))
                        for z in range(N):
                            hint=tuple((z>>i)&1 for i in trained)
                            heard=tuple((z>>i)&1 for i in aud)
                            # Every phase z legal for at least the old phase matching it;
                            # h fixes the trained surviving coords, overwritten may differ.
                            if any(((z>>i)&1)!=u for i,u in zip(trained,hint) if i not in phase):
                                raise AssertionError
                            # Explicitly enumerate ignored, stale metadata from overwritten old positions.
                            stale=[i for i in trained if i in phase]
                            for hh in coordinate_span(stale):
                                old_hint=tuple(((z^hh)>>i)&1 for i in trained)
                                for q,(opp,target) in enumerate(((b0,a),(a,b0))):
                                    key=q,M,old_hint,heard,opp^z
                                    assert lookup.setdefault(key,target)==target
                                    checks+=1
                widths.append(row) if K==m else None
        tables[(str(t)+('_early_case' if known_case else '_late_case'))]=widths
# Missing address case: baseline m=3, V={0,1}, dim phase projection 1
# (equal shift), one audit; H must distinguish erased payload index 2.
m=3; H=[4]
lost={}
for a,b,z,mode in product(range(8),range(8),(0,3),(0,1)):
    M=a^b,mul(H,b)
    target,opp=(a,b) if mode==0 else (b,a)
    key=mode,M,(opp^z)&3,z&1
    assert lost.setdefault(key,target)==target
assert tables['1_late_case']==[[4,3,2],[4,3,2],[3,2,2]]
assert tables['1_early_case']==[[4,3,2],[3,2,2],[3,2,2]]
print(json.dumps({'nonlinear_1bit_hint_partitions':[best_partition(t,1) for t in (1,2)],
 'legal_delayed_branch_reconstructions':checks,'widths':tables,'erased_fixture_width':4,
 'erased_fixture_decoding_table_entries':len(lost)},indent=2))
