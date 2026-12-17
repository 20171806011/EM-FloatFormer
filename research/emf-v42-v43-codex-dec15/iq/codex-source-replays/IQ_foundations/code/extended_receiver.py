#!/usr/bin/env python3
"""Standalone CPU waveform regression for the extra constructive bounds."""
from iq_receiver import wave,sense
from iq_syndrome import encode,accepts,flat
from collections import Counter
from itertools import product
import json,random
def direct(ref,label,bits):
    # Complete candidate set for the specified small test vectors.
    # Only the selected coordinates can have cost <=1.7. Outside them
    # a second negative is impossible for the two-smallest rule, and at
    # least one small coordinate is always present.
    maybe=[i for i,x in enumerate(ref) if abs(x)<2]
    assert 1<=len(maybe)<=8
    for flips in product((0,1),repeat=len(maybe)):
        q=ref.copy()
        for j,u in zip(maybe,flips):
            if u:q[j]=-q[j]
        if encode(q,bits)!=label:continue
        signed=[x if y>=0 else -x for x,y in zip(ref,q)]
        if bits==16:
            if sum(max(0,-y)for y in signed)<=1.7:return True
        elif bits==14:
            if sum(sorted(signed)[:2])>=.35:return True
        else:
            if min(signed)>=.22:return True
    return False
def enumerate16(x,label):
    # Separate recursive list search. Directly re-encode the selected
    # candidate to verify its old label rather than trust the DP traceback.
    items=sorted((abs(z),j)for j,z in enumerate(x)if abs(z)<=1.70)
    col=flat(16)
    def visit(start,budget,gap):
        if gap==0:return []
        for i in range(start,len(items)):
            cost,j=items[i]
            if cost>budget:break
            w=visit(i+1,budget-cost,gap^col[j])
            if w is not None:return [j]+w
    w=visit(0,1.70,label^encode(x,16))
    if w is not None:
        y=x.copy()
        for j in w:y[j]=-y[j]
        assert encode(y,16)==label
        assert sum(abs(x[j])for j in w)<=1.70
    return w

def main():
    rng=random.Random(7810)
    checked=0;matches=0
    for bits in (12,14,16):
        for _ in range(42):
            x=[rng.choice([-4.,4.])for _ in range(384)]
            J=rng.sample(range(384),rng.randint(1,8))
            for i in J:x[i]=rng.choice([-1,1])*rng.randint(1,12)/16
            h=encode(x,bits)
            for label in [h,rng.randrange(1<<bits),h^flat(bits)[J[0]],h^flat(bits)[min(J,key=lambda j:abs(x[j]))]]:
                y=accepts(x,label,bits)
                assert y==direct(x,label,bits)
                checked+=1;matches+=y
    rng=random.Random(20261215);counts=Counter();failures=[]
    policies=[(12,5),(14,4),(16,2)]
    for n in range(128):
        word=[rng.randrange(4)for _ in range(192)]
        edit=word.copy()
        for i in rng.sample(range(192),2):edit[i]^=rng.randrange(1,4)
        a=sense([wave(word,rng)for _ in range(6)])
        labels={b:encode(a,b)for b,r in policies}
        del a
        for ok,z in [(True,word),(False,edit)]:
            waves=[wave(z,rng)for _ in range(6)]
            for b,r in policies:
                x=sense(waves[:r])
                hit=accepts(x,labels[b],b)
                witness=enumerate16(x,labels[b])if b==16 else None
                if b==16:assert hit==(witness is not None)
                counts['b%d_R%d_%s_%s'%(b,r,'present'if ok else 'edit2','accept'if hit else 'reject')]+=1
                if hit!=ok:failures.append(dict(mother=n,bits=b,R=r,present=ok,accepted=hit,
                       matching_flips=witness,old_label=labels[b],hard_candidate=encode(x,b),
                       cost_of_matching_flips_1e6=round(1e6*sum(abs(x[j])for j in witness))if witness is not None else None))
    return dict(scope='CPU binary64 smoke test only, 128 synthetic old words and ONE true plus ONE edit each',
                independent_16bit_list_searches=256,exhaustive_candidate_comparisons=checked,comparison_accepts=matches,
                counts=counts,failures=failures)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(main(),indent=2,sort_keys=True))
