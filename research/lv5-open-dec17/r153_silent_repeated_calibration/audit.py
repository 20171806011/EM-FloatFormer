from itertools import combinations,product
from fractions import Fraction as F
from collections import defaultdict
import json

def center(x,m=7):
    syndrome=0
    for i in range(m):
        if x>>i&1: syndrome^=i+1
    return x^(1<<(syndrome-1) if syndrome else 0)
def observations(x,S):
    return tuple(x>>i&1 for i in S)
parts=defaultdict(list)
for v in range(128):parts[center(v)].append(v)
assert len(parts)==16 and set(map(len,parts.values()))=={8}
seen={}
for X,S,flip in product(range(128),combinations(range(7),3),(0,1)):
    Z=observations(X,S)
    reply=tuple(z^flip for z in Z)
    c=center(X)
    w=seen.setdefault((c,S,reply),Z)
    assert w==Z
assert len(seen)==16*35*8==4480
# Identical M and first TWO reads, different true outputs; fixed third
# reply breaks that pair. No label "true X" enters the decoder key.
S=(0,1)
a=1;b=2
assert a!=b and center(a)==center(b)==0
assert observations(a,S)==tuple(z^1 for z in observations(b,S))
assert observations(a,(0,1,2))!=tuple(z^1 for z in observations(b,(0,1,2)))
# Weighted pooled distortion with 3 equally large independently inverted
# groups reduces to fair representative vector, optimize all two labels.
best=min(F(sum(min((x^y).bit_count(),(x^z).bit_count()) for x in range(8)),24)
         for y,z in combinations(range(8),2))
assert best==F(1,4)
D=F(0);weights=(3,3,3)
for ori,rel in product(product((0,1),repeat=3),product((0,1),repeat=6)):
    majority=int(sum(ori)>=2)
    cells=[(ori[g],ori[g]^rel[2*g],ori[g]^rel[2*g+1]) for g in range(3)]
    dec=[(majority,majority^rel[2*g],majority^rel[2*g+1]) for g in range(3)]
    D+=F(sum(x!=y for row,out in zip(cells,dec) for x,y in zip(row,out)),9*2**9)
assert D==best
print(json.dumps({'m7_k3_batch_labels':len(parts),'m7_k3_batch_bits':4,
    'raw_anchor_bits_for_every_k3_set':5,'fresh_or_first_deadline_bits':7,
    'legal_shared_reply_histories':8960,'unique_label_subset_reply_keys':len(seen),
    'two_reads_can_be_ambiguous_but_third_separates':True,
    'equal_three_group_onebit_pooled_best':str(D),'raw_one_group_anchor_pooled':'1/3',
    'paid_true_label_and_archive_zeroerror':'B+a>=group_count'},indent=2))
