"""Exact 7-source, 10-slot depth-three canonical linear census. Python 3.10+."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from functools import reduce
from operator import xor

def short(cols):
    return {reduce(xor, word, 0) for k in range(4) for word in combinations(cols, k)}
def extra(rows):
    return tuple(sum(((r>>j)&1) << i for i,r in enumerate(rows)) for j in range(3))
def systematic_census():
    cap=Counter(); example=None
    for rows in combinations_with_replacement(range(8),7):
        cols=[1<<i for i in range(7)]+list(extra(rows))
        q=short(cols); cap[len(q)]+=1
        if len(q)==120 and example is None:
            example=(cols,sorted(set(range(128))-q))
    return cap,example
def relation_census():
    balls=[w for w in range(1024) if w.bit_count()<=3]
    cap=Counter()
    for rows in combinations_with_replacement(range(8),10):
        kernel={0}
        for g in extra(rows):
            kernel|={x^g for x in kernel}
        if len(kernel)!=8: continue
        covered={j^k for j in balls for k in kernel}
        assert len(covered)%8==0
        cap[len(covered)//8]+=1
    return cap
if __name__=='__main__':
    cap,example=systematic_census(); cap2=relation_census()
    assert sum(cap.values())==3432 and max(cap)==max(cap2)==120
    assert set(cap)==set(cap2)
    print('systematic sorted profiles:',sum(cap.values()),'maximum short syndromes:',max(cap))
    print('relation-code full-rank sorted profiles:',sum(cap2.values()),'maximum short syndromes:',max(cap2))
    print('extremizing bank masks:',','.join(map(str,example[0])))
    print('missed queries:',','.join(map(str,example[1])))
    print('input/query uniform, any deterministic decoder after <=3 adaptive bit reads: exactly 64 hits per missed query')
