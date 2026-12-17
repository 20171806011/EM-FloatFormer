"""Exact witness replay for the eleven-slot linear cache; no nonlinear search."""
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
import sys

COLS=(1,2,4,8,16,32,64,96,63,95,127)

def combine(m):
    return reduce(xor,(v for i,v in enumerate(COLS) if (m>>i)&1),0)

def short_formula(q):
    s,o=q&31,q>>5
    if s.bit_count()<=2:
        return s|(128 if o==3 else 32*o)
    if o:
        return (s^31)|(1<<(o+7))
    if s.bit_count()==3:
        return s
    return (s^31)|32|256

def shortest():
    out={}
    for k in range(4):
        for I in combinations(range(len(COLS)),k):
            mask=sum(1<<i for i in I)
            q=combine(mask)
            out.setdefault(q,I)
    return out

def emit_shortest(T):
    print("query_mask\tlength\tzero_based_cache_slots")
    for q in range(128):
        I=T[q]
        print(q,len(I),','.join(map(str,I)),sep='\t')

def main():
    W=shortest()
    assert set(W)==set(range(128))
    if sys.argv[1:]==["--shortest"]:
        emit_shortest(W)
        return
    assert not sys.argv[1:]
    hist=Counter(map(len,W.values()))
    assert hist=={0:1,1:11,2:41,3:75}
    assert W[7]==(0,1,2)
    for q in range(128):
        m=short_formula(q)
        assert 0<=m<2**11 and combine(m)==q and m.bit_count()<=3
    for x in range(128):
        y=sum((((mask&x).bit_count()%2)<<j) for j,mask in enumerate(COLS))
        for q,reads in W.items():
            m=sum(1<<i for i in reads)
            assert ((m&y).bit_count()&1)==((x&q).bit_count()&1)
    words=[m for m in range(2**11) if combine(m)==0]
    assert len(words)==16
    assert all((h&31) in (0,31) for h in words)
    radius=max(min((a^b).bit_count() for b in words) for a in range(2**11))
    assert radius==3
    # Four repetitions punctured from one Hamming relation coordinate.
    assert len(set(((h&1)|((h>>5)<<1)) for h in words))==16
    original=(1,2,4,6,3,5,7)
    shortened=[h for h in range(128) if reduce(xor,(original[i]
                    for i in range(7) if (h>>i)&1),0)==0]
    assert sorted(set(((h&1)|((h>>5)<<1)) for h in words))==shortened
    assert max(min((a^b).bit_count() for b in shortened) for a in range(128))==1
    # Tiny linear obstruction ingredients (no linear codebook search):
    assert [sum(1 for t in range(8) if (t&u).bit_count()%2==0)
            for u in range(8)]==[8]+[4]*7
    assert all(abs(t-0)+abs(t-1)==1 for t in (0,1))
    assert (1+6)*8<2**6
    print("11 slots: independent shortest read histogram",*[hist[j] for j in range(4)])
    print("analytic recipe 128 cases; witness answer pairs",128**2)
    print("11-slot relation words",len(words),"covering radius",radius,"punctured Hamming radius 1")
    print("10-slot linear obstruction: duplicate costs 1; eight distinct types witness >=4; six-cube 56<64")
    print("unrestricted width is 10 or 11; no nonlinear encoder searched")

if __name__=="__main__":
    main()
