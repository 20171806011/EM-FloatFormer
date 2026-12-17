"""Independent integer checks. No source encoder search or measurement."""
from itertools import combinations_with_replacement
from collections import Counter
from functools import reduce
from operator import xor

def certificate(a):
    # Independent subset enumeration; choose a high-weight source lift,
    # not a low-multiplicity bucket of a parity presumed to be high.
    p=[reduce(xor,(j for i,j in enumerate(a) if q>>i&1),0) for q in range(128)]
    pairs=Counter(p[q] for q in range(128) if q.bit_count()==2)
    raw={0,*a}
    return next((q,p[q],pairs[p[q]]) for q in range(128)
                if q.bit_count()>=4 and p[q] not in raw and pairs[p[q]]<=1)

def main():
    stats=Counter()
    for rows in combinations_with_replacement(range(8),4):
        a=[1,2,4,8]+[sum(((r>>i)&1)<<j for j,r in enumerate(rows)) for i in range(3)]
        q,z,n=certificate(a)
        stats[n]+=1
    assert sum(stats.values())==330
    print('rank-four sorted profiles:',sum(stats.values()),
          'first high-query witness with no raw pair:',stats[0],
          'first high-query witness with one raw pair:',stats[1])
    counts=Counter()
    for f in range(256):
        bad=[d for d in range(1,8) if sum(((f>>x)^(f>>(x^d)))&1 for x in range(8))!=4]
        assert bad
        counts[len(bad)]+=1
    print('3-bit Boolean truth tables:',sum(counts.values()),
          'with all seven nonzero derivatives balanced:',0)

if __name__=='__main__':main()
