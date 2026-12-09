"""Exact small checks of the complete late-retraction response signatures."""
from itertools import combinations, permutations, product
from math import perm

def run():
    n_cases=n_states=0
    for m in range(1,7):
        for k in range(min(2,m-1)+1):
            for labels in (1,2,3):
                masks=[frozenset(S) for r in range(k+1) for S in combinations(range(m),r)]
                signatures=set()
                for ids in permutations(range(m),k+1):
                    for L in product(range(labels),repeat=k+1):
                        prefix=list(zip(ids,L))
                        signature=tuple(next(x for x in prefix if x[0] not in S) for S in masks)
                        assert signature not in signatures
                        signatures.add(signature)
                assert len(signatures)==perm(m,k+1)*labels**(k+1)
                n_cases+=1
                n_states+=len(signatures)
    for k in range(3):
        n=perm(32,k+1)*2**(k+1)
        print('k=',k,'single signatures=',n,'two groups bits=',
              [((n**j)-1).bit_length() for j in (1,2)])
    print('verified',n_cases,'parameter cases and',n_states,'prefix states')

if __name__=='__main__': run()
