"""Enumerate quotient classes for old-only and future-reset protocols."""
from itertools import product
cases=states=0
for m in range(2,8):
    for n in range(2,6):
        # Star readout is connected and identifies every pair difference.
        ordinary=set(); allowed_reset=set(); reset_only=set()
        for x in product(range(m),repeat=n):
            rel=tuple((v-x[0])%m for v in x[1:])
            # Site 0 is set to known angle 0. Preserve the old task family.
            change=x[1:]
            ordinary.add(rel)
            reset_only.add(change)
            allowed_reset.add((rel,change))
            x2=tuple((v+1)%m for v in x)
            assert rel==tuple((v-x2[0])%m for v in x2[1:])
            assert change!=x2[1:]
            # Test modulo result of an increment at every location including ref.
            for j in range(n):
                y=list(x); y[j]=(x[j]+1)%m
                ref=tuple((v-y[0])%m for v in y[1:])
                assert ref==tuple((v+(i==j)-(j==0))%m for i,v in enumerate(rel,1))
        assert len(ordinary)==len(reset_only)==m**(n-1)
        assert len(allowed_reset)==m**n
        cases+=1; states+=m**n
print(cases,'parameter choices;',states,'source vectors')
print('For M=256,n=3: relative/increment=16 bits; old and reset=24 bits')
