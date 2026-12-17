from itertools import product
from fractions import Fraction
from math import prod

def product_support(cell,n):
    m=len(cell)
    counts=[sum((v>>i)&1 for v in cell) for i in range(n)]
    return all(prod(a if v>>i&1 else m-a for i,a in enumerate(counts))
               == (m**(n-1) if v in cell else 0)
               for v in range(1<<n))

total=0
for n in range(1,5):
    universe=set(range(1<<n))
    expected={sum(1<<v for v in universe if (v>>j&1)==a)
              for j,a in product(range(n),(0,1))}
    equality=set()
    for mask in range(1<<(1<<n)):
        total+=1
        if mask.bit_count()!=1<<(n-1):
            continue
        cell={v for v in universe if mask>>v&1}
        if product_support(cell,n) and product_support(universe-cell,n):
            equality.add(mask)
    assert equality==expected
    optimum=1-Fraction(1,n)
    print(f"n={n}; {len(equality)} equality maps; optimum={optimum}; seed_support={n}")
print(f"{total} exact deterministic-map checks")
