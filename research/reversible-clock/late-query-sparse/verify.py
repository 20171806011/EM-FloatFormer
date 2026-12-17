from fractions import Fraction
from math import log2
from itertools import product

def conditional_power(mask, j):
    weights = (225,15,15,1)
    out = Fraction(1)
    for c in (0,1):
        a,b = (sum(w for s,w in enumerate(weights) if (mask>>s)&1 == c and (s>>j)&1 == v)
               for v in (0,1))
        out *= Fraction((a+b)**(a+b),a**a*b**b)
    return out

def total(mask):
    return conditional_power(mask,0)*conditional_power(mask,1)

def printable(power):
    return (log2(power.numerator)-log2(power.denominator))/256

opt = min(map(total,range(16)))
assert [m for m in range(16) if total(m)==opt] == [1,14]
assert conditional_power(14,0)==conditional_power(14,1)
assert total(14)<total(12)==total(10)
print("16 exact rational-product comparisons; minimizers are OR and NOR")
print(f"OR worst loss = {printable(conditional_power(14,0)):.12f}")
print(f"Uniform coordinate seed worst loss = {printable(total(12))/2:.12f}")
