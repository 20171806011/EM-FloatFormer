"""Exact arithmetic for a proposed four-shot bench table, NOT device replay."""
from fractions import Fraction as F


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def imul(x, sign):
    return -sign*x[1], sign*x[0]


def norm(x):
    return x[0]**2+x[1]**2


def port(x, y, sign):
    return norm(add(imul(x,sign),y))/2


def kind(x):
    return "HIT" if x else "NO-HIT"


P = (F(3,5),F(4,5))
Q = imul(P,1)
script = (
  ("A", P, Q),
  ("B", tuple(-z for z in P),tuple(-z for z in Q)),
)
sham_and_active = []
for item, z1, z2 in script:
    anchor = (F(1),F(0))
    assert z1 != anchor
    assert norm(z1) == norm(z2) == norm(anchor) == 1
    p0, pn = port(z1,z2,1), port(z1,z2,-1)
    r1 = port(anchor,z2,1)
    d = p0-r1
    assert p0 == 2 and pn == 0
    hit = abs(d)>F(7,10)
    sham_and_active.append(hit)
    print(f'{item}: baseline P+={p0}, P-={pn}; W1-anchored P+={r1}; decrease={d}, {kind(hit)}')
assert sham_and_active == [False, True]
print("PASS plan arithmetic only; requires real receipt and original native packet audit; GATE1_STOP unchanged")
