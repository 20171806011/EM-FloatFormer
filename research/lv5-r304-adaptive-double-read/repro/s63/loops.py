"""Returning three-vertex paths. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError('run without -O')

Q = (F('.452635694306432'), F('.452635694308432'))
R = (F('.283617917258245'), F('.283617917258445'))
C = (F('1.1303531785'), F('1.1303531790'))
assert C[0]**2 < 1+Q[0]**2+2*Q[0]*R[0]**2
assert C[1]**2 > 1+Q[1]**2+2*Q[1]*R[1]**2

CASES = [
    (8, 228, (0,2,1), (819,106,30,45)),
    (2, 228, (1,0,2), (120,679,151,50)),
    (2, 228, (2,0,1), (0,766,175,59)),
    (2, 228, (1,2,0), (671,199,7,123)),
    (2, 78, (2,0,1), (398,267,96,239)),
]


def bit(m,k):
    return (m >> k) & 1


def upper(a,m,perm,x,b):
    mid = 8 if a == 8 else 4
    v = F(0)
    for y,z,w in product(range(2), repeat=3):
        t = (y,w,b)
        f = bit(m,sum(t[h] << i for i,h in enumerate(perm)))
        errors = ((x ^ f) + (y ^ bit(a,x+2*z))
                  + (z ^ bit(mid,y+2*w)) + (w ^ bit(a,z+2*x)))
        v += Q[1]**(y+z+w)*R[1]**errors/C[0]**3
    return v


def check():
    for a,m,perm,weights in CASES:
        h,d0,d1,e = weights
        assert min(weights) >= 0 and sum(weights)==1000
        values=[]
        for x,b in product(range(2),repeat=2):
            J = upper(a,m,perm,x,b)
            lower = h*R[0]**(x^b)+(d0,d1)[x]*C[0]/Q[1]**x
            v = lower/J-(h+d0+d1)+e*(F(115,1000)-b)
            values.append(v/1000)
        assert min(values)>F(2,1000)
        print(a,m,''.join(map(str,perm)),min(values)*10**9//1)


if __name__=='__main__':
    check()
