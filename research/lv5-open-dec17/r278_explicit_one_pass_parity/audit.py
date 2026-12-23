from fractions import Fraction
import json

def pm(b):
    return 1 - 2*(b & 1)

def sign(x,r):
    pair_r=r-r%2*3
    z=0
    for i in range(0,pair_r,2):
        z ^= ((x>>i)&1)*((x>>(i+1))&1)
    if r%2:
        z ^= int(x>>pair_r==7)
    return pm(z)

def prediction(q,r):
    pair_r=r-r%2*3
    result=Fraction(1)
    for i in range(0,pair_r,2):
        result *= Fraction(pm(((q>>i)&1)*((q>>(i+1))&1)),2)
    if r%2:
        t=q>>pair_r
        result *= Fraction(3,4) if not t else Fraction(-pm(t.bit_count()),4)
    return result

row={}
for r in range(2,9):
    vals=[Fraction(sum(sign(x,r)*pm((q&x).bit_count()) for x in range(1<<r)),1<<r)
          for q in range(1<<r)]
    assert all(a==prediction(q,r) for q,a in enumerate(vals))
    row[r]=str(min(map(abs,vals[1:])))
assert list(row.values())==['1/2','1/4','1/4','1/8','1/8','1/16','1/16']
print(json.dumps(row,sort_keys=True))
