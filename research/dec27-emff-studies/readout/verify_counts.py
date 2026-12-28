"""Independent arithmetic checks for the two-arm aggregate bounds, no training or new data."""
from fractions import Fraction
from math import ceil
def check(transitions, unchanged):
    pairs=[(x,y) for x,y,k in transitions for _ in range(k)]
    assert len(pairs)<=474
    pairs+=[(x,x) for x,k in unchanged for _ in range(k)]
    assert len(pairs)==2040 and all(0<=x<=100 and 0<=y<=100 for x,y in pairs)
    def triple(a):return sum(a),sum(i>0 for i in a),sum(i>=5 for i in a)
    assert triple([x for x,y in pairs])==(40942,1547,1291)
    assert triple([y for x,y in pairs])==(34030,1546,1284)
    return tuple(sum(x>y and y>=t for x,y in pairs) for t in (0,1,5))
q=lambda z:z-int(z>=1)-int(z>=5)
assert all(q(i+1)>=q(i) for i in range(100))
a=check([(100,0,70),(46,0,1),(0,1,70),(4,5,64)],[(0,423),(1,192),(27,712),(28,508)])
b=check([(48,0,1),(100,1,6),(100,5,66)],[(0,493),(1,256),(27,666),(28,552)])
assert a==(ceil(Fraction(6912-1-7,q(100)-q(0))),0,0)==(71,0,0)
assert b==(ceil(Fraction(6912-29,95)),72,66)==(73,72,66)
switch=Fraction(38107-34030,38107-34030+100*(1546-1482))
print('two-arm certificates',a,b,'switch',switch)
