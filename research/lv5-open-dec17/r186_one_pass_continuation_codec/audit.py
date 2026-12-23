from itertools import product
from math import ceil,log
import json
def words(m):return list(product(range(3),repeat=m))
def covers(acts,H):return [all(x!=y for x,y in zip(acts,h)) for h in H]
def greedy(m):
    H=words(m); U=set(range(len(H)))
    I=[{j for j,x in enumerate(covers(a,H)) if x} for a in H]
    B=[]
    while U:
        i=max(range(len(H)),key=lambda i:len(U&I[i]))
        assert U&I[i]
        B.append(H[i]);U-=I[i]
    return B
def test(m,C):
    H=words(m)
    F=[next(i for i,a in enumerate(C) if all(x!=y for x,y in zip(a,h))) for h in H]
    b=(len(C)-1).bit_length()
    reads=writes=cold=actionbits=ranksteps=tables=0
    for h in H:
        z=0
        for u in h:
            reads+=1
            z=3*z+u
            ranksteps+=1
        i=F[z]; tables+=1
        segment=tuple(i>>k&1 for k in range(b));writes+=len(segment)
        for j,truth in enumerate(h):
            out=sum(v<<k for k,v in enumerate(segment));cold+=len(segment)
            act=C[out][j]
            actionbits+=2
            assert act!=truth
    return dict(m=m,labels=len(C),sealed_bits=b,installed_logical_bits=len(H)*b+2*len(C)*m,
        local_rank_bits=(len(H)-1).bit_length(),input_ticks=reads,rank_updates=ranksteps,
        forward_lookups=tables,committed_writes=writes,cold_bits_read=cold,action_table_bits_read=actionbits)
g=[test(m,greedy(m)) for m in (2,3,4)]
x=test(6,[(a,a,b,b,c,c) for a,b,c in words(3)])
assert x['sealed_bits']==5 and x['installed_logical_bits']==3969
assert x['forward_lookups']==729 and x['committed_writes']==3645 and x['input_ticks']==4374
assert x['cold_bits_read']==21870 and x['action_table_bits_read']==8748
print(json.dumps(dict(greedy=g,explicit_six=x,conservative_local_register_bits=10+2+3+5+3),indent=2))
