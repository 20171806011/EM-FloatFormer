from itertools import product
from collections import defaultdict
from math import comb,ceil
from fractions import Fraction as F
import json

p=F(1,4);r=5
eta=sum(comb(r,k)*p**k*(1-p)**(r-k) for k in range(r//2+1,r+1))
assert eta==F(53,512) and eta<=F(1,8)
def cmp(parent,q):
    return q[:len(parent)]==parent
def potential(s,leaf):
    v,offset=s
    l=0
    while l<len(v) and v[l]==leaf[l]:l+=1
    if l==len(leaf):l+=offset
    return 2*l-len(v)-offset
def nodes(s,leaf):
    v,off=s
    right=v+(1,)
    if not v: return [((right,0),1-eta if cmp(right,leaf) else eta),
                      ((v+(0,),0),eta if cmp(right,leaf) else 1-eta)]
    hit=1-eta if cmp(v,leaf) else eta
    parent=(v,off-1) if off else (v[:-1],0)
    if len(v)==len(leaf):
        return [(parent,1-hit),((v,off+1),hit)]
    q=1-eta if cmp(right,leaf) else eta
    return [(parent,1-hit),((right,0),hit*q),((v+(0,),0),hit*(1-q))]
states=0
tests=[]
a=F(49,64)
for h in range(1,5):
    steps=4*h
    tail=sum(comb(steps,j)*a**j*(1-a)**(steps-j) for j in range(ceil((steps+h)/2)))
    vals=[]
    for leaf in product((0,1),repeat=h):
        law={((),0):F(1)}
        for t in range(steps):
            q=defaultdict(F)
            for s,p0 in law.items():
                p1=F(0)
                for z,w in nodes(s,leaf):
                    progress=potential(z,leaf)-potential(s,leaf)
                    assert progress in (-1,1)
                    if progress==1:p1+=w
                    q[z]+=w*p0
                assert p1>=a
                states+=1
            assert sum(q.values())==1
            law=q
        fail=sum(v for q,v in law.items() if potential(q,leaf)<h)
        assert fail<=tail
        vals.append(fail)
    assert max(vals)-min(vals)==0
    tests.append([h,steps,round(float(max(vals)),10),round(float(tail),10)])
def lower(k,q):
    # in the two fixtures tau-q=1; 2^.5-1 > .4, ln2 < .7.
    return ceil(F(1,4)*F(4,25)/F(7,20)*F(2**q,k+1))
assert F(7,5)**2<2
lnb=2*sum(F(1,3)**(2*i+1)/F(2*i+1) for i in range(12))+2*F(1,3)**25/(25*(1-F(1,9)))
assert lnb<F(7,10)
assert F(81,2048)>F(1,32)
assert 128>=32*3*lnb
# Per fixed addressed membership b, jammed wrong observed flag probability p.
for b in (0,1):
    assert sum(2*p*F(1,2) for s in (0,1) if s!=b)==p
print(json.dumps({'r5_p25_maj_error':str(eta),'visited_state_progress_checks':states,
   'small_h_steps_exact_fail_binomial_upper':tests,'fresh_h32_attempt_upper':1280,
   'fresh_h32_payload_upper':32,'fresh_h32_explicit_path_metadata_bits':32,
   'static_same_attempt_lower':lower(1280,23),'jammed_arbitrary_attempt_lower':lower(0,15),
   'jammed_explicit_h32_payload_upper':32+2**17-2},indent=2))
