#!/usr/bin/env python3
'''Color averaging: exact non-sparse seven-contact witness.
Finite product distribution, no enumeration over all 6**192 colorings.
'''
from fractions import Fraction as F
from math import comb
from itertools import product,permutations
from collections import Counter
from pathlib import Path
import json
if not __debug__:raise RuntimeError('Assertions required')
data=json.loads(Path(__file__).with_name('certificate.json').read_text())
r=data['cases']['primary']
n=192
def idx(s):return tuple(map(int,s.split(',')))
p={idx(k):F(v)for k,v in r['weights'].items()if k.count(',')==1}
H={idx(k):F(v)for k,v in r['weights'].items()if k.count(',')==6}
A={idx(k):F(v)for k,v in r['shells'].items()}
D=[(i,j)for i in range(n+1)for j in range(n+1-i)]
def wt(i,j):
    return F((1<<i)*comb(i+j,i),3**(i+j))
def cap(i,j):
    return (1<<i)*comb(n,i)*comb(n-i,j)
def low(k):
    i,j=k
    b=2*(n-i-2*j);c=n-2*i
    return (b*b//2-2*(n-i),b*(c-1),(c*c-n)//2)
def full_symmetric():
    # Averaging the spectrum at fixed symbol weight gives the same
    # averaging on the shell side. This calculation uses total distances.
    mass=Counter()
    for k,w in p.items():mass[sum(k)]+=w
    def L(k,d):
        return sum((-1)**a*comb(k,a)*comb(n-k,d-a)*3**(d-a)for a in range(d+1))
    tot=[sum(v*L(k,d)for k,v in mass.items())for d in range(n+1)]
    P={k:wt(*k)*mass[sum(k)]for k in D if sum(k)in mass}
    B={k:wt(*k)*tot[sum(k)]for k in D}
    assert all(0<=B[k]<=cap(*k)for k in D)
    assert all(0<=v*2048<=cap(*k)for k,v in P.items())
    assert sum(P.values())==1 and P[0,0]==F(1,2048)
    assert sum(B.values())==4**192//2048 and B[0,0]==1
    assert all(B[k]==0 for k in D if sum(k)in (1,2))
    assert all(tot[d]==sum(A[i,d-i]for i in range(d+1))for d in range(6))
    return P,B,tot

def enumerate_types():
    # One shared slot, two distinct signs, two independent outer slots.
    def endpoint(a,b):
        if a==3:return 'W' if b==3 else 'D'
        return 'B' if b==3 else 'U'
    letters=(1,2,3)
    cs=Counter()
    for a,b in permutations(letters,2):
        for c,d in product(letters,repeat=2):
            cs[''.join(sorted([endpoint(a,c),endpoint(b,d)]))]+=1
    ordered=[cs[k]for k in ('UU','UW','DU','BD','BU','BW','BB')]
    assert sum(ordered)==54 and ordered==[8,8,16,8,8,4,2]
    ds=Counter()
    for a,b,c,d in product(letters,repeat=4):
        ds[tuple(sorted([(a==3)+(b==3),(c==3)+(d==3)]))]+=1
    free=[ds[k]for k in ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))]
    assert free==[16,32,8,16,8,1]
    return ordered,free

def required(B):
    return [2*B[2,1],2*B[2,1],6*B[3,0],2*B[2,1],4*B[1,2],2*B[1,2],6*B[0,3]]

def validate(P,B,tot):
    c,d=enumerate_types()
    cs=[6*tot[3]*F(k,54)for k in c]
    ds=[3*tot[4]*F(k,81)for k in d]
    assert cs==required(B)
    assert ds==[3*B[4,0],3*B[3,1],B[2,2],2*B[2,2],3*B[1,3],3*B[0,4]]
    # The root slot is disjoint from all edge endpoints. Colors on
    # the root and on any individual edge are independent.
    assert sum(m for k,m in H.items()if k[0]<3)==576
    total=sum(m*sum(k[1:4])for k,m in H.items())
    near=sum(m*sum(k[1:4])for k,m in H.items()if k[0]<3)
    assert total==165024 and near==3*tot[3]
    mean=[total*F(i,9)for i in (4,4,1)]
    assert mean==[73344,73344,18336]
    assert [near*F(2*i,27)for i in (4,4,1)]==[3*B[3,0],2*B[2,1],B[1,2]]
    assert [near*F(i,27)for i in (4,4,1)]==[B[2,1],2*B[1,2],3*B[0,3]]
    together=[cs[0],cs[2]+cs[4],cs[1],cs[3]+cs[6],cs[5],0]
    for (i,j),s,t in zip(((0,0),(0,1),(0,2),(1,1),(1,2),(2,2)),together,ds):
        val=mean[i]+2*(s+t)if i==j else s+t
        assert val==sum(w*low(k)[i]*low(k)[j]for k,w in P.items())
    # All H=X or Y atoms in this particular witness have no contacts.
    for key,w in H.items():
        if key[0]>=3:continue
        arr=data['words'][','.join(map(str,key))]
        places=[i for word in arr for i,h in word]
        assert len(places)==len(set(places))
    E_VW=sum(m*F(4*sum(k[1:4])*(sum(k[1:4])-1),81)for k,m in H.items()if k[0]<3)
    assert E_VW/3<=2*B[1,2]+3*B[1,3]
    q=3456*B[3,0]+2192*B[2,1]+232*B[1,2]-1392*B[0,3]+54*B[4,0]+18*B[3,1]-2*B[2,2]+6*B[1,3]+6*B[0,4]
    assert q>=50288612 and q-8*B[1,2]+16*B[2,1]+72*B[3,0]>=50282468
    return near,E_VW

def bound_sym(B,near,E_VW):
    # W counts DD edges. Eight distinct such edges cannot meet, so
    # E C(W,8) <= C(number of edges,8) / 9**8 in each original atom.
    assert all(comb(w,8)>=360525*max(w-22,0) for w in range(97))
    tail=sum(m*F(comb(sum(k[1:4]),8),360525*9**8)for k,m in H.items()if k[0]==3)
    upper=(192*(18336+6*B[0,4])+44*191*near/9+190*E_VW/3+190*192*tail)
    return upper

P,B,tot=full_symmetric()
near,E_VW=validate(P,B,tot)
M={k:(5*A[k]+B[k])/6 for k in A}
t=M[1,2]+2*M[2,1]+3*M[3,0]
assert t==(5*F(r['T'])+2*tot[3])/6==F(12397666308067,2715143808)<4608
assert min(required(M))>500
C=2274*M[0,3]+30*M[0,5]
upper=(5*F(r['transport']['cap'])+bound_sym(B,near,E_VW))/6
assert C-upper>10**6
print('PASS exact symmetric averaging and 5:1 mixture, complete shell checks',len(D))
print('T',t,float(t))
print('A30, A21, A12, A03',*[M[3-i,i] for i in range(4)])
print('contacts',*[float(v)for v in required(M)])
print('D correlation and upper',float(C),float(upper))
print('exact gap at least',C-upper)
