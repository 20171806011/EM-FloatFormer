#!/usr/bin/env python3
"""Reference cross-check with published 128-row graders and simple affine fits."""
import sys
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations,product
from pathlib import Path
if __name__=='__main__':
    spec=spec_from_file_location('previous',Path(sys.argv[1])/'verify.py')
    prev=module_from_spec(spec)
    spec.loader.exec_module(prev)
    tests,collision_witness,base=prev.tests,prev.collision_witness,prev.base
T=(0,5,7,6,7,2,2,3,4,7,3,1,2,1,1,3)
PROD=(0,0,0,0,0,1,2,3,0,2,3,1,0,3,1,2)
def make_bank(t):
    return tuple(x | (t[x&15]<<7) for x in range(128))
def par(x):return x.bit_count()%2
def fit(t):
    aff=[sum(par(i&(x|16))<<x for x in range(16)) for i in range(32)]
    lanes=[sum((value>>i&1)<<x for x,value in enumerate(t)) for i in range(3)]
    return max(((~(lanes[0]^a)&~(lanes[1]^b)&~(lanes[2]^c)&65535).bit_count(),ia,ib,ic)
               for (ia,a),(ib,b),(ic,c) in product(enumerate(aff),repeat=3))
def read_formula(q,x,E):
    y=E[x]
    if q in (7,15):return (y>>(8 if (x>>3&1) else 7)&1)^((x>>3&1) if q==15 else 0)
    rest=q&112; return read_formula(q^rest,x,E)^par(x&rest)
if __name__=='__main__':
    baseline,bf,_=tests(tuple(map(base,range(128))))
    assert len(baseline)==len(bf)==120
    for label,t in (('routed',T),('same first lanes, third erased',tuple(z&3 for z in T)),('GF4-product/control',PROD)):
        E=make_bank(t);a,f,trees=tests(E);af=fit(t)
        print(label,'truth table',list(t),'full adaptive/fixed',len(a),len(f),'max affine on controls',af)
        print('  adaptive only',sorted(a-f),'obtained affine misses',sorted(a-baseline))
        if label=='routed':
            assert (len(a),len(f),af[0],a-f,a-baseline)==(71,65,7,{23,31,39,47,71,79},{15,79})
            for q in sorted(a-f):
                assert all(read_formula(q,x,E)==par(q&x) for x in range(128))
                print('  q',q,'full replay tree',trees[q],'fixed collisions',len(collision_witness(E,q)))
        if len(sys.argv)>2:
            Path(sys.argv[2],label.split('/')[0].split(',')[0]+'.words').write_text(''.join(f'{word}\n' for word in E))

    mixed=(0,1,7,2,4,7,1,6,4,3,3,5,5,2,6,0)
    L=(15,64,20,32)
    local=lambda x:sum(par(x&q)<<i for i,q in enumerate(L))
    E=tuple(x|(mixed[local(x)]<<7) for x in range(128))
    fitmax,*_=fit(mixed)
    a,f,t=tests(E)
    assert (len(a),len(f),a-baseline)==(78,66,{15,79,107,127})
    assert sorted(a-f)==[15,47,71,75,77,78,95,103,107,109,110,127]
    from collections import Counter
    assert Counter(mixed)==dict.fromkeys(range(8),2)
    D={x^y for x,y in combinations(range(16),2) if mixed[x]==mixed[y]}
    assert D=={3,7,9,12,14,15} and D<={3,6,7,9,11,12,13,14,15}
    fitc=(11,14,29)
    H=[1 if mixed[z]==sum(par((z|16)&a)<<k for k,a in enumerate(fitc)) else -1 for z in range(16)]
    assert H.count(1)==fitmax==8
    newcols=[1,2,4,8,16,32,64,111,116,59]
    from functools import reduce
    K={reduce(int.__xor__,J,0) for k in range(4) for J in combinations(newcols,k)}
    assert len(K)<128 and 23 not in K and 87 not in K and (23^87)==64
    moment=sum(h*(-1)**(z>>1&1) for z,h in enumerate(H))
    assert moment==-4
    print('mixed 4-control truth table',list(mixed),'adaptive/fixed',len(a),len(f),'gains',sorted(a-baseline),'adaptive-only',sorted(a-f))
    print('  eight doubletons; observed directions',sorted(D),'all within theoretical menu')
    print('  saturated comparator',fitc,'control agreement',fitmax,'mixed full contrast 23 XOR 87 = 64; full moment',8*moment)
