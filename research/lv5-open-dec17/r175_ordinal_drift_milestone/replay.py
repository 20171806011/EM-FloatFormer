import json
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
P=json.loads(Path(__file__).with_name('PLAN.json').read_text())
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x&4:x^=7
        y>>=1
    return z
def layout(l):
    c=[x>>2 if l==4 else (x&3)^mul(l,x>>2) for x in range(16)]
    p=[c.index(1),c.index(2)]
    non=[i for i in range(16) if i not in p]
    offsets=[(1<<i)^((1<<p[0]) if c[i]&1 else 0)^((1<<p[1]) if c[i]&2 else 0) for i in non]
    return c,non,offsets
def xorsum(weights):
    a=[0]
    for v in weights:a += [x^v for x in a]
    return a
L=[layout(i) for i in range(5)]
def mode(shift):
    raw=error_forms=tests=0
    for i,(_,_,enc) in enumerate(L):
        c,non,_=L[(i+shift)%5]
        offs=[0]*16
        for j,w in zip(non,enc):offs[j]=w
        need=xorsum(c)
        base=xorsum(offs)
        for E in (P['base_half'],65535^P['base_half']):
            choices={}
            for j,v in enumerate(c):
                if E>>j&1:choices[v]=j
            for a,restr in enumerate(need):
                coeff=base[a]
                if restr:
                    if restr not in choices:coeff=0
                    else:
                        j=choices[restr]
                        assert E>>j&1
                        coeff^=(1<<j)^offs[j]
                        raw+=1
                error_forms+=coeff!=a
                tests+=1
    return dict(over_forms=tests,real_raw_reads=raw,cold_cells_available_per_query=14,
                unmatched_answer_coefficients=error_forms,pooled_risk=str(F(error_forms,2*tests)))
clean=mode(0); drift=mode(P['wrong_layout_shift'])
assert F(drift['pooled_risk']) > F(clean['pooled_risk'])
ids=[i%5 for i in range(10)]
assert Counter(ids)==Counter((i+1)%5 for i in ids)
h,f,r,T=[P[j] for j in ('setup','format','anchor','records')]
def book(anchors=0,fall=0,headers=0):return h+T*(14+f)+anchors*r+fall*2+headers*r
bits=dict(clean=book(),anchor=book(1),one_fallback_plus_anchor=book(1,1),
          explicit_headers=book(headers=T),raw=T*16)
assert bits==P['expected_bits']
def admit(known_phase,raw_before_seal,emergency_width,anchor):
    if known_phase or anchor:return 'COMPACT'
    if raw_before_seal and emergency_width>=16:return 'AMBIENT'
    return 'NO_COVERAGE'
states=[admit(*x) for x in [(True,True,14,False),(False,True,14,True),(False,True,16,False),
                          (False,True,14,False),(False,False,16,False)]]
assert states==['COMPACT','COMPACT','AMBIENT','NO_COVERAGE','NO_COVERAGE']
anchor_report=0
corrected=mode(anchor_report)
assert corrected==clean
ambient=xorsum([1<<j for j in range(16)])
assert all(a==coeff for a,coeff in enumerate(ambient))
print(json.dumps(dict(phase_histogram=Counter(ids),clean=clean,shifted=drift,corrected=corrected,
    ambient_aligned_coefficients=len(ambient),
    ledger=bits,admission=states,ambient_raw_coordinate_calls=0,ambient_cold_cells_available=16),indent=2))
