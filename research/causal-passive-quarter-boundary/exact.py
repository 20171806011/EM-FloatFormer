#!/usr/bin/env python3
"""Finite passive-word diagnostic at one quarter-cell crossing."""
from fractions import Fraction as F
import json

if not __debug__:
    raise RuntimeError('assertions required')

# Joint transition matrices in A,B,L,H order, each with common denominator 8.
T=((1,0,3,0),(0,3,0,1),(2,0,1,1),(1,1,0,2))
A='ABLH'
MAX=5


def histories():
    # The unnormalized masses are integers. Evaluate the hidden model,
    # rather than inventing arbitrary continuum test coordinates.
    layer={'':(1,1,2)}
    out=[]
    for t in range(MAX+1):
        assert len(layer)==4**t
        by_pair={}
        nxt={}
        for word,(a,b,j) in layer.items():
            assert len(word)==t and a+b>0 and 0<=j<=3
            x=F(b,a+b)
            assert F(j,4)<=x<=F(j+1,4)
            by_pair.setdefault((x,j),word)
            for k,(aa,ab,ba,bb) in enumerate(T):
                u,v=a*aa+b*ba,a*ab+b*bb
                assert u+v>0
                prob=F(u+v,8*(a+b))
                assert prob==((1+2*x)/8,(3-2*x)/8,F(1,4),F(1,4))[k]
                assert F(v,u+v)==(0,1,x/2,(1+x)/2)[k]
                if t<MAX:
                    nxt[word+A[k]]=(u,v,(0,3,j//2,2+j//2)[k])
        out.append(by_pair)
        layer=nxt
    return out


def check():
    layers=histories()
    Y={(x,j) for layer in layers for x,j in layer}
    eps=F(1,2**20)
    ts=[('closed_below',F(1,4)-eps,False),('open_at',F(1,4),True),
        ('closed_at',F(1,4),False),('closed_above',F(1,4)+eps,False)]
    data=[]
    for name,t,strict in ts:
        def keep(a,b):
            d=abs(a-b)
            return d<t if strict else d<=t
        pairs={(j,k) for layer in layers for x,j in layer for y,k in layer if keep(x,y)}
        allpairs={(j,k) for x,j in Y for y,k in Y if keep(x,y)}
        right=keep(F(1,4),F(1,2))
        assert allpairs==pairs=={(j,k) for j in range(4) for k in range(4)
                                 if abs(j-k)<=1+int(right)}
        for e in (F(1,32),F(7,192),F(1,24)-F(1,3072)):
            r=4*e
            if right:
                out=(r,F(1,4)+r,F(3,4)-r,1-r)
            else:
                out=tuple(r+j*(1-2*r)/3 for j in range(4))
            p=tuple(F(1,8)+z/4 for z in out)
            err=max(abs(p[j]-F(1,8)-x/4) for x,j in Y)
            d=max(abs(p[j]-p[k]) for j,k in pairs)
            gap=F(3,16)-2*e if right else (F(1,4)-2*e)/3
            assert err==e and d==gap
            data.append([name,str(e),str(d)])
    # A short witness in the canonical table only. Arbitrary clocked
    # policies have late simultaneous witnesses via the Lean argument.
    witness={}
    for w in ('BLL','ALH','ALL','BLH'):
        a=b=1
        j=2
        for letter in w:
            k=A.index(letter)
            aa,ab,ba,bb=T[k]
            a,b,j=a*aa+b*ba,a*ab+b*bb,(0,3,j//2,2+j//2)[k]
        witness[w]={'x':str(F(b,a+b)),'tag':j,'mass':str(F(a+b,2*8**len(w))),
                    'reported_probability_at_baseline':str(F(1,8)+F(2*j+1,32))}
    assert witness['BLL']['x']=='1/4' and witness['BLL']['tag']==0
    assert witness['ALH']['x']=='1/2' and witness['ALH']['tag']==2
    assert witness['ALL']['x']=='0' and witness['ALL']['tag']==0
    assert witness['BLH']['x']=='3/4' and witness['BLH']['tag']==2
    return {'max_depth':MAX,'words':sum(4**t for t in range(MAX+1)),
        'distinct_x_label_by_depth':[len(t) for t in layers],
        'delta_below_and_above_offset':str(eps),'comparison_error_gap':data,
        'canonical_samples':witness}


if __name__=='__main__':
    print(json.dumps(check(),sort_keys=True,indent=2))
