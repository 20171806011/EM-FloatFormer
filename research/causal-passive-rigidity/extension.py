#!/usr/bin/env python3
"""Checks on the written dyadic-edge extension; not a proof."""
from collections import Counter
from fractions import Fraction as F
import json
if not __debug__:
    raise RuntimeError("Assertions required")


def check(q):
    counter=Counter()
    u=q
    while u%2==0:
        u//=2
    edges=set(range(u,q,u))
    assert q//2 in edges
    if u>1:
        assert not (edges & {i+1 for i in edges})
    w=F(1,q)
    for weight in (F(0),F(1,4),F(1,2),F(3,4),F(9,10),F(99,100)):
        r=w/2+weight*(F(1,2*(q-1))-w/2)
        lo=2*w-2*r
        avg=(1-2*r)/(q-1)
        assert 0<lo<=avg<=w
        for m in ([lo,(lo+avg)/2,avg] if u==1 else [lo]):
            if u==1:
                d=(1-2*r-m)/(q-2)
                assert avg<=d<=w
                y=[r+j*d+(m-d)*(j>=q//2) for j in range(q)]
            else:
                y=[(j+F(1,2))*w for j in range(q)]
                for i in edges:
                    y[i-1]=w*(i-1)+r
                    y[i]=w*(i+1)-r
                d=lo
            for j,z in enumerate(y):
                assert w*(j+1)-r<=z<=w*j+r
                assert 0<=z<=1
            assert y[q//2]-y[q//2-1]==m
            assert max(abs(y[i]-y[i-1]) for i in edges)==d
            counter['frontier_points']+=1
    seen=set()
    for t in range(9):
        n=1<<t
        states={}
        for v in range(n):
            for start in (0,1):
                tag=(q-1)*start
                num=start
                den=1
                for pos in range(t):
                    b=(v>>pos)&1
                    tag=(tag+q*b)//2
                    num+=b*den
                    den*=2
                assert (num,den)==(v+start,n)
                assert tag==(q*num-start)//n
                states.setdefault(num,set()).add(tag)
                counter['endpoint_suffixes']+=1
        for num,S in states.items():
            if len(S)>1:
                assert q*num%n==0
                i=q*num//n
                assert i in edges and S=={i-1,i}
                seen.add(i)
                counter['tied_pairs']+=1
        if n>=q:
            # Approximate the outer endpoints of the two central cells
            # with dyadics at this common depth.
            j=q//2
            left=((j-1)*n+q-1)//q
            right=((j+1)*n)//q
            assert j-1 in states[left] and j in states[right]
            assert F(right-left,n)>=2*w-F(2,n)
    assert seen==edges
    counter['capacities']+=1
    counter['dyadic_edges']+=len(edges)
    return counter

if __name__=='__main__':
    out={'power_two':Counter(),'odd_part_gt_one':Counter()}
    for q in range(4,65,2):
        out['power_two' if q&(q-1)==0 else 'odd_part_gt_one'].update(check(q))
    print(json.dumps(out,sort_keys=True,indent=2))
