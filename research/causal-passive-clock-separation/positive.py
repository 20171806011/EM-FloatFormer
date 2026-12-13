#!/usr/bin/env python3
"""P4+, direct integer products; no imports from the P4 implementation."""
import json

if not __debug__:
    raise SystemExit('Assertions must be enabled')

OLD = ((1,0,3,0),(0,3,0,1),(2,0,1,1),(1,1,0,2))
NEW = ((14,2,70,10),(10,70,2,14),(45,3,21,27),(27,21,3,45))
ID = (1,0,0,1)


def dot(m,n):
    a,b,c,d=m
    e,f,g,h=n
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def totals(m):
    a,b,c,d=m
    return a+b,c+d,a+b+c+d


def visit(n, orig, pos):
    global words, edges
    words += 1
    # We store products scaled by 8^n and 192^n respectively. Row sums
    # are masses from pure starts, their sum is twice the mixed-start mass.
    a,b,s=totals(orig)
    u,v,t=totals(pos)
    assert a>0 and b>0 and a<=3*b and b<=3*a
    assert u>0 and v>0 and u<=5*v and v<=5*u
    assert t==s*24**n
    assert 8*(pos[1]+pos[3])*s == (s+6*(orig[1]+orig[3]))*t
    if n==7: return
    for i,m in enumerate(NEW):
        pn=dot(pos,m)
        for row in (0,2):
            r0,r1=pos[row:row+2]
            total=r0+r1
            o0,o1=pn[row:row+2]
            mass=o0+o1
            assert mass==(16*total+64*r1,80*total-64*r1,48*total,48*total)[i]
            assert 16*total*o1==mass*(2*total,14*total,total+8*r1,7*total+8*r1)[i]
        edges += 1
        visit(n+1,dot(orig,OLD[i]),pn)


if __name__=='__main__':
    assert min(min(m) for m in NEW)==2
    assert [sum(ms) for ms in zip(*NEW)]==[96]*4
    assert totals(NEW[0])==(16,80,96)
    words=edges=0
    visit(0,ID,ID)
    assert words==21845 and edges==21844
    print(json.dumps(dict(model='P4+', words=words, letters=edges,
        pure_updates=2*edges, positive_min='1/96',
        stationary_word_mass_matches=words,posterior_conjugacies=words,
        pure_start_likelihood_bound=5,attaining_word='A'),
        indent=2,sort_keys=True))
