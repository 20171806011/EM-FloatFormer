#!/usr/bin/env python3
"""Independent per-query row-set recursion; build and replay witness trees."""
from functools import cache
from itertools import combinations
import json

C = (1,2,4,8,16,32,64,85,102,120)
F = (0,2,3,1,0,3,1,2)
def par(x): return x.bit_count()%2
def base(x): return sum(par(x&m)<<i for i,m in enumerate(C))
def bank(bits,table):
    return tuple(base(x) ^ (table[sum(((x>>j)&1)<<i for i,j in enumerate(bits))]<<7) for x in range(128))

def tests(E, qs=range(128)):
    full=(1<<128)-1
    col=[sum(((v>>k)&1)<<i for i,v in enumerate(E)) for k in range(10)]
    def leaves(addresses):
        parts=[full]
        for k in addresses:parts=[t for s in parts for t in (s&~col[k],s&col[k])]
        return parts
    fixed={addr:leaves(addr) for addr in combinations(range(10),3)}
    out, fixedqs, trees = [], [], {}
    for q in qs:
        ones=sum(par(x&q)<<x for x in range(128))
        def label(S):
            if not S&ones:return 0
            if not S&~ones:return 1
        @cache
        def tree(S,d):
            b=label(S)
            if b is not None:return b
            if d==0:return None
            for k,c in enumerate(col):
                lo,hi=S&~c,S&c
                if not lo or not hi:continue
                a=tree(lo,d-1)
                if a is None:continue
                b=tree(hi,d-1)
                if b is not None:return (k,a,b)
        t=tree(full,3)
        if t is not None:
            out.append(q);trees[q]=t
            for x,y in enumerate(E):
                node=t
                while isinstance(node,tuple):k,a,b=node;node=b if y>>k&1 else a
                assert node==par(q&x)
        if any(all(label(S) is not None for S in parts) for parts in fixed.values()):fixedqs.append(q)
    return set(out),set(fixedqs),trees

def collision_witness(E,q):
    pairs=[]
    for a in combinations(range(10),3):
        mask=sum(1<<k for k in a); seen={}
        for x,v in enumerate(E):
            t=v&mask;b=par(q&x)
            if (t,1-b) in seen:
                pairs.append((seen[t,1-b],x));break
            seen[t,b]=x
        else:raise ValueError(f'no negative witness for {q}, {a}')
    return pairs

if __name__=='__main__':
    b,bf,_=tests(tuple(map(base,range(128))));assert b==bf and len(b)==120
    w,wf,_=tests(bank((2,4,0,1),(1,2,0,1,0,0,0,1,0,3,0,2,0,0,2,3)))
    assert w==wf and len(w)==83 and not w-b
    E=bank((0,1,3),F)
    a,f,t=tests(E);assert (len(a),len(f),a-b,a-f)==(99,91,{79,127},{23,31,39,47,71,79,119,127})
    d,df,_=tests(bank((3,4,5),(0,0,1,2,2,3,1,3)))
    assert (len(d),len(df))==(95,83)
    print('Independent row-set oracle: affine 120/120; pinned 83/83; highest-total 99/91; largest-gap 95/83 (adaptive/fixed). All returned trees replayed on all 128 rows.')
    for q in (79,127):
        print('mask',q,'tree',json.dumps(t[q]),'three-address collision pairs',len(collision_witness(E,q)))

    from itertools import product
    def gf4(a,b):
        t=(a<<1)&3
        if a&2:t^=3
        return (a if b&1 else 0)^(t if b&2 else 0)
    f4=tuple(gf4(z&3,z>>2) for z in range(16))
    for bits,u,v in (((0,1,2,3),0,0),((0,2,5,6),5,11)):
        bg,bf,_=tests(bank(bits,tuple(f4[z]^par(u&z)^(2*par(v&z)) for z in range(16))))
        assert bg==bf==w
    def fits(tab,n):
        return max(sum(v==par((z|(1<<n))&a) + 2*par((z|(1<<n))&b) for z,v in enumerate(tab))
                   for a,b in product(range(1<<(n+1)),repeat=2))
    assert fits(f4,4)==7 and fits(F,3)==5
    plain=[1,2,4,8,16,32,64,120]
    from functools import reduce
    from operator import xor
    assert {reduce(xor,J,0) for k in range(4) for J in combinations(plain,k)}==w
    print('The 83 queries are exactly the XORs of at most three always-affine columns. Bent sample banks: same 83/83. Best affine agreements: GF(4) 7/16; 99-query table 5/8.')

    def routed(z):
        a,b,c,s,e=(z>>i&1 for i in range(5));h=a*b
        return (b^(s*(h^e))) + 2*(a^((1-s)*(h^c)))
    f5=tuple(map(routed,range(32))); E5=bank((0,1,2,3,6),f5)
    r,rf,rt=tests(E5);assert len(r)==91 and rf==w and r-b=={79,127} and r-rf==a-f
    assert fits(f5,5)==16
    for q in (79,127):
        assert len(collision_witness(E5,q))==120
    print('Sharp-boundary routed code: affine maximum 16/32 (64/128), adaptive/fixed 91/83, recovered baseline omissions 79 and 127; all fixed triples collide for both.')
