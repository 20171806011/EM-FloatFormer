#!/usr/bin/env python3
"""Exact ring reference outages: exhaustive truths, masks, and site placements."""
from itertools import combinations
from functools import reduce
from operator import xor


def parity(x):
    return x.bit_count() % 2


def rot_y(x,n):
    return x ^ ((x>>1)|((x&1)<<(n-1)))


def bits(x,n):
    return [i for i in range(n) if (x>>i)&1]


def gainsites(n,sites):
    tags=[-1]*n
    gaps=[]
    for i,j in zip(sites,sites[1:]+sites[:1]):
        length=(j-i)%n or n
        gap=[(i+a)%n for a in range(length)]
        for tag,k in enumerate(gap):
            assert tags[k] == -1
            tags[k]=tag
        gaps.append(gap)
    assert sorted(sum(gaps,[]))==list(range(n))
    return tags,gaps


def component(n, root, holes):
    S={root}
    todo=[root]
    while todo:
        node=todo.pop()
        for edge,other in ((node,(node+1)%n),((node-1)%n,(node-1)%n)):
            if edge not in holes and other not in S:
                S.add(other)
                todo.append(other)
    return S


def words(n, tags):
    return [reduce(xor,(tags[i] for i in bits(y,n)),0) for y in range(1<<n)]


def other_phase(root,a,y,n):
    x,j=(a<<root),root
    for _ in range(n-1):
        i=(j+1)%n
        x|=(((x>>j)^(y>>j))&1)<<i
        j=i
    assert rot_y(x,n)==y
    return x


def site_replay():
    states=controls=lower=placements=0
    branches=[0,0,0,0]
    for n in range(3,9):
        N=1<<n
        allmask=N-1
        ys=[rot_y(x,n) for x in range(N)]
        holes=list(combinations(range(n),2))
        for S in range(1,N):
            sites=bits(S,n)
            root=sites[0]
            tags,gaps=gainsites(n,sites)
            big=max(gaps,key=len)
            width=max(1,(len(big)-1).bit_length())
            v=1
            score=words(n,tags)
            labels=[score[ys[x]]^(v*((x>>root)&1)) for x in range(N)]
            assert max(labels)<1<<width
            for i,j in holes:
                comp=component(n,root,(i,j))
                outside=[s for s in sites if s not in comp]
                lam=tags[i]^tags[j]
                if not outside:
                    assert lam
                    probe=root
                    branches[0]+=1
                elif not lam:
                    probe=outside[0]
                    branches[1]+=1
                elif lam==v:
                    probe=root
                    branches[2]+=1
                else:
                    probe=root
                    branches[3]+=1
                keep=allmask^((1<<i)|(1<<j))
                seen=set()
                for x in range(N):
                    # Independent brute decoder: complete counted surviving
                    # bridge vector, plus the one selected absolute bit.
                    signature=(labels[x],ys[x]&keep,(x>>probe)&1)
                    assert signature not in seen
                    seen.add(signature)
                    states+=1
                controls+=1
            # A lower-bound clique: every allowed absolute site reads 0.
            i0=big[0]
            bad=[other_phase(root,0,(1<<i0)^(1<<i),n) for i in big]
            assert all(x&S==0 for x in bad)
            for (i,x),(j,z) in combinations(zip(big,bad),2):
                keep=allmask^((1<<i)|(1<<j))
                assert ys[x]&keep==ys[z]&keep
                lower+=1
            placements+=1
    assert min(branches)>0
    print(f"{placements} site placements, {controls} masks, {states} complete signed reconstructions")
    print(f"site-gap lower witnesses: {lower} exact pairs; decoder case counts {branches}")


def no_anchor():
    ncases=0
    for n in range(3,11):
        N=1<<n
        ys=[rot_y(x,n) for x in range(N)]
        score=words(n,list(range(n)))
        for i,j in combinations(range(n),2):
            keep=(N-1)^((1<<i)|(1<<j))
            seen=set()
            for x in range(N):
                y=ys[x]
                signature=(score[y],x&1,y&keep)
                assert signature not in seen
                seen.add(signature)
            ncases+=1
        # n relative signatures; both gauges, each pair confusable.
        clique=[other_phase(0,a,1^(1<<i),n) for i in range(n) for a in (0,1)]
        assert len(set(clique))==2*n
        for x,z in combinations(clique,2):
            delta=rot_y(x^z,n)
            assert delta==0 or delta.bit_count()==2
    tri=[rot_y(x,3) for x in range(8)]
    assert all((a^b).bit_count()<=2 for a,b in combinations(tri,2))
    print(f"{ncases} no-anchor full-read enumerations, triangle: 8 states form one confusability clique")


def budgets():
    for n in range(3,25):
        for m in range(1,n+1):
            q,r=divmod(n,m)
            lengths=[q+1]*r+[q]*(m-r)
            sites=tuple(sum(lengths[:i]) for i in range(m))
            tags,gaps=gainsites(n,sites)
            assert len(sites)==m and max(map(len,gaps))==(n+m-1)//m
    print("balanced installations checked n=3..24; n=8 budget 4 no anchor, 3 fixed, 2 balanced two sites, 1 every node")
    print("scope: synthetic coherent BPSK topology and exact information, no actual captures")


if __name__=="__main__":
    site_replay()
    no_anchor()
    budgets()
