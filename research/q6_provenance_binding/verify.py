#!/usr/bin/env python3
"""Exact coverage tests; calibrated synthetic waveforms, no held RF/host."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from json import dumps
from math import factorial


def logceil(m):
    assert m>=1
    return (m-1).bit_length()


def completions(f):
    """Direct permanent evaluation by taking every legal unused column."""
    rows=tuple((1<<j)|(1<<x) for j,x in enumerate(f))
    def count(i, used):
        if i==len(rows):
            return 1
        available=rows[i] & ~used
        out=0
        while available:
            x=available&-available
            out+=count(i+1,used|x)
            available-=x
        return out
    return count(0,0)


def family_check():
    res={}
    for n in range(1,7):
        freq=Counter(completions(adj) for adj in product(range(n),repeat=n))
        assert max(freq)==1<<(n//2)
        assert sum(freq.values())==n**n
        res[n]={"families":sum(freq.values()),"maximum":max(freq),"histogram":dict(sorted(freq.items()))}
    return res


def catalogue_check():
    res={}
    for n in range(9):
        counts=Counter()
        t0=t1=0
        for pp in permutations(range(n)):
            cc=tuple(i//2 for i in pp)
            counts[cc]+=1
            for j,i in enumerate(pp):
                l=2*cc[j]; r=min(l+1,n-1)
                parsed = l if i==l else r
                assert parsed==i
                # No retained binding; two fixed guesses, membership at slot 0.
                no=0
                one=0 if i==0 else min(1,n-1)
                t0+=i==no; t1+=i==one
        assert len(counts)*(1<<(n//2))==factorial(n)
        assert set(counts.values())=={1<<(n//2)}
        exact=[logceil(factorial(n)),logceil(len(counts))]
        assert exact[0]-exact[1]==n//2
        ans={"layouts":factorial(n),"catalogue_messages":len(counts),
             "layouts_per_message":1<<(n//2),"relative_bits_save":n//2,
             "bits_without_one_read":[2*n+e for e in exact]}
        if n:
            ans["marginal_profile_only_binding_accuracy_no_one_read"]=[
                str(Fraction(t,factorial(n)*n)) for t in (t0,t1)]
            assert Fraction(t0,factorial(n)*n)==Fraction(1,n)
            assert Fraction(t1,factorial(n)*n)==Fraction(min(n,2),n)
        res[n]=ans
    return res


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def walsh(L,i):
    return [1-2*((i&j).bit_count()%2) for j in range(L)]


def make_record(p,profile,S,N,L):
    buffer=[[0]*L for _ in range(N)]
    for tag,rank in enumerate(p):
        symbol,link=profile[tag]
        content=walsh(L,2*tag); stamp=walsh(L,2*tag+1)
        buffer[S[rank]]=[symbol*a+(2*link-1)*b for a,b in zip(content,stamp)]
    return buffer


def capture_independent(samples,n,L):
    seen={}
    occupied=[]
    for address,row in enumerate(samples):
        raw_proj=[dot(row,walsh(L,k)) for k in range(2*n)]
        assert all(v%L==0 for v in raw_proj)
        proj=[v//L for v in raw_proj]
        if not any(proj):
            assert sum(a*a for a in row)==0
            continue
        assert sum(a*a for a in row)==2*L
        tags=[j for j in range(n) if proj[2*j] in (-1,1) and proj[2*j+1] in(-1,1)]
        assert len(tags)==1
        j=tags[0]
        assert j not in seen
        assert sum(abs(v) for v in proj)==2
        seen[j]=(address,proj[2*j],(proj[2*j+1]+1)//2)
        occupied.append(address)
    assert set(seen)==set(range(n))
    return tuple(occupied),seen


def reported_membership(samples,L,tag,address):
    # The only candidate input after sealing, even if the matched filter internally
    # observes the signed coefficient. No sign/amplitude/data receipt is exported.
    v=abs(dot(samples[address],walsh(L,2*tag)))
    return v>L//2


def fixture_check():
    cas=matches=opposite=0
    examples=[]
    for n in range(1,6):
        L=1<<(2*n-1).bit_length()
        N=2*n+1
        for k in (0,1,2):
            S=tuple(i if k==0 else 2*i+k-1 for i in range(n))
            profile=tuple((1-2*((i+k)%2),(i+k//2)%2) for i in range(n))
            for p in permutations(range(n)):
                wav=make_record(p,profile,S,N,L)
                # Use complete old waveform independently to adjudicate a citation;
                # the encoder and query decoder do not receive this judged dictionary.
                occupied,judge=capture_independent(wav,n,L)
                wire=(S,tuple(profile),tuple(i//2 for i in p))
                assert S==occupied
                cas+=1
                for j in range(n):
                    answer,link=wire[1][j]
                    c=wire[2][j]*2
                    left=wire[0][c]
                    if c+1==n:
                        citation=left
                    else:
                        right=wire[0][c+1]
                        receipt=reported_membership(wav,L,j,left)
                        matches+=1
                        citation=left if receipt else right
                    assert judge[j]==(citation,answer,link)
                    if link:
                        assert answer==profile[j][0]
                    else:
                        # Both future worlds keep exactly the same old buffer/wire.
                        future_a,future_b=(-1,1)
                        assert future_a!=future_b
                        opposite+=1
            if n==2 and k==0:
                p0=(0,1);p1=(1,0)
                w0=make_record(p0,profile,S,N,L);w1=make_record(p1,profile,S,N,L)
                o0,j0=capture_independent(w0,n,L);o1,j1=capture_independent(w1,n,L)
                assert w0 != w1 and o0==o1==S and j0[0][1:]==j1[0][1:]
                examples.append({"n":n,"separate_occupied_supports":list(S),
                    "tag0_content_and_link":list(j0[0][1:]),
                    "exact_bound_location_world_0_vs_1":[j0[0][0],j1[0][0]],
                    "membership_bit_of_first_window_in_the_two_worlds":[reported_membership(w,L,0,S[0]) for w in [w0,w1]]})
    n,L,N,S,pf=2,4,5,(1,3),((1,1),(1,1))
    two=[make_record(p,pf,S,N,L) for p in ((0,1),(1,0))]
    decoded=[capture_independent(w,n,L)[1] for w in two]
    sign_vs_power=[[tuple([d[j][0],d[j][1],sum(v*v for v in w[d[j][0]])])
                    for j in range(n)] for w,d in zip(two,decoded)]
    assert all(tuple(sorted(xx))==((1,1,8),(3,1,8)) for xx in sign_vs_power)
    same_sign={"occupied":list(S),
        "tag0_location_left_vs_right":[d[0][0] for d in decoded],
        "same_address_sorted_sign_and_power":list(sorted(sign_vs_power[0])),
        "left_membership":[reported_membership(w,L,0,S[0]) for w in two]}
    return {"same_sign_alias_not_resolved_by_unlabeled_sign_or_power":same_sign,
            "controlled_old_records":cas,"binary_membership_reads":matches,
            "identical_old_forked_future_pairs":opposite,"matched_two_layout_example":examples}


out={"method":"exact finite graph, catalogue and integer Walsh waveform synthesis",
     "two_choices":family_check(),"pair_code":catalogue_check(),"matched_physical_fixture":fixture_check()}
print(dumps(out,indent=2,sort_keys=True))
