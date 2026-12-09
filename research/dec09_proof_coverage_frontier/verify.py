#!/usr/bin/env python3
"""Independent tiny source-count replay. Enumerates named sites and cache partitions."""
from functools import lru_cache


def audit(max_n=8):
    masks = consecutive = named_cases = bits_cases = 0
    for n in range(1, max_n+1):
        for k in range(1,n+1):
            m = n-k+1
            full = (1<<m)-1
            site_sets = [sum(1<<s for s in range(m) if s<=j<s+k) for j in range(n)]

            def needed_blanks(sset):
                return {j for j,w in enumerate(site_sets) if w&sset and (sset&~w)}

            @lru_cache(None)
            def min_depth(sset,a):
                if len(needed_blanks(sset))<=a:
                    return 0
                split = [max(min_depth(sset&w,a),min_depth(sset&~w,a))
                         for w in site_sets if w&sset and sset&~w]
                assert split
                return 1+min(split)

            @lru_cache(None)
            def minimum_labels(sset,a,q):
                if not sset:
                    return 0
                candidate = sset
                lowbit = sset&-sset
                best = sset.bit_count()
                while candidate:
                    if candidate&lowbit and min_depth(candidate,a)<=q:
                        best = min(best, 1+minimum_labels(sset^candidate,a,q))
                    candidate=(candidate-1)&sset
                return best

            for sset in range(1,full+1):
                starts = [s for s in range(m) if sset>>s&1]
                lo,hi = starts[0],starts[-1]
                d = len(starts)-1
                w = list(range(lo,lo+min(k,hi-lo))) + [s+k-1 for s in starts[1:]]
                assert len(w)==len(set(w)) and set(w)<=needed_blanks(sset)
                assert len(w)>=d+min(k,d)
                assert all((sset&qmask).bit_count()<=k for qmask in site_sets)
                if hi-lo==d:
                    exact = set(range(lo,lo+min(k,d))) | set(range(lo+k,lo+k+d))
                    assert exact==needed_blanks(sset) and len(exact)==d+min(k,d)
                    consecutive += 1
                masks += 1
            for a in range(n+1):
                d0=1+min(m-1,a//2 if a<=2*k else a-k)
                d=d0
                for q in range(4):
                    exact=minimum_labels(full,a,q)
                    assert exact==(m+d-1)//d
                    for b in range(5):
                        assert (exact<=2**b)==(m<=2**b*d)
                        bits_cases+=1
                    named_cases+=1
                    d+=min(k,d)
    print("Named route sets with witness and YES-bound checks:", masks)
    print("Consecutive sets checked against exact skeptical blanks:", consecutive)
    print("Exact brute force named-site tree + arbitrary cache partition counts:", named_cases)
    print("Exact bit budget comparisons, b=0..4:", bits_cases)
    print("No physical reports, noise traces, or hardware inputs.")


if __name__=='__main__':
    audit()
