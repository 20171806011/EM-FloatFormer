"""Exact minimax game oracle, plus synthetic metrology/no-lineage control."""
from functools import lru_cache
from fractions import Fraction as F

def ambiguity(mask,blocks,full):
    union,intersection=0,full
    for i,block in enumerate(blocks):
        if mask>>i&1:
            union |= block
            intersection &= block
    return (union & ~intersection).bit_count() if mask else 0

def simple_cap(k,M,A,q):
    d=A//2 if A<=2*k else A-k
    w=min(M,1+d)
    for _ in range(q):
        w+=min(k,w)
    return w

def test_panel(n,k,maxq=4):
    M=n-k+1
    subjects=(1<<M)-1
    all_windows=(1<<n)-1
    block=tuple(((1<<k)-1)<<s for s in range(M))
    rows=tuple(sum(1<<s for s,b in enumerate(block) if b>>j&1) for j in range(n))

    @lru_cache(None)
    def risk(mask,q):
        direct=ambiguity(mask,block,all_windows)
        if q==0 or not direct: return direct
        answer=direct
        for row in rows:
            yes=mask & row
            no=mask & ~row
            if yes and no:
                answer=min(answer,max(risk(yes,q-1),risk(no,q-1)))
        return answer

    assignments=0
    for mask in range(1,1<<M):
        d=mask.bit_count()-1
        r=risk(mask,0)
        assert r>=d+min(k,d)
        starts=[s for s in range(M) if mask>>s&1]
        if starts[-1]-starts[0]==d:
            assert r==d+min(k,d)
        assignments+=1

    budgets=0
    for q in range(maxq+1):
        for A in range(n+1):
            c=simple_cap(k,M,A,q)
            good=tuple(risk(mask,q)<=A for mask in range(1<<M))
            assert max(s.bit_count() for s in range(1<<M) if good[s])==min(M,c)

            @lru_cache(None)
            def min_banks(left):
                if not left: return 0
                if good[left]: return 1
                least=left & -left
                s=left
                best=M
                while s:
                    if s&least and good[s]:
                        best=min(best,1+min_banks(left^s))
                    s=(s-1)&left
                return best
            assert min_banks(subjects)==(M+c-1)//c
            budgets+=1
    return assignments,budgets,risk.cache_info().currsize

def raw_and_live_control():
    old=tuple(map(F,(100,300,500,900,1100)))
    delta=F(20)
    k=2
    sum_changes=set()
    corrected=set()
    current_refs=set()
    for s in range(len(old)-k+1):
        membership=tuple((s<=i<s+k) for i in range(len(old)))
        reported_old=tuple(x+F(0) for x in old)
        assert reported_old==old
        new=tuple(x+delta*m for x,m in zip(old,membership))
        sum_changes.add(sum(new)-sum(old))
        corrected.add(new)
        current_refs.add((F(0),delta))
        # When route still exists, each independent pilot is compared to 0/δ.
        for m in membership:
            for e in (F(-9),F(0),F(9)):
                assert (delta*m+e>delta/2)==m
    assert sum_changes=={delta*k}
    assert len(current_refs)==1 and len(corrected)==len(old)-k+1
    half=delta/2
    assert F(0)+half==delta-half

if __name__=="__main__":
    out=[test_panel(n,k) for n in range(1,9) for k in range(1,n+1)]
    print("All interval-world subsets checked for release/blanking:",sum(a for a,b,r in out))
    print("Exact minimax/partition budgets (all lawful reads, no recurrence assumed):",sum(b for a,b,r in out))
    print("Exact adaptive oracle states visited:",sum(r for a,b,r in out))
    raw_and_live_control()
    assert 2*simple_cap(3,16,0,3)==14 <16
    assert 2*simple_cap(3,16,0,4)==20 >=16
    assert 2*simple_cap(3,16,2,2)==14 <16
    assert 2*simple_cap(3,16,4,2)==18 >=16
    print("N=18,k=3: 1 retained bit needs 4 registered reads for no blanks;")
    print("with 2 reads it needs 4 allowed blanks. Identical-current-reference control passes.")
