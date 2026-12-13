"""Independent literal six-slot audit, table cover and finite-law calculations."""
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import json

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')

SLOTS=tuple(combinations(range(4),2))


def raw(theta,x):
    return tuple(tuple(theta if p in slot else None for slot in SLOTS) for p in x)


def audit(record,i,new,answer,slot):
    # No reference to latent points, θ, encoder or validity assertions.
    seen=record[i][slot]
    return seen is not None and seen^new==answer


def local():
    checks=accept=0
    for theta,p,b,y,s in product(range(2),range(4),range(2),range(2),range(6)):
        a=raw(theta,(p,))
        assert a[0].count(None)==3
        ok=audit(a,0,b,y,s)
        assert ok==((theta^b)==y and p in SLOTS[s])
        checks+=1;accept+=int(ok)
    assert len({raw(theta,(p,)) for theta,p in product(range(2),range(4))})==8
    return dict(verified=checks,accepted=accept,slots=SLOTS)


def coded_rows(m):
    n=(1<<m)-1
    for z in range(1<<m):
        head=tuple((j&z).bit_count()%2 for j in range(1,n+1))
        for tail in product(range(2),repeat=n):
            yield tuple(2*a+b for a,b in zip(head,tail))


def first_ports(records,n):
    """Enumerate all legal one-observation ports for each fixed old record.
    Even full retention cannot compensate for a missing challenged bit."""
    probes=[('skip',0,0)]
    probes.extend(('new',j,0) for j in range(n))
    probes.extend(('old',j,s) for j,s in product(range(n),range(6)))
    tested=required=0
    Bs=list(product(range(2),repeat=n))
    for theta,record in records:
        for i in range(n):
            possible=[]
            for kind,j,s in probes:
                answers={}
                for B in Bs:
                    obs=B[j] if kind=='new' else record[j][s] if kind=='old' else None
                    answers.setdefault(obs,set()).add(theta^B[i])
                if all(len(values)==1 for values in answers.values()):
                    possible.append((kind,j,s))
                tested+=1
            assert possible==[('new',i,0)]
            required+=1
    return dict(per_world_ports=tested,unique_required=required)


def members(mask):
    while mask:
        j=mask&-mask
        yield j.bit_length()-1
        mask^=j


def minimum_cover(sets,N):
    """Exact cover-number search, not exact partition: overlaps are allowed."""
    universe=(1<<N)-1
    options=tuple(sorted(set(sets)-{0},key=lambda s:(-s.bit_count(),s)))
    assert options
    by_row=[tuple(q for q,A in enumerate(options) if A>>x&1) for x in range(N)]
    assert all(by_row)
    @lru_cache(None)
    def solve(left,r):
        if not left:return ()
        if r==0:return None
        best=max((a&left).bit_count() for a in options)
        if r*best<left.bit_count():return None
        x=min(members(left),key=lambda i:len(by_row[i]))
        for v in sorted(by_row[x],key=lambda q:(-(options[q]&left).bit_count(),q)):
            tail=solve(left&~options[v],r-1)
            if tail is not None:return (v,)+tail
        return None
    for r in range(1,N+1):
        chosen=solve(universe,r)
        if chosen is not None:break
    assert len(chosen)==r
    return [options[q] for q in chosen],dict(cover_number=r,candidate_cells=len(options),
        max_cell_size=options[0].bit_count(),dfs_nodes=solve.cache_info().currsize)


def exact_tables(points,n):
    """Masks for each report type. At bit zero the answer is θ; a full
    successful decoder supplies one such pointer per row. Conversely the same
    pointers suffice at bit one if the answer flips."""
    records=[(theta,raw(theta,x)) for theta in (0,1) for x in points]
    assert len(set(a for _,a in records))==len(records)
    entry=first_ports(records,n)
    simple={}
    cells={}
    for claim in (0,1):
        simple[sum(1<<j for j,(theta,_) in enumerate(records) if claim==theta)]=claim
        for ptr in product(range(6),repeat=n):
            mask=sum(1<<j for j,(_,a) in enumerate(records)
                if all(audit(a,i,0,claim,ptr[i]) for i in range(n)))
            if mask:cells[mask]=(claim,ptr)
    _,ans=minimum_cover(simple,len(records))
    cover,wit=minimum_cover(cells,len(records))
    # Synthesize a single encoder by observed archive alone, and test every
    # future tape and every late question with exactly one new bit.
    encoder={a:next(u for u,c in enumerate(cover) if c>>j&1)
             for j,(_,a) in enumerate(records)}
    test=0
    for theta,a in records:
        u=encoder[a]
        mark,pointers=cells[cover[u]]
        for B in product(range(2),repeat=n):
            for i in range(n):
                new=B[i]
                y=mark^new
                assert y==theta^new and audit(a,i,new,y,pointers[i])
                test+=1
    pairs=triples=failed=0
    N=len(points)
    for i,j in combinations(range(N),2):
        assert any(c>>i&1 and c>>j&1 for c in cells)
        pairs+=1
    rawmask=[[sum(1<<s for s in range(6) if audit(a,q,0,0,s)) for q in range(n)]
             for theta,a in records if theta==0]
    assert all(sum(bool(row[q]>>s&1) for row in rawmask)*2==N
               for s in range(6) for q in range(n))
    for i,j,k in combinations(range(N),3):
        common=all(len({points[t][q] for t in (i,j,k)})<=2 for q in range(n))
        observed=all(rawmask[i][q]&rawmask[j][q]&rawmask[k][q] for q in range(n))
        assert observed==common
        if not common:failed+=1
        triples+=1
    assert 0<failed<triples
    return dict(worlds=len(records),ports=entry,answer=ans,audit=wit,
        same_theta_pairs=pairs,same_theta_triples=triples,failed_triples=failed,
        replayed_all_questions_and_tapes=test,books=[cells[c] for c in cover])


def complete_law(points,n):
    """Literal triple of full archive observations, fresh bits and all answers."""
    seen=Counter()
    total=bad=0
    for x,theta,B in product(points,(0,1),product(range(2),repeat=n)):
        a=raw(theta,x)
        y=tuple(theta^b for b in B)
        for i,j in combinations(range(n),2):
            seen[i,j,a[i],a[j],B,y]+=1
        vertical=SLOTS.index((2,3))
        h=tuple(int(row[vertical] is not None) for row in a)
        bad+=h[2]!=(h[0]^h[1])
        total+=1
    return {k:Fraction(c,total) for k,c in seen.items()},str(Fraction(bad,total))


def check_pairs(m):
    """Enumerate first-coordinate parity projections; do not use the exchange lemma."""
    tags=range(1,1<<m)
    pairs=0
    for i,j in combinations(tags,2):
        freq=Counter(((z&i).bit_count()%2,(z&j).bit_count()%2) for z in range(1<<m))
        assert len(freq)==4 and set(freq.values())=={1<<(m-2)}
        pairs+=1
    return dict(m=m,windows=len(tags),pairs=pairs,seeds=1<<m)


if __name__=='__main__':
    n=3
    free=list(product(range(4),repeat=n))
    code=list(coded_rows(2))
    assert set(code)<set(free)
    x,p=complete_law(free,n)
    y,q=complete_law(code,n)
    assert x==y and (p,q)==('1/2','0')
    wide=exact_tables(free,n)
    short=exact_tables(code,n)
    assert wide['answer']['cover_number']==short['answer']['cover_number']==2
    assert wide['audit']['cover_number']==16 and short['audit']['cover_number']==8
    print(json.dumps(dict(local=local(),three_window_case=dict(free=wide,coded=short,
        joint_law_keys=len(x),triple_failure_free=p,triple_failure_code=q),
        parity_checks=[check_pairs(m) for m in range(2,8)]),sort_keys=True,indent=2))
