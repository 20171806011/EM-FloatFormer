"""Independent exact checks via closures of overlapping families of raw bit vectors."""
from functools import lru_cache
from itertools import product
from collections import Counter
import json

if not __debug__:
    raise RuntimeError('Assertions disabled')


def members(a):
    while a:
        t=a&-a
        yield t.bit_length()-1
        a^=t


def cell_system(d):
    entries=range(1<<d)
    one=tuple(sum(1<<x for x in entries if (x>>i)&1) for i in range(d))
    @lru_cache(None)
    def depth(a):
        # Exact minimax adaptive query depth on the candidate vectors a.
        if not a&1 or a==1: return 0
        return 1+min(max(depth(a&m),depth(a&~m))
                     for m in one if a&m and a&~m)
    return entries,depth


def exhaustive(d,old):
    """All candidate auxiliary-label fibers, not restricted to disjoint partitions."""
    entries,depth=cell_system(d)
    M=1<<len(entries)
    actions=tuple(product(range(d),range(2),[0,1] if old else [None]))
    def image(a,i,b,o):
        ans=0
        for x in members(a):
            if o is None or (x>>i)&1==o:
                y=(x&~(1<<i))|(b<<i)
                ans|=1<<y
        return ans
    successors={a:tuple(sorted({image(a,*t) for t in actions}-{0}))
                for a in range(1,M)}
    records=[]
    for r in range(d+1):
        alive={a for a in range(1,M) if depth(a)<=r}
        origin=len(alive)
        # Every subfamily of an admissible family is itself admissible.
        # After pruning preserve only those whose every nonempty image is supported.
        while True:
            keep={a for a in alive if all(any(v&~s==0 for s in alive) for v in successors[a])}
            if alive==keep: break
            alive=keep
        ordered=sorted(alive,key=lambda a:(-a.bit_count(),a))
        choices={u:tuple(s for s in ordered if not u&~s) for u in range(1,M)}
        def solve(k):
            @lru_cache(None)
            def visit(chosen):
                required={1}
                for a in chosen: required.update(successors[a])
                missing=[u for u in sorted(required) if not any(u&~s==0 for s in chosen)]
                if not missing: return chosen
                if len(chosen)>=k: return None
                z=min(missing,key=lambda u:len(choices[u]))
                for c in choices[z]:
                    q=visit(tuple(sorted(chosen+(c,))))
                    if q is not None: return q
                return None
            ans=visit(())
            return ans,visit.cache_info().currsize
        # Search from one label upward, without feeding the putative optimum to DFS.
        work=[]
        for count in range(1,len(entries)+1):
            witness,num=solve(count)
            work.append(num)
            if witness is not None: break
        assert witness and len(witness)==count
        # Check an actual closed cover, with every raw vector initializable.
        assert all(any((s>>x)&1 for s in witness) for x in entries)
        assert all(depth(s)<=r for s in witness)
        for s in witness:
            for t in actions:
                u=image(s,*t)
                assert any(u&~c==0 for c in witness)
        expect=d-r+1 if old else 1<<(d-r)
        assert count==expect
        records.append(dict(r=r,minimum=count,admissible=origin,live=len(alive),
                            dfs_classes_per_width=work,witness=list(witness)))
    return dict(d=d,old_visible=old,rows=records)


def direct(d,old):
    """A second enumeration, with actual transition tables and all reachable histories."""
    _,depth=cell_system(d)
    n=2*d*(2 if old else 1)
    def observe(table):
        first={(0,0)}
        todo=list(first)
        for s,x in todo:
            for i in range(d):
                for b in range(2):
                    o=(x>>i)&1 if old else 0
                    key=s*n+2*i+b+o*(2*d)
                    t=(table>>key)&1
                    y=(x&~(1<<i))|(b<<i)
                    if (t,y) not in first:
                        first.add((t,y))
                        todo.append((t,y))
        fibers=[sum(1<<x for u,x in first if u==s) for s in range(2)]
        return max(map(depth,fibers))
    hist=Counter(observe(t) for t in range(1<<(2*n)))
    assert min(hist)==d-1 and sum(hist.values())==1<<(2*n)
    return dict(d=d,old_visible=old,tables=sum(hist.values()),
                exact_min_query_histogram={str(k):v for k,v in sorted(hist.items())})


def witness():
    # One label points at which single terminal slot to probe, not a function of raw X.
    states={(0,0)}
    queue=list(states)
    for s,x in queue:
        assert ((x>>s)&1)==bool(x)
        for i,b in product(range(2),repeat=2):
            t=i if b else 1-i
            y=(x&~(1<<i))|(b<<i)
            if (t,y) not in states:
                states.add((t,y));queue.append((t,y))
    assert (0,0) in states and (1,0) in states
    return {str(s):sorted(x for u,x in states if u==s) for s in (0,1)}


def constructions():
    checks=0
    for d in range(9):
        for r in range(d+1):
            mask=(1<<(d-r))-1
            for x in range(1<<d):
                stored=x&mask
                weight=stored.bit_count()
                assert bool(stored or (x&~mask))==bool(x)
                assert bool(weight or (x&~mask))==bool(x)
                for i,b in product(range(d),range(2)):
                    y=(x&~(1<<i))|(b<<i)
                    a=(stored&~(1<<i))|((b<<i)&mask)
                    w=weight+(b-((x>>i)&1) if mask>>i&1 else 0)
                    assert a==y&mask and w==(y&mask).bit_count()
                    checks+=1
    return checks


if __name__=='__main__':
    print(json.dumps(dict(overlap_search=[exhaustive(d,b) for d in range(4) for b in [False,True]],
                          direct=[direct(d,b) for d,b in [(2,False),(2,True),(3,False),(4,False)]],
                          overlap_example=witness(),install_transition_checks=constructions()),
                     indent=2,sort_keys=True))
