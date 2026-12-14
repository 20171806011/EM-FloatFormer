"""Exact finite checks: matching cuts, adaptive prefix costs, fixed-cache graphs."""
from fractions import Fraction as F
from functools import cache
from itertools import product
import json


def match(graph):
    """Return a maximum slot-to-packet injection using augmenting paths."""
    owner = {}
    def augment(slot, seen):
        for i in graph[slot]:
            if i in seen:
                continue
            seen.add(i)
            if i not in owner or augment(owner[i],seen):
                owner[i] = slot
                return True
        return False
    for s in range(len(graph)):
        augment(s,set())
    out=sorted((s,i) for i,s in owner.items())
    assert len({s for s,i in out})==len({i for s,i in out})==len(out)
    assert all(i in graph[s] for s,i in out)
    return out


def cuts(n,graph):
    return [(n-mask.bit_count()+
             sum(any((mask >> i)&1 for i in cells) for cells in graph),mask)
            for mask in range(1 << n)]


def read_frontier(n,graphs,tuples,scratch,total):
    caps=[min(len(match(graphs[g][s[g]])) for s in tuples) for g in range(len(n))]
    return sum(n)-min(total,sum(min(scratch,l) for l in caps)),caps


def match_audit():
    tested=constraints=0
    for n in range(1,4):
        for slots in range(1,4):
            for bits in range(1 << (n*slots)):
                graph=tuple(tuple(x for x in range(n) if (bits >> (n*i+x))&1)
                            for i in range(slots))
                kit=match(graph)
                cs=cuts(n,graph)
                assert len(kit)==min(cs)[0]
                tested+=1
                constraints+=len(cs)
    single=((0,),(1,))
    joint_good=((0,),(1,),(2,),(3,))
    joint_collision=((0,2),(1,3),(),())
    seq=read_frontier((2,2),((single,),(single,)),[(0,0)],2,4)
    joint=read_frontier((4,),((joint_good,),),[(0,)],2,4)
    slot=read_frontier((4,),((joint_collision,),),[(0,)],4,4)
    assert seq==(0,[2,2])
    assert joint==(2,[4])
    assert slot==(2,[2])
    seq_pool=read_frontier((1,1),((((0,),),((),)),)*2,[(0,1),(1,0)],1,1)
    fused_pool=read_frontier((2,),((((0,),),((1,),)),),[(0,),(1,)],1,1)
    assert seq_pool==(2,[0,0]) and fused_pool==(1,[1])
    pool_cases=0
    for a,b,available,pad,question in product((0,1),repeat=5):
        x=(a,b);old=a^b
        received=x[available]^pad
        learned=received^pad
        got=learned^(old if question!=available else 0)
        assert got==x[question]
        pool_cases+=1
    return dict(graphs=tested,hall_cut_checks=constraints,
                independent_sequential=dict(cache_packets=seq[0],scratch_packets=2,cap_reads=4),
                fused_scratch_barrier=dict(cache_packets=joint[0],scratch_packets=2,cap_reads=4),
                fused_slot_collision=dict(cache_packets=slot[0],scratch_packets=4,cap_reads=4),
                fused_pooling_with_delayed_query=dict(separate_deadline_cache=seq_pool[0],
                   shared_deadline_cache=fused_pool[0],joint_observation="one of two cells",
                   exact_cases=pool_cases))


def residual_graph(A, keeps):
    projection = {x & keeps for x in A}
    if len(projection) != len(A):
        return None
    verts=[u for u in range(16) if u & keeps==u]
    diffs={x^y for x,y in product(projection,repeat=2) if x!=y}
    return tuple(tuple(j for j,v in enumerate(verts) if (u^v) in diffs) for u in verts)


@cache
def chromatic(G):
    """Independent finite DSATUR search; scratch at the cut only."""
    n=len(G)
    def paint(k):
        colors=[-1]*n
        def rec(rem,used):
            if not rem:
                return True
            sat=[(len({colors[j] for j in G[i] if colors[j]>=0}),len(G[i]),i)
                 for i in range(n) if colors[i]<0]
            i=max(sat)[2]
            blocked={colors[j] for j in G[i] if colors[j]>=0}
            for c in range(min(used+1,k)):
                if c not in blocked:
                    colors[i]=c
                    if rec(rem-1,max(used,c+1)):
                        return True
                    colors[i]=-1
            return False
        return rec(n,0)
    return next(k for k in range(1,n+1) if paint(k))


def cache_graphs():
    A={0,1,2,3,4,5,8,10}
    Z=set(range(16))
    affine=set(range(8))
    tables=[]
    for f,fibres in [("affine",(affine,Z-affine)),("nonlinear",(A,Z-A))]:
        for k,S in enumerate(fibres):
            assert len(S)==8
            targets=[]
            for mask in range(16):
                G=residual_graph(S,mask)
                if G is not None:
                    targets.append((mask.bit_count(),chromatic(G),mask))
            assert (min(targets)[:2] == ((3,8) if f=="affine" else (4,16)))
            tables.append(dict(cache=f,fiber=k,feasible_plans=targets))
    # Non-coordinate affine example. Cache c=x0 xor x1; projection on
    # the scratch pads is Pi(v)=(v0 xor v2, v1 xor v3, v0).
    coeff=(0b101,0b010,0b001,0b010)
    def project(x):
        u=0
        for i in range(4):
            if (x>>i)&1:
                u^=coeff[i]
        return u
    def check(x): return (x^(x>>1))&1
    compiled={(check(x),project(x)):x for x in range(16)}
    assert len(compiled)==16
    uses=0
    found=set()
    for x,z in product(range(16),repeat=2):
        # Count five control phases, no uncharged cursor.
        state=0
        for i in range(4):
            ticks,data=divmod(state,8)
            assert ticks==i
            new=data^(coeff[ticks] if (z>>ticks)&1 else 0)
            state=8*(ticks+1)+new
            assert 0<=state<8*5
            found.add(state)
        recovered=compiled[(check(x),project(x^z)^(state%8))]
        assert recovered==x
        uses+=1
    # External plan trace illegally reused as a pad bit.
    control_leak=0
    for a,b,z0,z1,i in product((0,1),repeat=5):
        emitted=(a^z0,b^z1,z0)
        state=z1
        got=(emitted[0]^emitted[2],emitted[1]^state)[i]
        assert got==(a,b)[i]
        control_leak+=1
    return dict(fibres=tables,affine_stream_cases=uses,affine_metadata_times_payload_labels=40,
                affine_noninitial_states_observed=len(found),
                plan_trace_bypass_only_outside_model_queries=control_leak)


def prefix_trees():
    """Read decisions depend on the current branch, not an advance schedule."""
    count=varies=nodes=0
    for q,s,B in product((2,3),(1,2),(1,2,3,4)):
        for seed in range(19):
            costs=set()
            def grow(t,rem,h):
                nonlocal nodes
                nodes+=1
                if t==0:return 1,F(1),{0}
                z=(h+seed*5+t*11) % (min(rem,2)+1)
                width=max(1,min(q**s,q**z,1+(h*7+seed)%(q**z)))
                mass=F(0)
                leaves=0
                readset=set()
                for i in range(width):
                    child,m,u=grow(t-1,rem-z,11*h+5*i+t)
                    leaves+=child
                    readset.update(z+x for x in u)
                    mass+=m/q**z
                assert mass<=1 and leaves<=min(q**rem,q**(t*s)) and max(readset)<=rem
                return leaves,mass,readset
            _,_,cs=grow(4,B,1)
            varies+=int(len(cs)>1)
            count+=1
    return dict(adaptive_branch_trees=count,node_checks=nodes,
                trees_with_varying_leaf_costs=varies)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(dict(matching=match_audit(),cache_geometry=cache_graphs(),tree_audit=prefix_trees()),
                     sort_keys=True,indent=2))
