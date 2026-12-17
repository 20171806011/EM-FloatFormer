"""RANGE-4 reverse arbiter. Independent explicit residual-tree routes, stdlib only."""
from itertools import product, combinations
from fractions import Fraction
from math import comb
import json

def patterns(R):
    for x in range(4):
        for noise in product((0,1),repeat=R):
            yield x,noise

def subsets():
    return [S for m in range(1,5) for S in combinations(range(4),m)]

def splits(n):
    blocks=[]
    def generate(i):
        if i==n:
            yield tuple(blocks); return
        for j in range(len(blocks)):
            blocks[j]+=1<<i
            yield from generate(i+1)
            blocks[j]-=1<<i
        blocks.append(1<<i)
        yield from generate(i+1)
        blocks.pop()
    yield from generate(0)

def cross(R,px,tree,rem):
    # For 1 or 2 prefix reads, return reachable logical predecessor index
    # of each final residual rule (coalescence remains to be chosen).
    x,noise=px
    if R==1: return 0
    first,second=tree
    y0=(x>=first)^noise[0]
    if R==2:return y0
    z=(x>=second[rem*y0])^noise[1]
    return 2*rem*y0+z

def route_choices(R,active):
    if R==1:
        yield ((),1)
    elif R==2:
        for a in range(1,4):yield ((a,()),1)
    else:
        for rem in (0,1):
            for a in range(1,4) if rem else (1,):
                for st in product((1,2,3),repeat=1+active*rem):
                    yield ((a,(st[0],st[-1])),rem)

def prune(candidates):
    # Keep one realizing rule per minimal coefficient vector; ordering lower=better.
    out={}
    for v,wr in sorted(dict(candidates).items()):
        if not any(all(x<=y for x,y in zip(w,v)) for w in out):
            out[v]=wr
    return out

def merge(left,right):
    return prune((tuple(map(sum,zip(a,b))),wa+wb)
                 for a,wa in left.items() for b,wb in right.items())

def shifted(n):
    R=len(n)-1
    return tuple(sum(n[k]*comb(R-k,i-k) for k in range(i+1)) for i in range(R+1))

def at(v,p):
    R=len(v)-1
    return sum(c*p**j*(1-2*p)**(R-j) for j,c in enumerate(v))/8

def records(R,active):
    INF=10**8
    best={}; checked=0; minimal={}
    for tree,rem in route_choices(R,active):
        N=(1 if R==1 else (2 if R==2 or not rem else 4))
        for lastcut in ((1,2,3),) if active else ((1,),(2,),(3,)):
            options=list(product(lastcut,range(4),range(4)))
            costs=[[None]*len(options) for _ in range(1<<N)]
            for z,(a,b,c) in enumerate(options):
                v=[[0]*(R+1) for _ in range(N)]
                for px in patterns(R):
                    x,noise=px
                    index=cross(R,px,tree,rem)
                    d=(b,c)[(x>=a)^noise[-1]]
                    v[index][sum(noise)]+=(x//2!=d//2)+(x%2!=d%2)
                for mask in range(1,1<<N):
                    coeff=[sum(row[k] for j,row in enumerate(v) if mask>>j&1) for k in range(R+1)]
                    # Nominal p=1/8 score computed directly, separately from the p-polynomial.
                    costs[mask][z]=(sum(7**(R-i)*a for i,a in enumerate(coeff)),shifted(coeff))
            for S in subsets():
                zs=[z for z,(_,b,c) in enumerate(options) if b in S and c in S]
                local={m:min(costs[m][z][0] for z in zs) for m in range(1,1<<N)}
                front={m:prune((costs[m][z][1],(options[z],)) for z in zs) for m in range(1,1<<N)}
                for groups in splits(N):
                    caps=(() if R==1 else (len(groups),) if R==2 else (1+rem,len(groups)))+(len(S),)
                    score=sum(local[g] for g in groups)
                    products={(0,)*(R+1):()}
                    for g in groups:
                        products=merge(products,front[g])
                    certified={v:(tree,rem,groups,rules) for v,rules in products.items()}
                    for w in product(*(range(m,2**t+1 if t<R else 5) for t,m in enumerate(caps,1))):
                        minimal[w]=prune({**minimal.get(w,{}),**certified}.items())
                        best[w]=min(best.get(w,INF),score)
                    checked+=1
    return best,minimal,checked

def replay(rec):
    widths=rec['widths']; ts=rec['tables']; R=len(ts)
    D=rec['decode']
    assert len(widths)==R and len(D)<=widths[-1] and all(0<=d<4 for d in D)
    before=1
    for (actions,updates),after in zip(ts,widths):
        assert len(actions)==before and len(updates)==2*before
        assert rec['active'] or len(set(actions))==1
        assert set(actions)<={1,2,3} and all(0<=u<after for u in updates)
        before=after
    costs=[0]*(R+1)
    for x,noise in patterns(R):
        state=0
        for e,(ac,upd) in zip(noise,ts):
            measured=(x>=ac[state])^e
            state=upd[2*state+measured]
        d=D[state]
        for q in (0,1):
            costs[sum(noise)]+= ((x>>q)&1)!=((d>>q)&1)
    assert sum(7**(R-k)*v for k,v in enumerate(costs))==rec['numerator']
    w=[sum(costs[k]*comb(R-k,i-k) for k in range(i+1)) for i in range(R+1)]
    return w

def replay_reverse(w,active,wr):
    tree,rem,groups,rules=wr
    R=len(w)
    assert len(groups)==len(rules)
    assert len(groups)<=(w[-2] if R>1 else 1)
    assert active or len({r[0] for r in rules})==1
    assert len(set(d for _,b,c in rules for d in [b,c]))<=w[-1]
    assert all(a in (1,2,3) and 0<=b<=3 and 0<=c<=3 for a,b,c in rules)
    if R>1:assert tree[0] in (1,2,3)
    if R==3:
        assert 1+rem<=w[0]
        assert set(tree[1])<={1,2,3}
        assert (active and rem) or tree[1][0]==tree[1][1]
    out=[0]*(R+1)
    for x,bits in patterns(R):
        index=0
        if R>=2:
            index=int((x>=tree[0]) != bits[0])
        if R>=3:
            keep=(index if rem else 0)
            index=2*keep+int((x>=tree[1][keep]) != bits[1])
        g,=[j for j,m in enumerate(groups) if m & (1<<index)]
        a,b,c=rules[g]
        dec=b if (x>=a)==bits[-1] else c
        out[sum(bits)]+=(x^dec).bit_count()
    return shifted(out)

def inspect():
    grid=json.load(open('evidence/grid.json'))['grid']
    assert len(grid)==88
    out=[]
    for R in (1,2,3):
        for act in (False,True):
            rev,minimal,c=records(R,act)
            caught={}
            for rec in grid:
                w=tuple(rec['widths'])
                if act!=rec['active'] or R!=len(w):continue
                actual=tuple(replay(rec))
                assert rec['numerator']==rev[w]
                risk=Fraction(rev[w],8**(R+1))
                assert Fraction(rec['loss'])==risk
                assert actual in minimal[w] and w not in caught
                assert min(at(v,Fraction(1,8)) for v in minimal[w])==risk
                assert all(at(v,Fraction(1,2))==Fraction(1,2) for v in minimal[w])
                assert all(replay_reverse(w,act,wr)==v for v,wr in minimal[w].items())
                caught[w]=actual
            assert set(caught)==set(rev)==set(minimal)
            out.append({'R':R, 'active':act, 'reduced_prefix_cases':c, 'cells':[
                {'widths':w,'direct_numerator':rev[w],
                 'pieces':[{'w':v,'rule':wr} for v,wr in minimal[w].items()]}
                for w in sorted(minimal)]})
    return out

if __name__=='__main__':
    if not __debug__:raise SystemExit('requires Python without -O')
    print(json.dumps(inspect(),indent=2,sort_keys=True))

