"""Exact full binary cube checks. Python 3 standard library only."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product,combinations
from json import dumps
from math import prod

ROWS=list(product(range(3),repeat=6))


def profile(f,t):
    r=[]
    for i in range(1,t):
        step=2**(t-i)
        r.append(len({(f>>(j*step))&((1<<step)-1) for j in range(2**i)}))
    return tuple(r)


def trace(ds):
    a=(0,)
    for d in ds:
        a=tuple(d[2*z+b] for z in a for b in (0,1))
    return a


def answer(a,k):
    return sum(int(z==k)<<j for j,z in enumerate(a))


def status_progression():
    # Transition on a nonempty reached subset and on a response partition.
    subsets=[frozenset(j for j in range(3) if (m>>j)&1) for m in range(1,8)]
    partitions=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
    horizon=9
    stationary=[set() for _ in range(horizon+1)]
    largest_start=largest_tail=0
    possible={}
    for d in ROWS:
        images={s:frozenset(d[2*z+x] for z in s for x in (0,1)) for s in subsets}
        def pullback(p):
            p1=[(p[d[2*z]],p[d[2*z+1]]) for z in range(3)]
            return tuple(list(dict.fromkeys(p1)).index(c) for c in p1)
        splits={p:pullback(p) for p in partitions}
        assert set(images.values())<=set(subsets) and set(splits.values())<=set(partitions)
        r=[subsets[0]]
        q=[[p] for p in partitions[1:4]]
        states=(0,)
        for t in range(1,horizon+1):
            r.append(images[r[-1]])
            states=tuple(d[2*z+x] for z in states for x in (0,1))
            for k in range(3):
                q[k].append(splits[q[k][-1]])
                f=answer(states,2-k)
                mask=(1<<(2**t))-1
                stationary[t].update((f,f^mask))
                # Only check one of each output-complement pair.
                p=profile(f,t)
                hot=[i for i,v in enumerate(p,start=1) if v==3]
                assert hot==[i for i in range(1,t) if len(r[i])==3 and len(set(q[k][t-i]))==3]
                if hot:
                    assert hot==list(range(hot[0],hot[-1]+1))
                    j=next(i for i in range(1,t+1) if len(r[i])>=2)
                    a=next(i for i in range(1,t+1) if len(r[i])==3)
                    b=next(i for i in range(1,t+1) if len(set(q[k][i]))==3)
                    assert p==(1,)*(j-1)+(2,)*(a-j)+(3,)*(t-b-a+1)+(2,)*(b-1)
                    possible.setdefault((j,a,b),dict(j=j,a=a,b=b,table=d,decoder_singleton=2-k))
                    largest_start=max(largest_start,hot[0])
                    largest_tail=max(largest_tail,t-hot[-1])
    result=[]
    for t in range(1,horizon+1):
        stationary[t].update([0,(1<<(2**t))-1])
        row={'t':t,'stationary':len(stationary[t])}
        if t<=4:
            cnt=Counter(max(profile(f,t)+(1,)) for f in range(1<<(2**t)) if f not in stationary[t])
            row['unrealizable_with_public_at_most_2']=cnt[1]+cnt[2]
            row['unrealizable_with_public_3']=cnt[3]
            row['public_too_wide']=sum(v for k,v in cnt.items() if k>3)
        result.append(row)
    assert (largest_start,largest_tail)==(5,3)
    assert set(possible)=={(j,j+gap,b) for j,gap,b in product((1,2,3),(1,2),(1,2,3))}
    return stationary,result,[possible[key] for key in sorted(possible)]


def prefix(d,e):
    x,y=2*d[0],2*d[1]
    return 27*e[x]+9*e[x+1]+3*e[y]+e[y+1]


def last(v):
    def out(prefix_four):
        return tuple(sum((v[2*x+u]==c)<<(2*i+u) for i,x in enumerate(prefix_four)
                         for u in (0,1)) for c in range(3))
    return list(map(out,product(range(3),repeat=4)))


def two_support(baseline):
    tails=list(map(last,ROWS))
    auto=[prefix(d,d) for d in ROWS]
    fixed={min(f,255-f) for i,t in enumerate(tails) for f in t[auto[i]]}
    assert fixed=={f for f in baseline if f<128}
    miss={f for f in range(128) if f not in fixed and max(profile(f,3))<=3}
    coef=defaultdict(dict)
    cases=0
    for i,j in combinations(range(len(ROWS)),2):
        d,e=ROWS[i],ROWS[j]
        ij,ji=prefix(d,e),prefix(e,d)
        # DDE, DED, EDD, EED, EDE, DEE. Keep one common decoder throughout.
        for k,codes in enumerate(zip(tails[j][auto[i]],tails[i][ij],tails[i][ji],
                                      tails[i][auto[j]],tails[j][ji],tails[j][ij])):
            cases+=1
            for f in set(codes):
                v=min(f,255-f)
                if v not in miss:
                    continue
                a,b=codes[:3].count(f),codes[3:].count(f)
                # First index gets probability 1-p. If counts swap, so do tables.
                x,y=(i,j) if a>=b else (j,i)
                coef[v].setdefault((max(a,b),min(a,b)),(x,y,k,v!=f))
    assert set(coef)==miss and len(miss)==18
    allowed={(1,0):(Q(4,27),Q(1,3)),(1,1):(Q(1,4),Q(1,2)),
             (2,0):(Q(8,27),Q(1,3)),(2,2):(Q(1,2),Q(1,2))}
    out=[]
    for f in sorted(miss):
        assert set(coef[f])<=set(allowed)
        top=max(coef[f],key=lambda k:allowed[k])
        optimum,p=allowed[top]
        i,j,k,inv=coef[f][top]
        # Direct uncompressed replay of the maximizing law on all 8 words.
        got=Q()
        for bits in product((0,1),repeat=3):
            tape=[ROWS[j if b else i] for b in bits]
            val=answer(trace(tape),k)^(255 if inv else 0)
            if val==f:
                got+=p**sum(bits)*(1-p)**(3-sum(bits))
        assert got==optimum
        out.append(dict(code=f,profile=profile(f,3),counts=sorted(coef[f]),optimum=str(optimum),
                        first=ROWS[i],second=ROWS[j],second_mass=str(p),decoder_singleton=k,
                        invert=inv))
    assert Counter(y['optimum'] for y in out)=={'1/4':2,'8/27':14,'1/2':2}
    return dict(table_pairs=cases//3,interfaces=cases,representatives=out)


def high_laws():
    # All six keys taking their frequent values may give a table of mass zero.
    examples=[(ROWS[i],ROWS[(i*17+23)%729]) for i in range(0,729,5)]
    examples+=[((0,1,2,0,1,2),(0,1,2,0,2,1))]
    checks=qualifying=assembled=absent=0
    witness=None
    for d,e in examples:
        for t in (3,4,5):
            codes=[tuple(answer(trace([e if bit else d for bit in bits]),k) for k in range(3))
                   for bits in product((0,1),repeat=t)]
            for w in ((1,1),(3,2),(19,1),(127,1),(1,127)):
                counts=[Counter() for _ in range(3)]
                for bits,vals in zip(product((0,1),repeat=t),codes):
                    weight=prod(w[b] for b in bits)
                    for k,val in enumerate(vals):
                        counts[k][val]+=weight
                for k,dist in enumerate(counts):
                    checks+=1
                    f,num=dist.most_common(1)[0]
                    if 20*num<19*sum(w)**t or 3 not in profile(f,t):
                        continue
                    qualifying+=1
                    choices=[{z for z in (a,b)
                              if 4*(w[0]*(a==z)+w[1]*(b==z))>sum(w)} for a,b in zip(d,e)]
                    for c in product(*choices):
                        assembled+=1
                        assert answer(trace((c,)*t),k)==f
                        if c not in (d,e):
                            absent+=1
                            witness=witness or dict(t=t,law=(d,e),weights=w,
                                                    decoder_singleton=k,code=f,assembly=c)
    assert absent>0
    return dict(checks=checks,qualifying=qualifying,assembled=assembled,
                assembled_outside_support=absent,example=witness)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Python assertions must be enabled.')
    fixed,report,triples=status_progression()
    print(dumps(dict(stationary=report,shape_witnesses=triples,
                     pair_optima=two_support(fixed[3]),high_laws=high_laws()),
                sort_keys=True,indent=2))
