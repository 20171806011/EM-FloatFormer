"""Shared suffix banks. Finite experiments, exact integer and fraction arithmetic."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product, combinations
from json import dumps

if not __debug__:
    raise SystemExit("enable assertions")
BIT = (0,1)


def subset_w(pool,w):
    # Saturate whenever possible: the residual table may ignore extra names.
    pool=sorted(set(pool))
    return combinations(pool,min(len(pool),w))


def le(x,y):
    return all(a<=b for a,b in zip(x,y,strict=True))


def front(pool):
    # Pareto-minimal rows in a product order.
    ans=[]
    for x in sorted(set(pool)):
        if not any(le(y,x) for y in ans):
            ans.append(x)
    return tuple(ans)


@lru_cache(None)
def covers(d,b):
    return all(any(le(a,v) for a in d) for v in b)


def maximal(banks):
    ans=[]
    for d in sorted(set(banks)):
        if any(covers(e,d) for e in ans):
            continue
        ans=[e for e in ans if not covers(d,e)]
        ans.append(d)
    return tuple(ans)


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def pilot(m,s):
    return (m>>s)&1


def p16(beta, hot, good):
    # Probability of target=1 times 16, beta = 8 x cold mean.
    return (14 if good else 2) if hot else 2*(beta+1-2*good)


def mean16(beta):
    return (4+3*beta)//2


def report(code,z):
    # -1 and -2 denote STOP followed by 0 or 1.
    return pilot(code,z) if code>=0 else -code-1


@lru_cache(None)
def continuation(masks,L,beta,a,y,g):
    # Only one terminal output bit, hence two final names can implement
    # any pair of STOP responses / paid lookup functions simultaneously.
    score=[]
    for s,m in enumerate(masks):
        w=0
        for z in range(L):
            p=p16(beta,y,pilot(m,z)) if s==a else mean16(beta)
            w+=16-p if report(g,z) else p
        score.append(w)
    return tuple(score+[int(g>=0)])


def solve(masks,L,beta,width):
    # Profile denominator 64 L for each risk and 4 for costs. No loops
    # over complete controllers. Witness choices for minimal elements can
    # be stored at the selected local joins.
    assert width>=2
    n=len(masks)
    assert all(m.bit_count()*2==L for m in masks)
    codes=range(-2,2**L)
    raw={}
    for g in codes:
        q=tuple(t for a,y in product(range(n),BIT)
                 for t in continuation(masks,L,beta,a,y,g))
        raw.setdefault(q,g)
    second=front(raw)
    after=tuple(subset_w(second,width))
    seen=set()
    stages=0
    for d in after:
        allowed=[raw[v] for v in d]
        entry=set()
        for a in range(n):
            # One simultaneous dictionary, separate writes by observation.
            prev=((0,)*(n+1),)
            for y in BIT:
                weight=1 if y else 3
                parts=front(tuple(weight*t for t in continuation(masks,L,beta,a,y,g))
                            for g in allowed)
                prev=front(plus(p,q) for p,q in product(prev,parts))
            entry.update(prev)
        good=front(entry)
        for b in subset_w(good,width):
            seen.add(b)
            stages+=1
    family=maximal(seen)
    # No two stored cones can cover one another.
    assert all(i==j or not covers(d,e) for i,d in enumerate(family)
               for j,e in enumerate(family))
    assert all(any(covers(d,e) for d in family) for e in seen)
    return family, dict(raw_codes=len(codes),second_rows=len(second),
                        second_banks=len(after),first_subsets=stages,
                        before_last_pruning=len(seen),retained=len(family))


def tests(family,k):
    # Every ordered test up to arity k is easier than a simultaneous
    # subset of some retained dictionary; permutations and copies are immaterial.
    sets=set()
    for d in family:
        sets.update(subset_w(d,k))
    return maximal(sets)


def accepts(family,requests):
    return any(covers(d,tuple(requests)) for d in family)


def diagonal(family,L):
    # Requests 0,1 are equiprobable; hidden state s=request.
    out=set()
    for d in family:
        for r,s in product(d,repeat=2):
            out.add((Q(r[-1]+s[-1],8),Q(r[0]+s[1],128*L)))
    return front(out)


def raw_masses(masks,beta):
    # An independent generation of every physical atom before ANY action:
    # one (common second receipt z), all pilot bits, both target bits.
    assert len(masks)==2
    atom={}
    for z,y,t in product(BIT,product(BIT,repeat=2),product(BIT,repeat=2)):
        n=1
        for j in BIT:
            n*=1 if y[j] else 3
            plus=pilot(masks[j],z)
            m=(7 if plus else 1) if y[j] else beta+1-2*plus
            n*=m if t[j] else 8-m
        atom[z,y,t]=n
    assert min(atom.values())>0 and sum(atom.values())==2048
    return atom


def answer(x,r):
    return r[x] if len(r)>1 else r[0]


def check_single(beta):
    # A named pilot address, fixed writer, two arbitrary second programs
    # and final readout. Match BOTH hidden risks and the entire joint
    # law through the first step, including terminal output, not raw z.
    a0,a1=raw_masses((2,2),beta),raw_masses((2,1),beta)
    programs=[*product(BIT,repeat=1),*product(BIT,repeat=2)]
    two=tuple(product(BIT,repeat=2))
    cnt=0
    for a,wr,gate,d,s in product(BIT,two,product(programs,repeat=2),two,BIT):
        hist=[]
        for world,twist in [(a0,0),(a1,a)]:
            score=Counter()
            for (z,y,t),n in world.items():
                m=wr[y[a]]
                code=gate[m]
                final=answer(z^twist,code)
                score[y[a],m,t[s],len(code)-1,final,d[final]]+=n
            hist.append(score)
        assert hist[0]==hist[1]
        cnt+=1
    return cnt


def physical(masks):
    # Exhaustive two-name benchmark including collapses, unused names,
    # noninjective early writers and a noninjective final readout.
    data=raw_masses(masks,4)
    programs=[*product(BIT,repeat=1),*product(BIT,repeat=2)]
    two=tuple(product(BIT,repeat=2))
    tables={}
    for s,a,d,weak,strong in product(BIT,BIT,two,programs,programs):
        err=fee=0
        for (z,y,t),n in data.items():
            code=(weak,strong)[y[a]]
            final=answer(z,code)
            err+=n*(d[final]!=t[s])
            fee+=n*(len(code)-1)
        tables[s,a,d,weak,strong]=fee,err
    points=set()
    count=0
    for entry,a,f,g,d in product(two,two,product(two,repeat=2),product(programs,repeat=2),two):
        r=s=0
        for i,m in enumerate(entry):
            fee,err=tables[i,a[m],d,g[f[m][0]],g[f[m][1]]]
            r+=fee
            s+=err
        points.add((r,s))
        count+=1
    assert count==36864
    return {(Q(r,4096),Q(s,4096)) for r,s in points},count


def public_hull(frontier):
    # Lower convex envelope by increasing cost (unique costs on a Pareto set).
    hull=[]
    for c,r in sorted(frontier):
        while len(hull)>1:
            a,b=hull[-2]
            x,y=hull[-1]
            if (y-b)*(c-x)<(r-y)*(x-a):
                break
            hull.pop()
        hull.append((c,r))
    return hull


def format_points(points):
    return [[str(c),str(v)] for c,v in points]


def split_price(masks,L,beta,width,weights):
    # Independent scalar recursion on the dual side. Sum costs over children
    # assigned one name before taking the minimum over STOP / BUY functions.
    # A subset dynamic program uses the least pending bit as a pivot.
    n=len(masks)
    codes=range(-2,1<<L)
    branches={(i,a,y): tuple((1 if y else 3)*sum(
                 h*k for h,k in zip(v,continuation(masks,L,beta,a,y,g),strict=True))
                  for g in codes)
              for i,v in enumerate(weights) for a,y in product(range(n),BIT)}
    def partition(rows):
        @lru_cache(None)
        def block(t):
            return min(sum(r[g] for j,r in enumerate(rows) if t>>j&1)
                       for g in range(len(codes)))

        @lru_cache(None)
        def rec(t,w):
            if not t:
                return 0
            if w==1:
                return block(t)
            ans=block(t)
            pin=t&-t
            x=t^pin
            while x:
                ans=min(ans,block(t^x)+rec(x,w-1))
                x=(x-1)&(t^pin)
            return ans
        return rec((1<<len(rows))-1,width)
    return min(partition([branches[i,a,y] for i,a in enumerate(addresses)
                          for y in BIT if any(branches[i,a,y])])
               for addresses in product(range(n),repeat=len(weights)))


def price_test(masks,L,beta,family):
    n=len(masks)
    if n==2:
        inputs=list(product(list(product(BIT,repeat=3)),repeat=2))
        inputs.extend([((1,0,j),(0,1,j)) for j in (5,6,7,8,9,12)])
    else:
        assert n==3
        inputs=[tuple(tuple(int(i==j) for j in range(n))+(c,)
                  for i in range(n)) for c in (0,1,20,24)]
    for ws in inputs:
        p=min(sum(min(sum(x*y for x,y in zip(r,w,strict=True)) for r in d)
                  for w in ws) for d in family)
        assert split_price(masks,L,beta,n,ws)==p
    return len(inputs)


def binary():
    result={}
    families=[]
    for name,masks in [('A',(2,2)),('B',(2,1))]:
        family,stat=solve(masks,2,4,2)
        families.append(family)
        raw,count=physical(masks)
        exact=front(raw)
        assert exact==diagonal(family,2)
        assert min(r for c,r in raw if c==0)==Q(1,2)
        assert min(r for c,r in raw if c==1)==Q(5,16)
        for c,r in raw:
            benefit=Q(1,2)-r
            assert benefit<=min(3*c/8,Q(1,16)+c/8)
            if name=='B':
                assert 56*benefit<=9*c+Q(3,2)
                if c<=Q(1,4):
                    assert benefit<=Q(3,64)
        hull=public_hull(exact)
        assert hull==[(Q(0),Q(1,2)),(Q(1,4),Q(13,32)) if name=='A'
                      else (Q(1,8),Q(29,64)),(Q(1),Q(5,16))]
        public=min(v if c==Q(1,4) else v+(b-v)*(Q(1,4)-c)/(a-c)
                   for (c,v),(a,b) in zip(hull,hull[1:]) if c<=Q(1,4)<=a)
        assert public==(Q(13,32) if name=='A' else Q(97,224))
        fixed=min(r for c,r in raw if c<=Q(1,4))
        assert fixed==(Q(13,32) if name=='A' else Q(29,64))
        result[name]=dict(dp=stat,dual_tallies=price_test(masks,2,4,family),raw_machines=count,points=len(raw),
                       deterministic=format_points(exact),public=format_points(hull),
                       at_quarter=[str(fixed),str(public)])
    A,B=families
    assert tests(A,1)==tests(B,1) and tests(A,2)!=tests(B,2)
    restored,stat=solve((2,1),2,4,3)
    assert min(r for c,r in diagonal(restored,2) if c<=Q(1,4))==Q(13,32)
    return dict(experiments=result,restored=stat,single_law_pairs=check_single(4))


def frontier_n(family,L,n,masks):
    # Compute optimal diagonal averages from W-order dictionaries without
    # forming a cartesian product of all n request-to-name assignments.
    points=set()
    for d in family:
        prev=((0,0),)
        for i in range(n):
            paired=front((r[-1],r[i]) for r in d)
            prev=front(plus(a,b) for a,b in product(prev,paired))
        points.update(prev)
    delta=min(L//2, min((a^b).bit_count() for a,b in combinations(masks,2)))
    expected=front((k,14*L*n+12*max(delta,(n-k)*L//2)) for k in range(n+1))
    assert front(points)==expected
    exact=[(Q(c,4*n),Q(r,64*n*L)) for c,r in expected]
    return dict(mu=str(Q(delta,L)),hard=format_points(exact),
                public=format_points(public_hull(exact)))


def arity():
    out=[]
    for n,L,masks in [(2,2,(2,1)),(3,4,(3,5,6)),(4,4,(3,5,6,9)),(2,6,(7,11)),(3,6,(7,11,13))]:
        assert len(masks)==len(set(masks))==n
        A,sa=solve((*masks[:-1],masks[0]),L,2,n)
        B,sb=solve(masks,L,2,n)
        rows=[]
        for k in range(1,n+1):
            a,b=tests(A,k),tests(B,k)
            assert (a==b)==(k<n)
            rows.append([k,len(a),len(b),a==b])
        target=[tuple((14*L if j==s else 64*L) for s in range(n))+(1,)
                for j in range(n)]
        assert accepts(A,target) and not accepts(B,target)
        extra,sx=solve(masks,L,2,n+1)
        assert accepts(extra,target)
        out.append(dict(n=n,L=L,masks=masks,k_tests=rows,A=sa,B=sb,extra=sx,
                        mean_A=frontier_n(A,L,n,(*masks[:-1],masks[0])),
                        mean_B=frontier_n(B,L,n,masks),
                        dual_B=price_test(masks,L,2,B) if L<=4 and n<=3 else None))
    for n in range(2,65):
        maps=[tuple((i==j)^bool(b) for j,b in product(range(n),BIT)) for i in range(n)]
        assert all(sum(row)==n for row in maps) and len(set(maps))==n
        length=1<<n.bit_length()
        linear=[sum((((j&i).bit_count()&1)<<j) for j in range(length)) for i in range(1,n+1)]
        assert all(x.bit_count()*2==length for x in linear)
        assert all((x^y).bit_count()*2==length for x,y in combinations(linear,2))
        assert Q(3,16*n)*Q(1,2)==Q(3,32*n)<Q(1,n)
    return dict(examples=out,paired_masks_up_to=64,linear_masks_up_to=64,
                single_law_pairs=check_single(2))


if __name__=='__main__':
    print(dumps(dict(binary=binary(),arity=arity()),sort_keys=True,indent=2))
