"""R304 79. Audit whether the joint entropy tables use visible data.

Independently form observations by physically revealing the other gate's
inputs. Use only the gate definition for that step. Compare every encoded
prefix with verify.joint_layers, including zero-mass steps. Separately
test arrival times under address identifications. Standard library only.
"""
from itertools import product, permutations
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import json
import verify as V

if not __debug__:
    raise RuntimeError('enable assertions')


def get(v,i):
    return (v>>i)&1


def root_gate(m,y):
    return get(m,y)


def response(role,x,a,b):
    # a is the first other physical bit, b the second if there is one.
    if role=='P':return x
    if role=='A':return x*a
    if role=='B':return x*(1-a)
    if role=='R':return (1-x)*a
    if role=='X':return x^a
    if role in 'TU':return a if not x else b^int(role=='U')
    if role in 'MN':return x if not a else b^int(role=='N')
    if role in 'DI':return b if not a else x^int(role=='I')
    if role=='-':return a   # nonreciprocal, here a is the completed prediction
    raise ValueError(role)


def interface():
    # For each realized table, only record what can be inferred from
    # the available addresses. The truth of that gate may be added to
    # the X prefix only after its entire path avoids the current root.
    result = {}
    for role in 'PBRAXTUMNDI-':
        box = {}
        for a,b in product((0,1),repeat=2):
            if (role=='P' and a) or (role not in 'TUMNDI' and b):
                continue
            left,right = (response(role,i,a,b) for i in (0,1))
            if role=='-':
                item = (None,0,False)
            elif role in 'TU':
                item = a,b^int(role=='U'),False
            else:
                # Compute activity and sign with only a available.
                outcomes = {tuple(response(role,i,a,j) for i in (0,1))
                            for j in (0,1)}
                labels = {(u!=v)*(1+2*u) for u,v in outcomes}
                assert len(labels)==1
                quick, = labels
                if role in 'MN':
                    if a:
                        # The reverse gate chose the other branch.
                        assert left==right==b^int(role=='N')
                        item = quick,b^int(role=='N'),True
                    else:
                        assert left==0 and right==1
                        item = quick,0,False
                elif role in 'DI':
                    if a:
                        assert left==int(role=='I') and left!=right
                        item = quick,int(role=='I'),False
                    else:
                        assert left==right==b
                        item = quick,b,True
                else:
                    item = quick,0,False
            assert box.setdefault((left,right),item)==item
        result[role] = box
    return result


TABLES = interface()
UNIT = V.R0


@lru_cache(None)
def mass(m,extra):
    v = min((Q(1,i)+Q(1,j))/(4+2*m+extra-i-j)
            for i,j in product(range(1,m+2),repeat=2))
    assert (v*UNIT).denominator==1
    return int(v*UNIT)


def concat(values):
    v = 0
    for bit in values:
        assert 0<=bit<8
        v = v*8+bit
    return v


def visible(key,z,roles,host,full,exact):
    x,y,l,r=z
    d,m=key[:2]
    main=int(d==3)
    priority=sorted(range(d),key=lambda j:(j!=main,j))
    ordinary=[i for i in priority if roles[i]=='-']
    cross=[i for i in priority if roles[i]!='-']
    facts=[TABLES[t][get(l,j),get(r,j)] for j,t in enumerate(roles)]
    primary=[(facts[i][0],1) for i in cross]
    follow=[j for j,t in enumerate(roles) if t in 'TUMN']
    back=[j for j,t in enumerate(roles) if t in 'DI' and full]
    # For the earlier bank X, when a secondary data bit has to be
    # present, the reverse gate can also be used if it avoided x.
    hints=[(get(y,i)+2*full*get(l,i),2) for i in ordinary]+primary
    for j in follow+back:
        t=roles[j]
        _,value,other=facts[j]
        if t in 'MN' and other and not host:
            value+=2*get(y,j)
        if t in 'DI':
            value=(value+2*get(y,j)) if other else 0
        hints.append((value,1))
    bonus=UNIT//6 if ordinary and cross else 0
    total=UNIT-bonus
    volume=used=0
    path=[]
    for value,width in hints:
        used+=width
        assert UNIT%(1+used)==0
        tail=UNIT//(1+used)
        yield x,concat(path),total-tail
        volume+=total-tail
        path.append(value)
        total=tail
    yield x,concat(path),total
    if bonus:
        yield x,facts[cross[0]][0],bonus
    assert volume+total+bonus==UNIT
    # For the later bank Y, if the unused bit has yet to arrive, the
    # entire usable input record consists of the selector and its answer.
    ready=list(primary)
    if exact:
        ready.extend((facts[i][1],1) for i in follow if roles[i] in 'TU')
    else:
        ready.extend((facts[i][1],1) for i in follow+back)
        if full:
            ready.extend((get(l,i),2) for i in ordinary)
    extra=int(d==3 and not host)
    path=[y & ~(1<<main) if host else y]
    if extra:
        read=get(y,0)
        use=get(y,1+read)^int(m==78 and read==1)
        assert root_gate(m,y)==use
        yield x,read*2+use,UNIT//3
    total=UNIT-(UNIT//3 if extra else 0)
    used=0
    for value,width in ready:
        used+=width
        tail=mass(used,extra)
        yield x,concat(path),total-tail
        path.append(value)
        total=tail
    if exact:
        assert exact==mass(used+2,extra+1)
    yield x,concat(path),total-exact

def all_prefixes(config):
    seen=set()
    count=lines=0
    for job in V.jobs(set(config['groups']),set(config['layout'])):
        key,name,rc,_,_,_,mask,_,mode,rev,host,block=job
        delayed=V.is_delayed(key,rc,mask)
        for full in (0,1):
            if delayed and not full:
                continue
            has=bool(host and not full)
            exact=V.posterior83(key,rev,host,delayed,block,mode,full)
            spec=key[:2],rev,has,full,bool(exact)
            if spec in seen:
                continue
            seen.add(spec)
            for tables in product(*(TABLES[t] for t in rev)):
                l=sum(left<<j for j,(left,right) in enumerate(tables))
                r=sum(right<<j for j,(left,right) in enumerate(tables))
                for y in range(1<<key[0]):
                    for x in (0,1):
                        z=(x,y,l,r)
                        assert V.feasible(key,z,0,rev)
                        expected=list(visible(key,z,rev,has,full,exact))
                        actual=list(V.joint_layers(key,z,rev,host,delayed,1,full,exact))
                        assert expected==actual,(name,full,z,expected,actual)
                        assert all(w>=0 for a,b,w in expected)
                        assert sum(w for a,b,w in expected)==2*UNIT-exact
                        count+=1
                        lines+=len(actual)
    assert (len(seen),count)==(2639,724352)
    print('observer shapes, local columns, prefix entries',len(seen),count,lines)


def identify(n,base,slots=()):
    # All alias patterns for n pairs of distinct arrival addresses,
    # with base existing ranks numbered from zero. Each item may use a
    # repeated address, or the next free rank.
    if len(slots)==2*n:
        yield base,tuple(zip(slots[::2],slots[1::2]))
        return
    for a in range(base+1):
        if len(slots)%2 and slots[-1]==a:
            continue
        yield from identify(n,max(base,1+a),slots+(a,))


def arrival():
    # The first two ranks are the root arrivals. Extra ranks are
    # distinct from these two and each other. Enumerate all possible
    # repetitions within and among up to two required gates.
    from math import factorial
    trials=patterns=0
    for m,b in product(range(3),repeat=2):
        scale=factorial(m+1)
        for size,required in identify(m,2+b):
            hits=0
            for r in permutations(range(size)):
                clock=max(r[0],r[1])
                if any(t>=clock for t in r[2:2+b]):
                    continue
                release=[max(r[u],r[v]) for u,v in required]
                if any(t>clock for t in release):
                    continue
                ties=release.count(clock)
                hits+=scale//(1+ties)
            empirical=Q(hits,scale*factorial(size))
            exact=sum(Q(1,1+sum(i in pair for pair in required)) for i in (0,1))/size
            assert empirical==exact and UNIT*exact>=mass(m,b)
            trials+=factorial(size)
            patterns+=1
    print('arrival alias patterns, strict rank orders',patterns,trials)
    # Extra hint in the X chain. The hint may equal *either* rank in
    # the arriving pair, including the address selected by the first bit.
    for hint in (1,2,3):
        hit=0
        for r in permutations(range(4)):
            x,u,v=r[:3]
            h=r[hint]
            if (u<x<v if hint==1 else h<x<u):
                assert h<x<max(u,v)
                hit+=1
        assert hit==4
    print('PASS extra hint with first, second or distinct address')


if __name__=='__main__':
    cfg=json.loads((Path(__file__).parent/'master.json').read_bytes())
    arrival()
    all_prefixes(cfg)
    print('PASS visibility audit')
