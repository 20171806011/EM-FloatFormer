"""R304 Supplement 82, finite checks for the two archive constructions.
The asymptotic covering argument is in the proof. Standard library only.
"""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")


def layout(m, a, strong):
    b = a if strong else 0
    length = m - 2*a - b
    assert a>=2 and length>=8
    special = (m, m+1)
    s, j = special
    ring = list(range(length))
    connectors = list(range(length,length+b))
    lumps = [(m-2*a+2*k,m-2*a+2*k+1) for k in range(a)]
    entry = connectors[0] if b else lumps[0][0]
    gates = {}
    for side in (0,1):
        def place(root,first,second,third):
            assert (side,root) not in gates and len({first,second,third})==3
            gates[side,root] = tuple((1-side,k) for k in (first,second,third))
        for i in ring:
            place(i,s,i,(i+1-2*side)%length)
        for k,c in enumerate(connectors):
            place(c,j,c,lumps[k][0] if not side else connectors[(k+1)%b])
        for u,v in lumps:
            for target in (u,v):
                place(target,u,j,v)
        place(s,s,j,ring[0])
        place(j,j,s,entry)
    assert set(gates)==set(product((0,1),range(m+2)))
    return gates,ring,connectors,lumps


def reachable(gates):
    start = next(iter(gates))
    def visit(graph):
        done = {start}
        stack = [start]
        while stack:
            for v in graph[stack.pop()]:
                if v not in done:
                    done.add(v)
                    stack.append(v)
        return done
    reverse = {u:[] for u in gates}
    for u in gates:
        for v in gates[u]:
            reverse[v].append(u)
    return len(visit(gates)),len(visit(reverse))


def mux(a,b,c):
    return (b,c)[a]


def essentials():
    for k in range(3):
        pairs = []
        for x in product((0,1),repeat=3):
            y = list(x)
            y[k] ^= 1
            if mux(*x)!=mux(*y):
                pairs.append(x)
        assert pairs
    # On the subcube of support, no first read of a data input works.
    for k in (1,2):
        for value in (0,1):
            for alt in set(range(3))-{k}:
                seen = set()
                for x in product((0,1),repeat=3):
                    if x[k]==value:
                        seen.add((x[alt],mux(*x)))
                assert len(seen)>2


def supports(m):
    tiny = {0} | {1<<i for i in range(m)}
    tiny.update((1<<i)|(1<<j) for i,j in combinations(range(m),2))
    g = 7
    pools = [{(x,k) for x in tiny} | {(k,x) for x in tiny} for k in (0,g)]
    assert not (pools[0] & pools[1])
    assert all(u.bit_count()+v.bit_count()<=5 for p in pools for u,v in p)
    count = 1<<(m+1)
    rare = (count+m-1)//m
    assert len(pools[0])<=count-rare and len(pools[1])<=rare
    ratio = Q((1<<(m-1))-1,(1<<(2*m))-1)
    assert 0<ratio<1/Q(count)
    bound = sum(comb(2*m,i) for i in range(1,11))*ratio
    assert bound<Q(1,2)
    return tiny,pools,bound


def witness_pins(m,gates,ring,lumps):
    for side in (0,1):
        for slot,items in [(m,ring[::2][:4]),(m+1,[u for u,_ in lumps[:4]])]:
            center = (side,slot)
            seen = set()
            assert len(items)==4
            for p in items:
                key = 1-side,p
                assert center in gates[key]
                rest = ({key}|set(gates[key]))-{center}
                assert len(rest)==3 and not rest&seen
                seen.update(rest)


def test_data(m,gates,ring,connectors,lumps):
    # With J=0 verify every prediction, varying all free local data bits.
    for s in (0,1):
        expected = {}
        for i in ring:
            k = ring[(i+s)%len(ring)]
            expected[0,i] = ((1,k),)
            expected[1,k] = ((0,i),)
        for side in (0,1):
            for c in connectors:
                expected[side,c] = ((1-side,c),)
            for pair in lumps:
                for i in pair:
                    expected[side,i] = tuple((1-side,k) for k in pair)
        assert len(expected)==2*m
        for key,neighbors in expected.items():
            addr = gates[key]
            other = sorted(k for k in set(addr+neighbors) if k[1]<m)
            for t in product((0,1),repeat=len(other)):
                d = dict(zip(other,t))
                for h in (0,1):
                    d[h,m],d[h,m+1] = s,0
                assert mux(*(d[v] for v in addr))==int(all(d[v] for v in neighbors))

def graph_case(m,a):
    tiny,pools,bound = supports(m)
    options = {(side,j):{z[side] for z in pools[j]} for side,j in product((0,1),repeat=2)}
    for seen in options.values():
        assert tiny<=seen
    print('m, a, support sizes',m,a,len(pools[0]),len(pools[1]),
          'small-word probability bound below 2^-'+str((bound.denominator//bound.numerator).bit_length()-1))
    for strong in (False,True):
        gates,ring,connectors,lumps = layout(m,a,strong)
        by = Counter(v for g in gates.values() for v in g)
        counts = reachable(gates)
        assert strong==(min(counts)==len(gates))
        unreturned = sum(key not in gates[v] for key in gates for v in gates[key])
        assert unreturned>=2*len(ring)+4*a-12
        for side in (0,1):
            assert by[side,m]>=len(ring) and by[side,m+1]>=2*a
        patterns = set()
        for bank,i in gates:
            opposite = 1-bank
            pattern = tuple(min(t,m+1) for s,t in gates[bank,i] if s==opposite)
            assert len(pattern)==3
            for val in product((0,1),repeat=3):
                y = dict(zip(pattern,val))
                data = sum(t<<k for k,t in y.items() if k<m)
                assert data in options[opposite,y.get(m+1,0)]
                patterns.add((bank,i,val))
        assert len(patterns)==8*len(gates)
        witness_pins(m,gates,ring,lumps)
        test_data(m,gates,ring,connectors,lumps)
        print('strong, ring, connectors, reachable both ways, unilateral, patterns',
              strong,len(ring),len(connectors),counts,unreturned,len(patterns))


def miniature():
    # Full source enumeration on a small space, only for index mechanics.
    # A fixed m-1 dimensional space of data centers (low m-1 coordinates).
    m = 4
    q = 1<<(m+1)
    dim = m-1
    width = 1<<dim
    n = m+2
    table = {(s,k):(k<<dim) | ((k+3*s)%width) for s in (0,1) for k in range(q)}
    stats = Counter()
    for source in range(1<<(2*n)):
        raw = source>>4
        xs,ys,xj,yj = [(source>>i)&1 for i in range(4)]
        s,k = xs,raw>>dim
        j = int(k<(q+m-1)//m)
        center = raw^table[s,k]
        message = (center<<3)+((xs^ys)<<2)+((xj^j)<<1)+(yj^j)
        assert 0<=center<width and 0<=message<1<<n
        recovered = (raw^(message>>3),xs,ys^((message>>2)&1),xj^((message>>1)&1),yj^(message&1))
        assert recovered==(table[s,k],s,s,j,j)
        stats[message,s,k]+=1
    assert len(stats)==(1<<n)*2*q and set(stats.values())=={1}
    print('uniform joint table M,S,K',n,len(stats),'one source per entry')


if __name__=='__main__':
    essentials()
    miniature()
    for m,a in ((64,7),(127,13),(256,26)):
        graph_case(m,a)
    print('PASS archive and address examples')
