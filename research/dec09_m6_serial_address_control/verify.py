"""Exact comparator reachability and bit-serial tests. No hardware required."""
from collections import deque
from itertools import product


def bit(x,k):
    return (x>>k)&1


def adc_beat(x,y,i,state):
    return 1-bit(y,i) if state else bit(x,i)


def adaptive(x,y,n):
    state=1
    reads=[]
    for i in range(n):
        for _ in range(2):
            reads.append(("Y" if state else "X",i))
            state=adc_beat(x,y,i,state)
    return state,reads


def single_bus_two_bits(x,y,n):
    c,a=1,0
    for i in range(n):
        a=bit(x,i)       # first port read, c retained in the other bit
        b=bit(y,i)       # wire valid for this beat only
        c=a if a!=b else c
    return c


def exhaustive_differential():
    checked=dup=0
    degrees=[]
    for n in range(1,9):
        co=0
        for x,y in product(range(1<<n),repeat=2):
            got,reads=adaptive(x,y,n)
            assert got==single_bus_two_bits(x,y,n)==int(x>=y)
            assert len(reads)==2*n
            dup+=sum(reads[2*i]==reads[2*i+1] for i in range(n))
            co+=(-1)**((x.bit_count()+y.bit_count())%2)*got
            checked+=1
        assert co==(1<<(n-1))
        degrees.append(co)
        assert ((1<<n)-1+(1<<(n-1)))%(1<<n)-(1<<(n-1))==-1
    print(f"Exact differential signs: {checked:,} word pairs; {dup:,} counted within-digit duplicate port reads")
    print("Full multilinear coefficient, widths 1..8:", degrees)


def program_reachability():
    v=4
    n=1<<v
    full=(1<<n)-1
    wires=[sum(bit(i,k)<<i for i in range(n)) for k in range(v)]
    ops=[0,full]+wires+[full^x for x in wires]
    fixed={(p,q) for x in wires
           for p,q in product((0,full,x,full^x),repeat=2)}
    controlled=list(product(ops,repeat=2))
    truth=sum(int(i%4>=i//4)<<i for i in range(16))
    out=[]
    for listing in (fixed,controlled):
        q=deque([0,full])
        dist={0:0,full:0}
        while q:
            cur=q.popleft()
            for a,b in listing:
                follow=((full^cur)&a)|(cur&b)
                if follow not in dist:
                    dist[follow]=dist[cur]+1
                    q.append(follow)
        out.append((len(dist),dist.get(truth)))
    assert out==[(21216,None),(41344,4)]
    print("One register bit, all possible two-bit word truth tables:")
    print("  fixed addresses: 21,216 reachable, comparison unreachable")
    print("  gated addresses: 41,344 reachable, comparison needs exactly four beats")


def literal_counterexamples():
    rows=0
    for i,b in product(range(4),range(2)):
        domain=[z for z in range(16) if bit(z,i)==b]
        f=lambda r:int(r%4>=r//4)
        assert any(f(x)^f(y)^f(z)^f(x^y^z)
                   for x,y,z in product(domain,repeat=3))
        rows+=1
    print(f"Every single-literal restriction is nonaffine: {rows} direct square checks")


if __name__=="__main__":
    exhaustive_differential()
    program_reachability()
    literal_counterexamples()
