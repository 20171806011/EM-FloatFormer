"""Exact executable checks. No simulation, file download, or numerical sampling."""
from fractions import Fraction
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Python assertions disabled")


def local(m, L, colors):
    # C=0, S=1. A = mL; no local B in the live queue.
    A = m*L
    D = []
    for i in range(m):
        for t in range(L):
            c = i*L+(t+1)%L
            s = ((i+1)%m)*L+t+1 if t+1<m else A if t+1==m else i*L+t
            D.append((c, s))
    return D+[(A, A)], list(map(int, ''.join(colors)))+[1]


def scalar(x, m, D, o):
    # Clocked task definition used ONLY to generate target bits.
    s = 0
    for j,b in enumerate(x, 1):
        if j==m and b: return False
        s = D[s][b]
    return bool(o[s])


def tables(d, m, D, o):
    H = len(D)
    A = H-1
    queues = list(product(range(H), repeat=d))
    rank = {q:i for i,q in enumerate(queues)}
    sink = len(queues)
    out = [all(o[i] for i in z) for z in queues]+[False]
    regular, whole, head = [], [], []
    for q in queues:
        r = tuple(rank[q[1:]+(v,)] for v in D[q[0]])
        regular.append(r)
        whole.append((sink,sink) if A in q else r)
        head.append((sink,sink) if A == q[0] else r)
    for table in (regular,whole,head): table.append((sink,sink))
    # Explicit binary prefix trie loading the stationary queue, no timing port.
    boot = regular.copy()
    action = {}
    for k in range(d*m):
        for x in product(range(2),repeat=k):
            action[x]=len(regular)+len(action)
    for x in action:
        nxt = []
        for b in range(2):
            y = x+(b,)
            if y in action:
                u = action[y]
            else:
                u=0
                for a in y: u=regular[u][a]
                if A in queues[u]: u=sink
            nxt.append(u)
        boot.append(tuple(nxt))
    assert len(regular)==H**d+1 and len(boot)==H**d+2**(m*d)
    return regular,whole,head,boot,action[()],out


def masks(N):
    # Every bit in a Python integer stands for one complete word.
    total=2**N
    allbits=(1<<total)-1
    rows=[]
    for j in range(N):
        b=2**(N-1-j)
        zero=allbits//((1<<b)+1)
        rows.append((zero,allbits^zero))
    return rows


def run(rows,tables,x0,out):
    states={x0:(1<<(1<<len(rows)))-1}
    assert len(tables)==len(rows)
    for (zero,one),table in zip(rows,tables):
        nxt={}
        for z,alive in states.items():
            a,b=table[z]
            nxt[a]=nxt.get(a,0)|(alive&zero)
            nxt[b]=nxt.get(b,0)|(alive&one)
        states={s:v for s,v in nxt.items() if v}
    assert max(states)<len(out)
    return sum(v for q,v in states.items() if out[q])


def toy(L,n,colors,all_tapes):
    m,d=2,2
    D,o=local(m,L,colors)
    H=len(D)
    T=m+L+n
    N=d*T
    reg,whole,head,boot,x0,out=tables(d,m,D,o)
    scalar_bits={x:scalar(x,m,D,o) for x in product(range(2),repeat=T)}
    target=bytearray((1<<N)//8)
    for i,x in enumerate(product(range(2),repeat=N)):
        if all(scalar_bits[x[j::d]] for j in range(d)):
            target[i//8] |= 1<<(i%8)
    target=int.from_bytes(target,"little")
    rows=masks(N)
    assert target and run(rows,[boot]*N,x0,out)==target
    cut=d*(m+L)
    unit=1<<(N-cut)
    rank=len({(target>>(unit*i)) & ((1<<unit)-1) for i in range(1<<cut)})
    ans=dict(m=m,L=L,n=n,d=d,physical_length=N,words=1<<N,
             queue_width=len(reg),boot_width=len(boot),aligned_cut=rank)
    if not all_tapes:
        assert rank==H**d+1
        return ans
    mass=[0,0]
    good=[0,0]
    changes=[None,None]
    for tape in product(range(2),repeat=N):
        stop=d*(m+L-1)+1
        broadcast=any(tape[d*m:stop]) and not any(tape[stop:])
        local_ok=all(any(tape[i+d*m:cut:d]) and not any(tape[i+cut::d]) for i in range(d))
        for j,table in enumerate((whole,head)):
            now=run(rows,[table if b else reg for b in tape],0,out)==target
            assert now==(broadcast,local_ok)[j]
            if now:
                good[j]+=1
                mass[j]+=4**(N-sum(tape))
        if broadcast!=local_ok and changes[local_ok] is None:
            changes[local_ok]=''.join(map(str,tape))
    q=Fraction(4,5)
    probabilities=[Fraction(x,5**N) for x in mass]
    assert probabilities==[(1-q**(d*(L-1)+1))*q**(d*(n+1)-1),((1-q**L)*q**n)**d]
    assert all(changes)
    ans.update(tapes=1<<N,full_word_tape_pairs=4**N,algorithms_per_pair=2,
               simultaneous_broadcast=good[0],simultaneous_independent=good[1],
               p_one_fifth_broadcast=str(probabilities[0]),
               p_one_fifth_independent=str(probabilities[1]),
               broadcast_only=changes[0],independent_only=changes[1])
    return ans


def intervals():
    # Directly distribute the first useful and last safe micro-steps.
    cases=0
    for d,m,L,n in product(range(1,17),range(2,8),range(8,16),range(1,5)):
        T=d*(m+L+n)
        spans=[(d*(m-1)+i+1,d*(m+L-1)+i) for i in range(1,d+1)]
        a=max(x for x,_ in spans)
        b=min(y for _,y in spans)
        assert (a,b)==(m*d+1,d*(m+L-1)+1)
        assert b-a+1==d*(L-1)+1 and T-b==d*(n+1)-1
        cases+=1
    return cases


def examples():
    N,m,k=1661,7,1
    x=Fraction(9913,10000)
    assert x*(1-x**760)>Fraction(99,100)
    assert m>(2*k+1)*(k+1)
    ans=[]
    for M in (184698,92349):
        L=N*M
        r=2*M
        n=r+k+2
        T=m+L+n
        H=m*L+1
        W=H+1
        assert M>=m+m*N+3 and L-1>=760*(n+1)
        if M==184698:
            assert W==2**31
        else:
            assert H==2**30
        samples=[]
        for d in (1,2,3,8,31,64,1000):
            low=H**d+1
            top=H**d+2**(m*d)
            assert low<=top<2*low
            rbits=(low-1).bit_length()
            dbits=(top-1).bit_length()
            if d==1:
                assert W+k+1<=W+m*m<=top
                assert dbits==(W+k).bit_length()
            else:
                assert rbits==dbits
            assert rbits==(31*d if W==2**31 else 30*d+1)
            samples.append(dict(d=d,iid_bits=rbits,det_bits=dbits))
        ans.append(dict(m=m,N=N,M=M,L=L,r=r,n=n,T=T,W=W,
             solo_deterministic_lower=W+k+1,solo_deterministic_upper=W+m*m,
             pair_exact_iid=H**2+1,pair_deterministic_upper=H**2+2**(2*m),
             bit_checks=samples))
    return ans


if __name__=="__main__":
    print(json.dumps(dict(full=toy(3,1,['110','111'],True),
                          saturated=toy(4,3,['1100','1110'],False),
                          window_intersections=intervals(), examples=examples()),
                          indent=2,sort_keys=True))
