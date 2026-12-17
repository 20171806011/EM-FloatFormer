"""Exact CPU replay on the actual binary streams. Python standard library only."""
from itertools import combinations, product
from math import comb, lcm
from random import Random
import json

if not __debug__:
    raise RuntimeError("assertions disabled")


def bit(i):
    return 1 << i


def each(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def lit(i, sign):
    return bit(2*i + int(sign > 0))


def panel(signs):
    return sum(lit(i,z) for i,z in enumerate(signs) if z)


def dist(a,b):
    return (a ^ b).bit_count()


def walk(a,b,cap):
    for _ in range(cap):
        missing = a ^ b
        if not missing:
            break
        a ^= missing & -missing
    return a


def family(k):
    h,m = 4*k,8*k+1
    for major,spare in product((-1,1), repeat=2):
        for count in range(k+1):
            for err in combinations(range(h), count):
                word = tuple(-major if i in err else major for i in range(h)) + (spare,)*(h+1)
                tape = (0,)*k+(int(major>0),)+(0,)*(2*k-1)+(int(spare>0),)
                tape += tuple(int(i in err) for i in range(h)) + (0,)*(4*k)
                assert len(tape)==11*k+1 and len(word)==m
                yield tape,word


def repeat_block(data, width, repeats):
    # Low-to-high repetition, avoiding big-integer division by a dense mask.
    result = 0
    while repeats:
        if repeats & 1:
            result = (result << width) | data
        repeats >>= 1
        if repeats:
            data |= data << width
            width *= 2
    return result


class Grid:
    """One bit per full board. A coordinate step changes its radix digit by one."""
    def __init__(self, radix, dims, steps):
        self.total = radix**dims
        self.all = bit(self.total)-1
        self.steps = steps
        self.shifts = []
        for j in range(dims):
            d = radix**j
            mask = repeat_block(bit((radix-1)*d)-1,radix*d,radix**(dims-1-j))
            assert mask.bit_count()*radix == (radix-1)*self.total
            self.shifts.append((d,mask))

    def inverse(self,A):
        for _ in range(self.steps):
            B = A
            for d,mask in self.shifts:
                B |= ((A & mask)<<d) | ((A>>d) & mask)
            A = B
        return A

    def subboards(self,allowed):
        A = self.all
        for j,(_,mask) in enumerate(self.shifts):
            if not allowed & bit(j):
                A &= mask
        return A

    def ball(self,center,A):
        # Translate a precomputed Hamming ball by XOR, binary grids only.
        for j in each(center):
            d,mask = self.shifts[j]
            A = ((A & mask)<<d) | ((A>>d) & mask)
        return A


def layers(k,T):
    nodes = [{} for _ in range(T+1)]
    for tape,word in family(k):
        for t in range(T+1):
            nodes[t].setdefault(tape[:t],set()).add(word)
    return nodes


def game(grid,nodes,initial,encode,protect=False):
    # Backwards on identical observations, with choice of next board AFTER receipt.
    ok = {p: bit(encode(next(iter(W)))) if len(W)==1 else 0
          for p,W in nodes[-1].items()}
    for t in reversed(range(len(nodes)-1)):
        new = {}
        for p,W in nodes[t].items():
            feasible = grid.all
            if protect:
                allowed = bit(len(grid.shifts))-1
                for w in W:
                    allowed &= panel(w)
                feasible = grid.subboards(allowed)
            assert any(p+(s,) in ok for s in (0,1))
            for s in (0,1):
                if p+(s,) in ok:
                    feasible &= grid.inverse(ok[p+(s,)])
            new[p] = feasible
        ok = new
    return bool(ok[()] & bit(initial))


def oracle():
    k,m,T = 1,9,11
    hard = Grid(2,2*m,1)
    half = Grid(5,m,2)
    def half_code(w):
        return sum((2+2*z)*5**j for j,z in enumerate(w))
    # Sanity checks on unrestricted physical graph and independent signed half-grid.
    for r,d,s in ((2,6,1),(5,3,2)):
        g = Grid(r,d,s)
        states = [tuple((i//r**j)%r for j in range(d)) for i in range(g.total)]
        for i,x in enumerate(states):
            assert g.inverse(bit(i)) == sum(bit(j) for j,y in enumerate(states)
                if sum(abs(a-b) for a,b in zip(x,y))<=s)
    results = []
    for t in (10,11,12):
        nodes = layers(k,t)
        record = [t,game(hard,nodes,0,panel),game(hard,nodes,0,panel,True),
                  game(half,nodes,half_code((0,)*m),half_code)]
        assert record==[t,t>=12,t>=12,t>=11]
        results.append(record)
    nodes = layers(k,T)
    balls = [1]
    for t in range(1,T+1):
        balls.append(hard.inverse(balls[-1]))
        assert balls[-1].bit_count()==sum(comb(2*m,r) for r in range(t+1))
    prefix_min = []
    cuts = []
    for t,layer in enumerate(nodes):
        sizes = []
        for p,W in layer.items():
            centers = balls[t]
            for w in W:
                centers &= hard.ball(panel(w),balls[T-t])
            assert centers
            sizes.append(centers.bit_count())
            if t==3:
                cuts.append(list(each(centers)))
        prefix_min.append([t,len(layer),min(sizes)])
    assert len(cuts)==2 and list(map(len,cuts))==[4,4]
    distances = [dist(x,y) for x in cuts[0] for y in cuts[1]]
    assert distances==[6]*16 and min(distances)>2*(3-1)
    return dict(rows=m,worlds=len(nodes[0][()]),physical_boards=hard.total,
                half_grid=half.total,deadline_terminal_protected_half=results,
                time_nodes_min_local_centers=prefix_min,
                centers_at_time_3=[len(c) for c in cuts],cross_distances=sorted(set(distances)))


def scale_path(k,tape,word):
    h,m = 4*k,8*k+1
    S = lcm(h,h+1,6*k)
    major,spare = 2*tape[k]-1,2*tape[3*k]-1
    first = (major*(S//2),)*h+(0,)*(h+1)
    second = first[:h]+(spare*S,)*(h+1)
    end = tuple(z*S for z in word)
    x = (0,)*m
    out = [x]*(k+1)
    for n,goal in ((2*k,first),(h+1,second),(3*k,end)):
        for i in range(1,n+1):
            numer = [(n-i)*a+i*b for a,b in zip(x,goal)]
            assert all(z%n==0 for z in numer)
            out.append(tuple(z//n for z in numer))
        x = goal
    assert out[-1]==end and len(out)==10*k+2
    return S,out


def check_family(k):
    data = {}
    h,m,T = 4*k,8*k+1,10*k+1
    rows = list(family(k))
    assert len(rows)==len(set(w for _,w in rows))==4*sum(comb(h,i) for i in range(k+1))
    count = 0
    for tape,word in rows:
        S,path = scale_path(k,tape,word)
        final = panel(word)
        q = 0
        for t in range(11*k+2):
            if t<=k:
                center = 0
            elif t<=3*k:
                center = panel((2*tape[k]-1,)*t)
            elif t<=7*k+1:
                optimistic = (2*tape[k]-1,)*h+(2*tape[3*k]-1,)*(h+1)
                center = panel(optimistic[:t])
            else:
                center = panel(word[:t])
            before = q
            if 3*k<t<=7*k+1:
                q |= lit(h+t-3*k-1,2*tape[3*k]-1)
            elif t>7*k+1:
                j = t-(7*k+2)
                q |= lit(j,word[j])
            assert dist(q,before)<=1 and q & ~final == 0
            if t<=T:
                assert center.bit_count()<=t and dist(center,final)<=T-t
                assert all(-S<=x<=S for x in path[t])
                if t:
                    assert sum(abs(x-y) for x,y in zip(path[t],path[t-1]))<=S
            state = (q,center if t<=T else None,path[t] if t<=T else None)
            assert data.setdefault(tape[:t],state)==state
            count += 1
        assert q==final
    goals = {w for _,w in rows}
    for s in (-1,1):
        ref = (s,)*m
        alternatives = [tuple(-s if (i*k<=j<(i+1)*k or (j>=h and i==0)) else s
                              for j in range(m)) for i in range(4)]
        assert ref in goals and set(alternatives)<=goals
        assert all(sum(w[j]!=ref[j] for w in alternatives)==1 for j in range(m))
    return dict(k=k,scenarios=len(rows),prefix_checks=count,distinct_prefixes=len(data),
                soft_end=T,physical_end=11*k+1,scale=S)


def fronts():
    # Enumerate main-correct, main-wrong, auxiliary +/- and both-on counts.
    # Total lights <=3k; every tuple is realizable in the two blocks.
    count = 0
    ncases = 0
    for k in range(1,9):
        m = 8*k+1
        sizes = [None]*(k+1)
        for g in range(3*k+1):
            for p in range(3*k-g+1):
                for u in range(3*k-g-p+1):
                    for v in range(3*k-g-p-u+1):
                        for d in range((3*k-g-p-u-v)//2+1):
                            count += 1
                            weight = g+p+u+v+2*d
                            # Direct worst cost over number of purities flipped
                            # and both possible auxiliary signs. Flipping a
                            # wrong or neutral row cannot increase this maximum.
                            worst = max(m-g+p+2*i+sgn*(u-v)
                                        for sgn in (-1,1) for i in range(min(g,k)+1))
                            for delta in range(k+1):
                                ncases += 1
                                ok = worst<=m-delta
                                if delta:
                                    assert ok==(g-p-abs(u-v)>=2*k+delta)
                                if delta==k:
                                    assert ok==(weight==g==3*k)
                                if ok:
                                    if sizes[delta] is None or weight<sizes[delta]:
                                        sizes[delta] = weight
        assert sizes==[0]+[2*k+delta for delta in range(1,k+1)]
    return dict(max_k=8,profile_counts=count,deadlines_checked=ncases)


# Represent u + a*v by integer coefficients; irrational test is reduced to
# comparing squares with explicit sign cases, never a floating comparison.
def nonneg(u,v,a):
    if a:
        p,q = a
        return q*u+p*v>=0
    z = 2*u-v
    if v>=0:
        return z>=0 or z*z<=5*v*v
    return z>=0 and z*z>=5*v*v


def update(x,y,S,a):
    if nonneg(x,-S,a):
        return 1
    if nonneg(-x,-S,a):
        return -1
    return y if x*y>0 else 0


def debt(x,y,S,a):
    return (x,-S*y) if nonneg(x,-S*y,a) else (-x,S*y)


def chase(a,S,b,path):
    T,m = len(path)-1,len(path[0])
    assert path[0]==(0,)*m and all(abs(x)==S for x in path[-1])
    D = next(d for d in range(T+1) if nonneg(-T,T+d,a))
    y = (0,)*m
    V = (0,0)
    board = want = 0
    actual = [0]
    maxlag = swaps = 0
    for t in range(1,T+1):
        x = path[t]
        assert all(abs(z)<=S for z in x) and sum(abs(z-w) for z,w in zip(x,path[t-1]))<=b*S
        new = tuple(update(z,w,S,a) for z,w in zip(x,y))
        swaps += sum(z*w<0 for z,w in zip(new,y))
        q = panel(new)
        clicks = dist(want,q)
        U,W = map(sum,zip(*(debt(z,w,S,a) for z,w in zip(x,new))))
        assert nonneg(V[0]+b*S-U,V[1]-S*clicks-W,a)
        assert nonneg(b*t*S-U,-W,a) and nonneg(-U,S*m-W,a)
        nxt = walk(board,q,b)
        assert dist(nxt,board)<=b
        lag = dist(nxt,q)
        assert lag==0 or lag+b<=dist(board,want)+clicks
        maxlag = max(maxlag,lag)
        # Check (1-a)bt + a^2 m - (a lag + V) >= 0.
        r,h = b*t*S-U,-b*t*S-lag*S-W
        if a:
            p,d = a
            assert nonneg(r*d*d+m*S*p*p,h*d*d,a)
        else:
            assert nonneg(r+m*S,h-m*S,a)
        y,want,board,V = new,q,nxt,(U,W)
        actual.append(board)
    assert want==panel(path[-1]) and V==(S*m,-S*m)
    tail = dist(want,board)
    assert tail<=b*D
    for _ in range(D):
        board = walk(board,want,b)
        actual.append(board)
    assert board==want and all(dist(v,w)<=b for v,w in zip(actual,actual[1:]))
    return actual,maxlag,tail,swaps


def mixed(seed,m,b):
    # All 64 binary words of length 6. The first six actions can involve
    # fully arbitrary nonmonotone motion, then predeclared targets are filled.
    # Any arithmetical sampling is deterministic and is not a theorem assumption.
    rng = Random(seed)
    S = 13
    nodes = {():[(0,)*m]}
    for t in range(6):
        next_nodes = {}
        for p,path in nodes.items():
            for s in range(2):
                x = list(path[-1])
                for _ in range(b):
                    j = rng.randrange(m)
                    x[j] = max(-S,min(S,x[j]+rng.randrange(-S,S+1)))
                next_nodes[p+(s,)] = path+[tuple(x)]
        nodes = next_nodes
    for p,path in nodes.items():
        target = tuple(S if rng.getrandbits(1) else -S for _ in range(m))
        for _ in range((2*m+b-1)//b):
            cap = S*b
            x = list(path[-1])
            for j in range(m):
                delta = max(-cap,min(cap,target[j]-x[j]))
                x[j] += delta
                cap -= abs(delta)
            path.append(tuple(x))
        assert path[-1]==target
        yield p+(0,)*(len(path)-7),S,path


def rounding():
    report = {}
    cases = [(m,b) for m in (1,4,9,17) for b in (1,2,4,8)]
    for a in ((1,2),(8,13),None):
        latch_steps = paths = lag = tail = swaps = 0
        for S in (13,17,26):
            for x in range(-S,S+1):
                for y in (-1,0,1):
                    w = update(x,y,S,a)
                    u,v = debt(x,y,S,a)
                    r,h = debt(x,w,S,a)
                    assert nonneg(-r,S-h,a)
                    e,f = u-r,v-h-S*abs(y-w)
                    assert nonneg(e,f,a) and nonneg(-e,-f,a)
                    latch_steps += 1
        trees = [(b,list(mixed(1000+m*10+b,m,b))) for m,b in cases]
        trees += [(1,[(p,*scale_path(k,p,w)) for p,w in family(k)]) for k in (1,2)]
        for b,tree in trees:
            seen = {}
            for p,S,path in tree:
                actual,d,e,f = chase(a,S,b,path)
                T = len(path)-1
                for t,z in enumerate(actual):
                    key = t,p[:min(T,t)]
                    value = path[min(T,t)],z
                    assert seen.setdefault(key,value)==value
                paths += 1
                lag = max(lag,d)
                tail = max(tail,e)
                swaps += f
        assert lag>0 and tail>0 and swaps>0
        tag = 'golden' if not a else '%d/%d'%a
        report[tag] = dict(latch_checks=latch_steps,paths=paths,trees=len(trees),
                           largest_lag=lag,largest_tail_flips=tail,opposite_jumps=swaps)
    return report


if __name__ == '__main__':
    print(json.dumps(dict(oracle=oracle(),frontiers=fronts(),
                          families=[check_family(k) for k in range(1,4)],
                          rounding=rounding()),indent=2,sort_keys=True))
