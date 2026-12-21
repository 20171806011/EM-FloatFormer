"""Second check of the finite structural lemmas used by R304 79.

No imports from earlier checkers. Extract only their literal witness arrays.
An operation is evaluated on its own actual addresses. Inequalities are
rounded down to integers at scale D. Comparisons are strict.
"""
from ast import parse, Assign, Name, Constant, walk
from fractions import Fraction as Q
from functools import cache
from itertools import product, combinations, combinations_with_replacement, permutations
from pathlib import Path
import base64
import zlib
import json

if not __debug__:
    raise RuntimeError('enable assertions')
ROOT = Path(__file__).resolve().parents[1]
D = 10**20
S = 10**11
BOX = ((Q('0.452635694306432'),Q('0.452635694308432')),
       (Q('0.283617917258245'),Q('0.283617917258445')),
       (Q('1.1303531785'),Q('1.1303531790')))
ALL = 'PBRAXOTUMNDI'
GATES = {'P':(1,2), 'B':(2,2), 'A':(2,8), 'X':(2,6), 'O':(2,14),
         'T':(3,228), 'U':(3,78)}
SLOTS = ('P','BR','AA','XX','OO','TMD','UNI')
OWNER = {s:word[0] for word in SLOTS for s in word}
ROLES = {a[0]:a for a in SLOTS}
STATS = {}


def witness(script, name):
    path = ('s62/ports' if script=='ports' else 's31-36/'+script)+'.py'
    syntax = parse((ROOT/path).read_bytes())
    rhs, = [node.value for node in syntax.body if isinstance(node,Assign)
            and any(isinstance(n,Name) and n.id==name for n in node.targets)]
    txt, = [n.value for n in walk(rhs) if isinstance(n,Constant) and type(n.value)==str]
    if txt.strip()[0] not in '[{':
        txt = zlib.decompress(base64.b64decode(txt))
    return json.loads(txt)


def record(title, lower):
    # All inputs in units D*S.
    assert lower > 0, (title,lower)
    n,g = STATS.get(title,(0,lower))
    STATS[title] = n+1,min(lower,g)


def row_sum(items, value):
    total = 0
    for instruction, weight in items:
        assert type(weight)==int and weight>0
        total += weight*value(instruction)
    return total


def tick(i):
    return i*(D//1000)


@cache
def mon(a,b,c,hi=False):
    result = Q(1)
    for (left,right),exponent in zip(BOX,(a,b,c)):
        u = right if (exponent>=0)==hi else left
        result *= u**exponent
    return result


@cache
def factor(a,b,c):
    return (D*mon(a,b,c))//1


def odds_bound(sign,lo,hi):
    # For sign*(J1-rho*J0) the J0 coefficient is -sign*rho.
    assert sign in (-1,1) and lo<=hi
    if sign==-1:
        return factor(1,hi,0)
    return (-D*mon(1,lo,0,True))//1


def bit(i,j):
    return (i>>j)&1


def enc(bits):
    return sum(y<<j for j,y in enumerate(bits))


@cache
def vectors(n):
    return [tuple(bit(i,j) for j in range(n)) for i in range(1<<n)]


@cache
def trees(d):
    # A first address and a constant or a literal on each side.
    words = vectors(d)
    literals = {(b,)*len(words) for b in (0,1)}
    for j in range(d):
        for b in (0,1):
            literals.add(tuple(x[j]^b for x in words))
    T = set(literals)
    for i in range(d):
        for a,b in product(literals,repeat=2):
            T.add(tuple((a,b)[x[i]][k] for k,x in enumerate(words)))
    return [enc(vals) for vals in sorted(T)]


def permute(d,m,p):
    return enc(bit(m,enc(x[j] for j in p)) for x in vectors(d))


def gate_orbits():
    for d in (1,2,3):
        expected = {m for m in trees(d)
                    if all(any(bit(m,y)!=bit(m,y^(1<<j)) for y in range(1<<d))
                           for j in range(d))}
        computed = set()
        for k,m in GATES.values():
            if k==d:
                for p in permutations(range(d)):
                    mask = permute(d,m,p)
                    computed.update((mask,mask^((1<<(1<<d))-1)))
        assert computed==expected
    # Bring the indicated input to slot zero and keep others in gate order.
    for word in SLOTS:
        d,m = GATES[word[0]]
        for j,s in enumerate(word):
            p = positions(d,j)
            t = permute(d,m,tuple(p.index(i) for i in range(d)))
            assert t==directed(s)
            assert t in trees(d)


def positions(d,j):
    return (j,)+tuple(i for i in range(d) if i!=j)


def directed(s):
    # Character order in ALL.
    return (2,2,4,8,6,14,228,78,226,46,184,116)[ALL.index(s)]


def basic(i,y,g):
    return tick((115-1000*y, 1000*y-283, 1000*g-316, 1000*(y^g)-113,
                 2000*(y|g)-697)[i])


@cache
def center(d,m,x,y,g,code):
    # Projection certificate. Track the changes in the three powers of
    # q, r and c on a compatible assignment, before relabeling kept bits.
    f = bit(m,y)
    if code[0]==-2:
        _,j,i = code
        assert 0<=j<d and 0<=i<5
        return basic(i,bit(y,j),bit(g,j))
    if len(code)==1:
        k, = code
        assert 0<=k<=4
        if k<=1:
            return factor(-x,-(x^f),1)-D if k==x else -D
        if k==2:
            return factor(1-2*x,0,0)-D
        return factor(0,(x^(k-3))-(x^f),0)-D

    mask,root,number = code
    assert 0<=mask<2**(d+1)
    remove = mask&1
    keep = [j for j in range(d) if bit(mask,j+1)]
    dead = [j for j in range(d) if j not in keep]
    a,b,c = 0,0,0
    for j in keep[::-1]:
        number,z = divmod(number,6 if remove else 10)
        orig = bit(g,j)
        pred = (orig,0,1,x,x^1)[z//2]
        u = bit(y,j)
        a += (1-2*u)*(z%2)
        b += (u^pred)-(u^orig)
    choices = [0,1]+[bit(y,k)^h for k in keep for h in (0,1)]
    accepts = True
    for j in dead[::-1]:
        number,t = divmod(number,len(choices))
        u = bit(y,j)
        accepts &= u==choices[t]
        a -= u
        b -= u^bit(g,j)
        c += 1
    assert number==0
    if remove:
        assert root in (0,1)
        accepts &= root==x
        a -= x
        b -= x^f
        c += 1
    else:
        menu = trees(len(keep))
        h,i = divmod(root,len(menu))
        assert h in (0,1)
        p = bit(menu[i],enc(bit(y,k) for k in keep))
        a += (1-2*x)*h
        b += (x^p)-(x^f)
    return factor(a,b,c)-D if accepts else -D


def coordinates(x,f):
    e = x^f
    return x,f,e,-x,-f,-e,x+f+e


def projections():
    data = witness('edges','HULL')
    result = {}
    for s,(d,m) in GATES.items():
        for inverse in (False,True):
            mask = m^((1<<(1<<d))-1) if inverse else m
            rows = data[str(d)+'.'+str(mask)]
            if not inverse:
                result[s] = tuple(bound for bound,_ in rows)
            assert len(rows)==(1 if inverse else 7)
            for i,row in enumerate(rows):
                if not inverse:
                    bound,row = row
                if not row:
                    assert not inverse and i==5 and bound==0
                    continue
                assert all(h[0]!=-2 for h,w in row)  # no prior marginal assumption
                for x in (0,1):
                    for y,g in product(range(1<<d),repeat=2):
                        v = row_sum(row,lambda h:center(d,mask,x,y,g,tuple(h)))
                        if not inverse:
                            v += S*(tick(bound)-D*coordinates(x,bit(mask,y))[i])
                        record('projection',v)
    assert all(p<=283 and t<=316 and e<=113 and a<=-115 and u<=697
               for p,t,e,a,_,_,u in result.values())
    assert result['X'][3] < -207
    assert all(result[s][0]<207 for s in 'AB')
    print('verified gate boxes',result)
    return result


class Edge:
    def __init__(self,left,right,mutual,rows=(),row0=(),row1=()):
        self.roles = left,right
        assert mutual in (0,1) and (mutual or right in GATES)
        d,e = (len(ROLES[OWNER[u]]) for u in self.roles)
        self.masks = directed(left),directed(right)
        self.slots = (tuple(range(1,1+d)),
                      ((0,) if mutual else ())+tuple(range(1+d,1+d+e-mutual)))
        self.bank = (0,)+(1,)*d+(0,)*(e-mutual)
        self.arity = len(self.bank)
        self.local = row0,row1
        self.rows = rows
        self.memo = {}

    def value(self,i,z):
        return bit(self.masks[i],enc(z[j] for j in self.slots[i]))

    def op(self,code,v,z):
        k,*data = code
        if k==-1:
            i,j = data
            assert i in (0,1) and 0<=j<=6
            side = OWNER[self.roles[i]]
            t = (3,0,4,1,5,2,6)[j]
            return D*coordinates(z[i],v[i])[t]-tick(BOUNDS[side][t])
        if k==-2:
            i,j = data
            assert i>=2 and j in (0,1)
            return basic(j,z[i],0)
        delta = -(z[0]^v[0])-(z[1]^v[1])
        if k==-3:
            # Pin the two endpoints. The indicated subevent suffices.
            return factor(-z[0]-z[1],delta,2)-D if data==[enc(z)] else -D
        assert k==0
        dead,trees_new = data
        kill = {i for i,_ in dead}
        assert len(kill)==len(dead)
        for i,j in dead:
            assert 0<=i<len(z) and j>=0
            if j<2:
                t = j
            else:
                pos = (j-2)//2
                assert pos not in kill and self.bank[i]==self.bank[pos]
                t = z[pos]^(j&1)
            if z[i]!=t:
                return -D
        stay = [i for i in range(2) if i not in kill]
        assert len(stay)==len(trees_new)
        for i,(m,*slots) in zip(stay,trees_new):
            assert m in trees(len(slots))
            assert all(0<=j<len(z) and j not in kill and self.bank[i]!=self.bank[j]
                       for j in slots)
            delta += z[i]^bit(m,enc(z[j] for j in slots))
        return factor(-sum(z[i] for i in kill),delta,len(kill))-D

    def hidden(self,i,v,z):
        if not self.local[i]:
            return 0
        inp = self.slots[i]
        d = len(inp)
        known = v[1-i] if inp[0]==1-i else None
        y = enc(z[j] for j in inp)
        key = i,z[i],y,known
        if key not in self.memo:
            def ev(g):
                return row_sum(self.local[i],
                       lambda tag:center(d,self.masks[i],z[i],y,g,tuple(tag)))
            self.memo[key] = min(ev(g) for g in range(1<<d)
                                 if known is None or bit(g,0)==known)
        return self.memo[key]

    def eval(self,z,extra=None):
        assert len(z)==self.arity
        v = self.value(0,z),self.value(1,z)
        def step(code):
            if code[0] in (-6,-7):
                assert extra is not None
                return extra(code,v,z)
            return self.op(code,v,z)
        return row_sum(self.rows,step)+self.hidden(0,v,z)+self.hidden(1,v,z)


def is_excluded(a,b,w):
    return (a,b,w) in REMOVED or (w and (b,a,w) in REMOVED)


def choices(a,skip=''):
    return [(s,w) for w in (0,1) for s in (ALL if w else GATES)
            if s not in skip and not is_excluded(a,s,w)]


def edges():
    out = set()
    for name in ('ROWS','EXTRA'):
        for (a,b,w),rows in witness('edges',name):
            s,t = ALL[a],ALL[b]
            key = s,t,w
            assert key not in out
            out.add(key)
            proof = [rows] if name=='ROWS' else rows
            group = Edge(s,t,w,*proof)
            for z in vectors(group.arity):
                record('two endpoints',group.eval(z))
    assert all(('P',a,0) in out for a in GATES)
    return out


def confirm_pairs():
    # Build the table from certificates, without importing any earlier menu.
    pairs = [''.join(t for t in ALL if not is_excluded(s,t,1)) for s in ALL]
    assert pairs==['PBM','PBMND','RATDI','RATUMNDI','D','D',
                   'RATDI','AMD','PBAUMND','BAMND','BRAXOTUMNDI','RATDI']
    assert set(choices('X'))=={('B',0),('T',0),('U',0),('D',1)}
    assert set(choices('O'))=={('T',0),('D',1)}
    print('directed exclusions',len(REMOVED),'reciprocal partners',pairs)


def decode(seq):
    return tuple((ALL[i] if i>=0 else '?',w) for i,w in seq)


def ordered(seq):
    return tuple(sorted(seq,key=lambda t:(ALL.index(t[0]),t[1])))


class Star:
    # Two outgoing edges with extra input positions allocated separately.
    # Shared physical positions need not be identified: each row uses only
    # a single edge or just the central star.
    def __init__(self,s,conf,rows,cap):
        self.gate = GATES[s][1]
        assert len(conf)==2 and len(rows)==6
        self.rows,self.cond,self.cap = rows[0],rows[3],cap
        assert cap in (0,1,99) and (cap<99 or not self.cond)
        self.adj = []
        n = 3
        for j,((t,w),r) in enumerate(zip(conf,ROLES[s])):
            assert not is_excluded(r,t,w)
            edge = Edge(r,t,w,rows[1+j],(),rows[4+j])
            end = n+edge.arity-3
            self.adj.append((edge,(0,1+j,2-j,*range(n,end))))
            n = end
        self.n = n

    def column(self,z):
        x = z[0]
        y = enc(z[1:3])
        f = bit(self.gate,y)
        terms = g = 0
        for j,(edge,ix) in enumerate(self.adj):
            local = tuple(z[k] for k in ix)
            assert f==edge.value(0,local)
            g += edge.value(1,local)<<j
            terms += edge.eval(local)
        terms += row_sum(self.rows,lambda h:center(2,self.gate,x,y,g,tuple(h)))
        return terms,(x^f)+(y^g).bit_count()

    def check(self):
        for rest in vectors(self.n-1):
            (a,c),(b,d) = [self.column((i,)+rest) for i in range(2)]
            delta = d-c
            for (tag,neg,key),v in self.cond:
                assert tag==-1 and v>0 and neg in (0,1)
                if enc(rest)==key:
                    sign = 1-2*neg
                    a += v*odds_bound(sign,delta-self.cap,delta+self.cap)
                    b += v*D*sign
            record('two neighbors',a)
            record('two neighbors',b)


def unique_user(s,t,d,rows):
    # t is the bit with one unilateral user s. In the xor case, its
    # first d neighbors also use it reciprocally as a positive fallback.
    assert (d==0 or t=='X' and d==1) and len(rows)==3
    edge = Edge(s,t,0,*rows)

    def extra(code,v,z):
        tag,key,sign = code
        assert tag==-6 and sign in (-1,1)
        if key!=enc(z[:1]+z[2:]):
            return 0
        if z[1]:
            return sign*D
        z1 = z[:1]+(1,)+z[2:]
        delta = 1-2*v[1]+(z[0]^edge.value(0,z1))-(z[0]^v[0])
        # Each extra positive fallback contributes 0 or 1-2*truth.
        lo = delta-sum(z[-2:][:d])
        return odds_bound(sign,lo,lo+d)

    for z in vectors(edge.arity):
        record('unique unilateral',edge.eval(z,extra))


def linked_xor(s,rows):
    assert len(rows)==8 and not rows[3]
    X = Star('X',(('D',1),('T',0)),rows[:6],1)
    H = Edge(s,'X',0,rows[6],rows[7])
    for y in vectors(X.n-1):
        (a,e),(b,f) = [X.column((x,)+y) for x in range(2)]
        for extra in vectors(H.arity-3):
            z0,z1 = [(extra[0],x,*extra[1:],*y[:2]) for x in range(2)]
            assert H.value(1,z0)==bit(GATES['X'][1],enc(y[:2]))
            delta = f-e+(z1[0]^H.value(0,z1))-(z0[0]^H.value(0,z0))
            cond('linked xor',a+H.eval(z0),b+H.eval(z1),delta,0)


def cond(label,a,b,delta,radius):
    # (a+t*b)/(1+t) is monotone, so only one endpoint is needed.
    t = mon(1,delta+radius,0) if a<=b else mon(1,delta-radius,0,True)
    record(label,(a*t.denominator+b*t.numerator)//(t.numerator+t.denominator))


def two_neighbors():
    bad = {}
    for module,name in (('xor','CASES'),('ands','DATA')):
        for (i,p,k),rows in witness(module,name):
            s = ALL[i]
            assert s in ('XO' if module=='xor' else 'AB')
            conf = decode(p)
            Star(s,conf,rows,k).check()
            t = s,conf if s=='B' else ordered(conf)
            bad[t] = max(k,bad.get(t,-1))
    for pair in combinations_with_replacement(choices('O'),2):
        assert bad['O',ordered(pair)]==99

    single = set()
    for (i,d),rows in witness('xor','INC'):
        unique_user(ALL[i],'X',d,rows)
        single.add((ALL[i],d))
    for i,d,rows in witness('xor','LINKS'):
        assert d==1
        linked_xor(ALL[i],rows)
        single.add((ALL[i],1))
    senders = {s for s in ALL if s!='O' and not is_excluded(s,'X',0)}
    assert single==set(product(senders,(0,1)))
    for pair in combinations_with_replacement(choices('X'),2):
        count = sum(w for s,w in pair)
        bound = bad['X',ordered(pair)]
        assert bound>=0
        if bound==0 and count<2:
            assert count==0 or ordered(pair)==(('T',0),('D',1))

    # B has ordered inputs. Verify A-R, then A-N, before imposing l=0.
    for a,b in product(choices('B','O'),choices('R','O')):
        k = bad.get(('B',(a,b)),-1)
        if b==('A',1):
            assert k==99
        if k<0:
            assert a[1] and (b[1] or a[0] in 'BM')
    c = [x for x in choices('A','O') if x!=('R',1)]
    for pair in combinations_with_replacement(c,2):
        k = bad.get(('A',ordered(pair)),-1)
        rev = {s for s,w in pair if w}
        if 'N' in rev:
            assert k==99
        if k<0:
            assert 'M' not in rev and rev.intersection('ATD')


def neighbor_tables(conf,rows,two):
    # For U project one edge at a time, onto x and its three inputs.
    # Keep both counterfactual predictions when conditioning on this bit.
    tables = []
    weights = iter(rows[1:])
    for j,(s,w) in enumerate(conf):
        local = {(x,y):{} for x,y in product((0,1),range(8))}
        if s=='?':
            assert not two and w==-1
            tables.append({k:{0:0,1:0} for k in local})
            continue
        p = positions(3,j)
        edge = Edge('UNI'[j],s,w,next(weights),(),next(weights))
        for y in range(8):
            v = tuple(bit(y,i) for i in p)
            for additional in vectors(edge.arity-4):
                z = [(x,*v,*additional) for x in (0,1)]
                preds = [edge.value(1,r) for r in z]
                for x in (0,1):
                    assert edge.value(0,z[x])==bit(78,y)
                    h = tuple(preds) if two else preds[x]
                    box = local[x,y]
                    val = edge.eval(z[x])
                    box[h] = min(val,box.get(h,val))
        tables.append(local)
    assert len(tables)==3 and not list(weights)
    return tables


def negative_selector():
    incoming = set()
    for (i,j),rows in witness('negative','INC'):
        if ALL[j]=='U':
            unique_user(ALL[i],'U',0,rows)
            incoming.add(ALL[i])
    assert all(a in incoming for a in ALL if a!='O' and not is_excluded(a,'U',0))

    def coord(s):
        return [(u,r) for u,r in choices(s,'O')
                if not (r and {s,u} in ({'A','R'},{'A','N'}))]
    full = list(product(*(coord(k) for k in 'UNI')))
    assert len(full)==539
    left = set(full)
    left0 = {c for c in full if any(w for s,w in c)}
    for (i,p,_,*radius),rows in witness('negative','DATA'):
        assert ALL[i]=='U' and len(radius)<=1
        rev = decode(p)
        if radius:
            assert radius[0] in (0,1)
        cases = {c for c in full if all(r=='?' or (r,t)==u for (r,t),u in zip(rev,c))}
        assert cases
        tabs = neighbor_tables(rev,rows,bool(radius))
        for y in range(8):
            def val(x,seq):
                g = enc(t[x] for t in seq) if radius else enc(seq)
                v = row_sum(rows[0],lambda h:center(3,78,x,y,g,tuple(h)))
                cost = sum(T[x,y][k] for T,k in zip(tabs,seq))
                return v+cost,(x^bit(78,y))+(y^g).bit_count()

            if radius:
                assert all(T[0,y] and T[0,y].keys()==T[1,y].keys() for T in tabs)
                for terms in product(*(T[0,y] for T in tabs)):
                    (a,c),(b,d) = val(0,terms),val(1,terms)
                    cond('U conditional',a,b,d-c,radius[0])
            else:
                for x in (0,1):
                    assert all(T[x,y] for T in tabs)
                    for terms in product(*(T[x,y] for T in tabs)):
                        record('U projection',val(x,terms)[0])
        if not radius:
            left -= cases
        left0 -= cases
    assert len(left)==191 and len(left0)==26
    for a,b,c in left:
        assert a!=('A',1) and c!=('A',1)
    for a,b,c in left0:
        s,t,u = (r if w else '-' for r,w in (a,b,c))
        assert (s=='D' and (t in 'BM' or (t=='D' and u in 'RTI'))
                or s=='-' and t in 'BM' and u=='I')
        assert a[1]+b[1]+c[1]>=2
    print('U cases / remaining / remaining without a unilateral user',
          len(full),len(left),len(left0))


def low_degree():
    # Only the pair of positions of indegree one is needed.
    hits = set()
    for (idx,_,_,limits),(rows,) in witness('low_degree','DATA'):
        if sorted(i for i in limits if i)!=[1,1]:
            continue
        s = ALL[idx]
        d,m = GATES[s]
        assert len(limits)==d
        hits.add((s,tuple(i for i in range(d) if limits[i])))
        for x,y,g in product((0,1),range(1<<d),range(1<<d)):
            def rule(h):
                if h[0]!=-7:
                    return center(d,m,x,y,g,tuple(h))
                _,j,k,w,a,sign = h
                assert sign in (1,-1) and limits[j]==1
                if (k,w,a)!=(x,y & ~(1<<j),g):
                    return 0
                v = bit(g,j)
                delta = 1-2*v+(x^bit(m,w+(1<<j)))-(x^bit(m,w))
                return sign*D if bit(y,j) else odds_bound(sign,delta,delta)

            record('two low inputs',row_sum(rows,rule))
    assert hits=={(s,ch) for s in 'BAXTU'
                  for ch in combinations(range(GATES[s][0]),2)}


def chain(ms,ports,state,upper):
    # Test the chain of four B gates and its shorter replacements.
    # These witnesses use only a subset of the possible port actions.
    assert len(ms) in (0,2,4) and len(ports)==2
    assert all(m in trees(2) for m in ms)
    total = Q(0)
    a,b,*f = state
    for x in vectors(len(ms)):
        labels = (a,*x,b)
        err = sum(t^bit(m,labels[k]+2*labels[k+2]) for k,(m,t) in enumerate(zip(ms,x)))
        n,c = sum(x),-len(ms)
        for k,act in enumerate(ports):
            v,other = (a,b) if k==0 else (b,a)
            if act[0]=='d':
                assert tuple(act)==('d',0)
                if v:
                    break
                c += 1
                continue
            if act[0]=='b':
                _,t,zero,flip = act
                assert t in (0,1) and zero==0
                arg = other^t
            else:
                tag,t,flip = act
                assert tag=='w'
                near = labels[1] if k==0 else labels[-2]
                arg = {0:near,2:0,3:1,6:1-near}[t]
            assert flip in (0,1)
            n += flip*(1-2*v)
            err += v^bit(f[k],arg)
        else:
            total += mon(n,err,c,upper)
    return total


def b_chains():
    cert = witness('ports','CERT')
    assert {s for s in ALL if not is_excluded('B',s,1)}==set('PBMND')
    for group in ('HH','HL','LL'):
        for state in product((0,1),(0,1),range(4),range(4)):
            old = chain((2,4,2,4),(('w',0,0),)*2,state,True)
            def row(h):
                if h[0]=='op':
                    _,m,ports = h
                    return ((chain(m,ports,state,False)/old-1)*D)//1
                j = h[1]
                assert j in (0,1)
                g = state[2+j]
                if h[0]=='sign':
                    return int(g==1)*D
                assert h==['sgn',j,group[j]]
                return (tick(717)-D*(g==2) if group[j]=='H'
                        else D*(g==2)-tick(283))
            record('B chain '+group,row_sum(cert[group],row))


def small_blocks():
    def local(z,f,hi=True):
        return mon(sum(z),sum(x^y for x,y in zip(z,f)),-len(z),hi)

    for u,w in vectors(2):
        T = sum(local((x,y,u),(y*u,x*w,x*w)) for x,y in vectors(2))
        pi = sum(local((t,u),(u,t),False) for t in (0,1))
        bound = (49540*pi+39860*(u==0)+3364*u*mon(1-2*w,0,0)
                 +7236*(u==w==0)*mon(0,0,1))
        assert 49540+39860+3364+7236==100000
        assert bound>100073*T
    B = sum(local((x,y,p,q),(y*(1-p),x*(1-q),q*(1-x),p*(1-y)))
            for x,y,p,q in vectors(4))
    A = sum(local((y,i,j,x,w),(x*w,x*w,x*w,y*i,y*j)) for y,i,j,x,w in vectors(5))
    assert B<Q('0.993021') and A<Q('0.984406')
    print('PASS open A triple, B4 and A5')


def run():
    global BOUNDS,REMOVED
    gate_orbits()
    BOUNDS = projections()
    REMOVED = edges()
    confirm_pairs()
    two_neighbors()
    negative_selector()
    low_degree()
    b_chains()
    small_blocks()
    print('columns and minimum certified gaps in units 1e-12')
    for name,(n,g) in STATS.items():
        print(name,n,(10**12*g)//(D*S))
    print('PASS independent structural arithmetic')


if __name__=='__main__':
    run()
