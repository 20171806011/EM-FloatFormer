"""One packed autonomous controller for nonproduct masked-burst scenarios.

Only state labels and old/fresh interface receipts enter updates. Python's
within-tick scratch/compute is not a claim about a physical circuit.
"""
import json
from random import Random
from functools import cache
from itertools import combinations, product

from frontier import match, read_frontier

D = 128
Q = 1 << D
MOD = Q | 0x87
PACKETS = (3,4,2)
GRAPHS = (
    (((1,2),(),()), ((0,), (1,2), (2,))),
    (((2,3),(0,1),(),()), ((0,), (1,), (2,), (3,))),
    (((1,),()), ((0,), (1,))),
)
TUPLES=((0,1,1),(1,0,1),(1,1,0))
STARTS = (1,2,1)
P = 5
S = 2
B = 4


def degree(a):return a.bit_length()-1


def rem(a,b):
    assert b
    while degree(a)>=degree(b):
        a ^= b << (degree(a)-degree(b))
    return a


def gcd(a,b):
    while b:
        a,b=b,rem(a,b)
    return a


def mul(a,b):
    z=0
    while b:
        if b&1:
            z^=a
        b>>=1
        a<<=1
        if a&Q:
            a^=MOD
    return z


def field_certificate():
    x=2
    u=x
    for i in range(1,D+1):
        u=mul(u,u)
        if i==D//2:
            assert gcd(u^x,MOD)==1
    assert u==x
    return dict(degree=D,low_poly_hex=hex(MOD^Q),recompute_squarings=D,rabin_checked=True)


@cache
def inverse(a):
    assert a
    x,y,f,g=a,MOD,1,0
    while x!=1:
        assert x
        j=degree(x)-degree(y)
        if j<0:
            x,y,f,g=y,x,g,f
            j=-j
        x^=y<<j
        f^=g<<j
    ans=rem(f,MOD)
    assert mul(a,ans)==1
    return ans


def power(x,n):
    o=1
    for _ in range(n):
        o=mul(o,x)
    return o


def gs(xs):
    v=0
    for x in xs:v^=x
    return v


def pack(xs):
    out=0
    for i,t in enumerate(xs):
        assert 0 <= t < Q
        out |= t << (D*i)
    return out


def unpack(x,n):return [(x>>(D*i)) & (Q-1) for i in range(n)]


def solve(M,rhs):
    n=len(rhs)
    rows=[list(row)+[b] for row,b in zip(M,rhs)]
    for j in range(n):
        k=next(i for i in range(j,n) if rows[i][j])
        rows[k],rows[j]=rows[j],rows[k]
        scale=inverse(rows[j][j])
        rows[j]=[mul(scale,x) for x in rows[j]]
        for i in range(n):
            if i!=j and (factor:=rows[i][j]):
                rows[i]=[a^mul(factor,b) for a,b in zip(rows[i],rows[j])]
    return [row[-1] for row in rows]


class Controller:
    def __init__(self):
        self.ncache=tuple(n-k for n,k in zip(PACKETS,STARTS))
        self.matrix=tuple(tuple(tuple(power(i+1,t) for i in range(n)) for t in range(r))
                          for n,r in zip(PACKETS,self.ncache))
        self.plan=tuple(tuple(dict(match(slots)[:k]) for slots in sc)
                        for sc,k in zip(GRAPHS,STARTS))
        self.old_offsets=[]
        ptr=0
        for g,(n,r) in enumerate(zip(PACKETS,self.ncache)):
            for i in range(n):
                self.old_offsets.append((g,ptr,i,r))
            ptr+=r
        assert ptr==P
        self.modes=[("prep",i) for i in range(sum(PACKETS)+1)]
        for g,sc in enumerate(GRAPHS):
            self.modes.append(("wait",g))
            for j,graph in enumerate(sc):
                self.modes.extend(("slot",g,j,t) for t in range(len(graph)+1))
                self.modes.append(("ask",g,j))
        self.modes.append(("done",))
        self.index={t:i for i,t in enumerate(self.modes)}
        self.cb=(len(self.modes)-1).bit_length()
        self.state_upper=1 << (S*(D+self.cb))
        self.payload_mod=Q**S
        assert len(self.modes)*self.payload_mod<=self.state_upper
        assert (P+len(PACKETS)*S)*self.cb < D

    def label(self,kind,pads=()):
        z=self.index[kind]*self.payload_mod+pack(pads)
        assert 0 <= z < self.state_upper
        return z

    def state(self,z):
        code,p=divmod(z,self.payload_mod)
        return self.modes[code],unpack(p,S)

    def prepare(self,K,Z,old_symbol):
        typ,t=self.state(Z)[0]
        assert typ=="prep" and t < len(self.old_offsets)
        g,ptr,i,r=self.old_offsets[t]
        buf=unpack(K,P)
        for j in range(r):
            buf[ptr+j]^=mul(self.matrix[g][j][i],old_symbol)
        return pack(buf), self.label(("prep",t+1))

    def reset(self,Z):
        assert self.state(Z)[0]==("prep",sum(PACKETS))
        return self.label(("wait",0))

    def admit(self,Z,scenario):
        mode,_=self.state(Z)
        typ,g=mode
        assert typ=="wait"
        return self.label(("slot",g,scenario,0))

    def request(self,Z):
        mode,_=self.state(Z)
        tag,g,s,t=mode
        assert tag=="slot" and t<len(GRAPHS[g][s])
        return self.plan[g][s].get(t)

    def accept_pad(self,Z,pad):
        mode,buf=self.state(Z)
        tag,g,s,t=mode
        assert tag=="slot"
        n=sum(j<t for j in self.plan[g][s])
        assert (pad is not None)==(self.request(Z) is not None)
        if pad is not None:
            buf[n]=pad
        return self.label(("slot",g,s,t+1),buf)

    def complete(self,Z,Y):
        mode,buf=self.state(Z)
        tag,g,s,t=mode
        assert tag=="slot" and t==len(GRAPHS[g][s])
        n=len(self.plan[g][s])
        assert n==len(Y)
        for j,y in enumerate(Y): buf[j]^=y
        return self.label(("ask",g,s),buf)

    def answer(self,K,Z,index):
        mode,reads=self.state(Z)
        tag,g,s=mode
        assert tag=="ask" and 0<=index<PACKETS[g]
        observed=dict(zip(self.plan[g][s].values(),reads))
        if index in observed:
            a=observed[index]
        else:
            remaining=[x for x in range(PACKETS[g]) if x not in observed]
            ptr=sum(self.ncache[:g])
            sig=unpack(K,P)[ptr:ptr+self.ncache[g]]
            rows=self.matrix[g]
            rhs=[s^gs(mul(row[i],v) for i,v in observed.items()) for row,s in zip(rows,sig)]
            vals=solve([[row[i] for i in remaining] for row in rows],rhs)
            a=vals[remaining.index(index)]
        return a,self.label(("done",) if g+1==len(PACKETS) else ("wait",g+1))


def all_coordinate_bases(M):
    r,n=len(M),len(M[0])
    count=0
    for cs in combinations(range(n),r):
        MS=[[row[i] for i in cs] for row in M]
        for basis in range(r):
            sol=solve(MS,[int(i==basis) for i in range(r)])
            assert [gs(mul(a,b) for a,b in zip(row,sol)) for row in MS]==[int(i==basis) for i in range(r)]
            count+=1
    return count


def audit():
    field=field_certificate()
    ctl=Controller()
    bases=sum(all_coordinate_bases(a) for a in ctl.matrix)
    Pmin,H=read_frontier(PACKETS,GRAPHS,TUPLES,S,B)
    assert P==Pmin and tuple(H)==STARTS
    assert not any(all(len(match(GRAPHS[g][s]))==H[g] for g,s in enumerate(tt)) for tt in TUPLES)
    rng=Random(4729284)
    replies=burst_runs=read_count=states=0
    for shape in TUPLES:
        for j in range(64):
            X=[[(rng.randrange(Q) if j else (g*32+i+2)**5) for i in range(n)]
               for g,n in enumerate(PACKETS)]
            K=0
            Z=ctl.label(("prep",0))
            for x in X:
                for y in x:
                    K,Z=ctl.prepare(K,Z,y)
                    states+=1
            oldK=K
            Z=ctl.reset(Z)
            bought=0
            for g,scenario in enumerate(shape):
                Z=ctl.admit(Z,scenario)
                masks=[]
                vals=[]
                for _ in GRAPHS[g][scenario]:
                    req=ctl.request(Z)
                    if req is None:
                        Z=ctl.accept_pad(Z,None)
                    else:
                        masks.append(rng.randrange(Q))
                        vals.append(X[g][req])
                        Z=ctl.accept_pad(Z,masks[-1])
                        bought+=1
                    states+=1
                Z=ctl.complete(Z,[r^x for r,x in zip(masks,vals)])
                states+=1
                for q in range(PACKETS[g]):
                    answer,new=ctl.answer(K,Z,q)
                    assert answer==X[g][q]
                    replies+=1
                Z=new  # one actual late response, all choices tested counterfactually
                states+=1
                burst_runs+=1
            assert oldK==K and bought==B and ctl.state(Z)[0]==("done",)
            read_count+=bought
    return dict(field=field,metadata_states=len(ctl.modes),counted_metadata_bits=ctl.cb,
                word_bits=D+ctl.cb,persistent_words=P,scratch_words=S,total_reads=B,
                observations_count=read_count,physical_scenarios=len(TUPLES),
                any_tuple_simultaneously_worst=False,per_batch_Hall=H,
                array_runs=64*len(TUPLES),bursts=burst_runs,late_answers_checked=replies,
                nominal_transition_ticks=states,square_vandermonde_basis_checks=bases,
                mode_state_storage_bits=ctl.state_upper.bit_length()-1)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(json.dumps(audit(),sort_keys=True,indent=2))
