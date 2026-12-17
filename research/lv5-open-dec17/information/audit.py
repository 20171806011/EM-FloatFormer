#!/usr/bin/env python3
"""Independent finite checks for the early-pilot / late-repair memory law.

Python 3.10+, standard library. Counts and controller errors are integer/rational.
Floating certificates check formulas, not the truth of the asymptotic proof.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations
import json
from math import ceil, factorial, fsum, log, log1p, log2
from random import Random

def check(cond, *desc):
    if not cond:
        raise AssertionError(desc)

def bit(x,i):
    return (x >> i) & 1

def groups(n,k,r,exclude=None):
    # Time-major stream, each group has distinct tracks, short final group allowed.
    slots = [u for u in range(n*k) if u%k != exclude]
    w = min(r+1, k-(exclude is not None))
    g = [slots[t:t+w] for t in range(0,len(slots),w)]
    check(all(len({i%k for i in a}) == len(a) for a in g))
    return g

def par(x,a):
    return sum(bit(x,i) for i in a) % 2

def exact_repair(n,k,r):
    group = groups(n,k,r)
    for x in range(1 << (n*k)):
        msg = [par(x,a) for a in group]
        for a,y in zip(group,msg):
            for u in a:
                reads = [v for v in a if u!=v]
                check(len(reads)<=r and all(v%k != u%k for v in reads))
                check((y ^ par(x,reads))==bit(x,u))
    return len(group)

def cell_test(k,r,predicted_max):
    # n=1. Enumerate all agreeing sets for depth-r (adaptive) read trees of
    # each erased bit, including constants. Any valid large cell has a valid
    # subset of size predicted_max+1. XOR translations let one assume 0 is in it.
    N = 1<<k; universe = (1<<N)-1
    vars_ = [sum(bit(x,j)<<x for x in range(N)) for j in range(k)]
    ok = []
    for j in range(k):
        functions = {0,universe}
        for _ in range(r):
            functions = {(f & ~q)|(g & q) for i,q in enumerate(vars_) if i!=j
                         for f in functions for g in functions}
        agrees = [universe ^ (f^vars_[j]) for f in sorted(functions)]
        ok.append([a for a in agrees if a&1])
    # For each word x, precompute set of admissible trees agreeing on it.
    accepts = [[sum(bit(a,x)<<m for m,a in enumerate(tab)) for x in range(N)]
               for tab in ok]
    def fits(j,tail):
        acc = accepts[j][0]
        for x in tail:
            acc &= accepts[j][x]
            if not acc:
                return False
        return True
    inspected=0
    for a in ok[0]:
        words = [x for x in range(1,N) if bit(a,x)]
        for tail in combinations(words,predicted_max):
            inspected+=1
            check(not all(fits(j,tail) for j in range(1,k)),k,r,tail)
    g = groups(1,k,r)
    cell = [x for x in range(N) if not any(par(x,a) for a in g)]
    check(len(cell)==predicted_max and all(fits(j,cell) for j in range(k)))
    return {"k":k,"r":r,"tree_functions_accepting_zero":len(ok[0]),
            "larger_subset_candidates_including_repeats":inspected,"max_cell":len(cell)}

def replay_tests():
    k=6; r=2; V=tuple(range(k)); U=set(V)
    # Message depends on data. Read tree may repeat an address; early termination
    # and the second address depend on the first observed value.
    def ask(j,m,c,get):
        u=(j+1+c)%k
        a=get(u)
        if not a:
            return get(u) ^ m if c else m
        return get((j+3+m)%k) ^ a ^ c
    def simulated(j,m,c,known,residual,order_prefix):
        # Known values from preceding layers are free; the rest come only
        # from earlier positions of the residual random ordering.
        touched=set()
        def probe(u):
            check(u!=j)
            if u in known:
                return known[u]
            touched.add(u)
            return order_prefix[u]  # KeyError on the first unavailable address
        try:
            val = ask(j,m,c,probe)
            for u in sorted(residual-{j}-touched):
                if len(touched) == min(r,len(residual)-1):
                    break
                probe(u)
            return val
        except KeyError:
            return None
    def inspect(x,m,c,known,orderings):
        residual=U-set(known)
        expected=factorial(len(residual))//(1+min(r,len(residual)-1))
        good={j:0 for j in residual}
        errs={j:0 for j in residual}
        truth={j:ask(j,m,c,lambda i:bit(x,i)) for j in residual}
        for perm in orderings:
            prior={}
            for j in perm:
                out=simulated(j,m,c,known,residual,prior)
                if out is not None:
                    check(out==truth[j])
                    good[j]+=1
                    errs[j]+=out!=bit(x,j)
                prior[j]=bit(x,j)
        for j in residual:
            check(good[j]==expected and errs[j]==expected*(truth[j]!=bit(x,j)))
        return len(residual)*len(orderings)
    perms=list(permutations(V))
    trials=residual_trials=0
    for x in range(1<<k):
        m=par(x,[1,3,5])
        for c in [0,1]:
            trials+=inspect(x,m,c,{},perms)
            def reveal(take):
                known={}
                def probe(u):
                    if u not in known:
                        known[u]=take(u)
                    return known[u]
                pred=ask(0,m,c,probe)
                for u in sorted(U-{0}-set(known)):
                    if len(known)==r: break
                    probe(u)
                check(0 not in known and len(known)==r)
                known[0]=take(0)
                return known,pred
            known,pred=reveal(lambda u:bit(x,u))
            vals=iter(known.values())
            recovered,guess=reveal(lambda u:next(vals))
            check(list(known.items())==list(recovered.items()) and pred==guess)
            rest=U-set(known)
            residual_trials+=inspect(x,m,c,known,list(permutations(rest)))
    # In one branch the unpadded actual query set is a singleton, not a pair.
    prob_unpadded=Fraction(sum(p.index(1)<p.index(0) for p in perms),len(perms))
    check(prob_unpadded==Fraction(1,2)!=Fraction(1,3))
    return {"ordinary_replay_checks":trials,"post_extraction_checks":residual_trials,
            "padded_probability":"1/3","negative_control_without_padding":str(prob_unpadded)}

# Hamming(7,4) covering, indexed by the four nonsyndrome positions of each
# nearest codeword. The same private 3-bit mask index is stored across blocks.
def syn(x):
    s=0
    for u in range(7):
        if bit(x,u):
            s ^= u+1
    return s
def flip(s):
    return (1<<(s-1)) if s else 0
def cover_enc(x,seed):
    y=x^flip(seed)
    z=y^flip(syn(y))
    check(syn(z)==0)
    return sum(bit(z,i)<<j for j,i in enumerate((2,4,5,6)))
def cover_dec(j,seed):
    y=sum(bit(j,t)<<i for t,i in enumerate((2,4,5,6)))
    z=y^sum(bit(syn(y),t)<<i for t,i in enumerate((0,1,3)))
    check(syn(z)==0)
    return z^flip(seed)
def seal(x,z,seed):
    n=k=7
    gt=groups(n,k,2,z)
    row=sum(bit(x,t*k+z)<<t for t in range(n))
    v=sum(par(x,g)<<m for m,g in enumerate(gt))
    return z | (row<<3) | (seed<<10) | (cover_enc(v&127,seed)<<13) | (cover_enc(v>>7,seed)<<17)
def recover(msg,i,j,failed,get):
    n=k=7
    u=i*k+j
    if j!=failed:
        return get(u)
    track=msg&7
    if track==j:
        return bit(msg,3+i)
    seed=(msg>>10)&7
    for m,g in enumerate(groups(n,k,2,track)):
        if u in g:
            word=(msg>>(13+4*(m//7)))&15
            val=bit(cover_dec(word,seed),m%7)
            for v in g:
                if v!=u:
                    val ^= get(v)
            return val
    raise AssertionError("bad target")
def witness():
    for v in range(128):
        recon=[cover_dec(cover_enc(v,s),s) for s in range(8)]
        for i in range(7):
            check(sum(bit(v^t,i) for t in recon)==1,v,i)
    # Incorrectly fixing the dither can force a given bit to be wrong.
    check(bit(cover_dec(cover_enc(1,0),0)^1,0)==1)
    rng=Random(20261217)
    n=k=7;p=Fraction(1,2)
    tested=0
    for x in [0,(1<<49)-1,1<<48]+[rng.getrandbits(49) for _ in range(6)]:
        messages=[[seal(x,z,s) for s in range(8)] for z in range(k)]
        check(all(m<1<<21 for row in messages for m in row))
        for j in range(k):
            for i in range(n):
                err=0
                for z in range(k):
                    failures=0
                    for msg in messages[z]:
                        reads=[]
                        def get(v):
                            check(0<=v<n*k and v%k!=j)
                            reads.append(v)
                            return bit(x,v)
                        failures+=recover(msg,i,j,j,get)!=bit(x,i*k+j)
                        check(len(reads)==(0 if z==j else 2) and len(reads)==len(set(reads)))
                        tested+=1
                    check(failures==int(z!=j))
                    err += (1-p if z==j else p/(k-1))*Fraction(failures,8)
                check(err==Fraction(1,16))
    return {"bits":21,"failure_track_error":"1/16","exhaustive_block_inputs":128,
            "exhaustive_seeds":8,"controller_recoveries":tested,
            "fixed_dither_worst_position_error":1}
def pilot_only():
    n=3; k=7; out={}
    for p in (Fraction(1,4),Fraction(3,8)):
        for theta in range(k):
            for i in range(n):
                for target in [0,1]:
                    err=0
                    for z in range(k):
                        mass=1-p if z==theta else p/(k-1)
                        errs=sum((target if z==theta else coin)!=target for coin in (0,1))
                        err+=mass*Fraction(errs,2)
                    check(err==p/2)
        out[str(p)]=str(err)
    return out

def rate(d):
    if d<=0: return 1.
    if d>=.5: return 0.
    # Log1p avoids catastrophic loss near 1/2.
    a=1-2*d
    if a>=1:return 1.
    return ((1+a)*log1p(a)+(1-a)*log1p(-a))/(2*log(2))
def logistic(b):
    u=2.**(-b)
    return u/(1+u)
def pair(A,B,K,eps):
    # min R(u) + K R(v), A u + B v <= eps.
    if eps>=(A+B)/2:return 0.,.5,.5
    hi=1.
    def dv(t):
        return logistic(A*t),logistic(B*t/K)
    def f(t):
        u,v=dv(t); return A*u+B*v
    while f(hi)>eps:hi*=2
    lo=0.
    for _ in range(120):
        mid=(hi+lo)/2
        if f(mid)>eps:lo=mid
        else:hi=mid
    u,v=dv(hi)
    return rate(u)+K*rate(v),u,v
def crossovers():
    eps=.125
    rows=[]
    for r in (0,1,7):
        for K in (256,4096,65536,1048576):
            s=r+1; L=K*s
            for c in (-.25,0.,.25,1.):
                p=2*eps+c/K**.5
                low,_,_=pair(1-p,p*(L-r)/L,(L-r)/s,eps)
                high,u,v=pair(1-p,p,K,eps)
                check(low<=high+1e-8)
                check((1-p)*u+p*v<=eps+1e-12)
                limit=1+max(c,0)**2/(8*eps**2*log(2))
                if K==1048576:
                    check(max(abs(low-limit),abs(high-limit))<.18,r,K,c,low,high,limit)
                if r==0:check(abs(low-high)<1e-10)
                rows.append({"r":r,"K":K,"c":c,"lower":round(low,9),
                             "upper":round(high,9),"limit":round(limit,9)})
    # A different numerical route: golden-section in u, eliminating v.
    for K,p in [(256,.249),(4096,.26)]:
        best,u,v=pair(1-p,p,K,eps)
        def obj(t):
            return rate(t)+K*rate((eps-(1-p)*t)/p)
        a,b=0.,min(.5,eps/(1-p)); g=(5**.5-1)/2
        for _ in range(100):
            x1,x2=b-(b-a)*g,a+(b-a)*g
            if obj(x1)>obj(x2):a=x1
            else:b=x2
        check(abs(best-min(obj(0),obj((a+b)/2)))<1e-8)
    return rows
if __name__=="__main__":
    res={"cells":[cell_test(4,1,4),cell_test(5,2,8)],
         "exact_repair_bits":{"n2_k3_r1":exact_repair(2,3,1),
                              "n1_k2_r1":exact_repair(1,2,1),
                              "n1_k2_r0":exact_repair(1,2,0)},
         "replay":replay_tests(),"pilot_only":pilot_only(),"witness":witness(),
         "crossover_panel":crossovers()}
    check(list(res["exact_repair_bits"].values())==[3,1,2])
    print(json.dumps(res,indent=2,sort_keys=True))

