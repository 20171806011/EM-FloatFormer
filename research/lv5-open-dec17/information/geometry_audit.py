#!/usr/bin/env python3
"""Standalone checks: finite-field trades and charged-seed robustness."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,product
from fractions import Fraction
from math import ceil,comb,log,log2
from random import Random
import json

def require(x,*why):
    if not x:raise AssertionError(why)

MOD2={2:0b111,4:0b10011,8:0b1000011}
class Field:
    def __init__(self,q):
        self.q=q; self.size=q*q; self.mod=MOD2.get(q)
        if not self.mod:
            self.D=next(i for i in range(2,q) if all(j*j%q!=i for j in range(q)))
        self.H=tuple(x for x in range(self.size) if self.bar(x)==x)
        require(len(self.H)==q)
        n=self.size-1
        div=[p for p in range(2,n+1) if n%p==0 and all(p%d for d in range(2,int(p**.5)+1))]
        self.g=next(x for x in range(2,self.size) if self.pow(x,n)==1 and
                    all(self.pow(x,n//p)!=1 for p in div))
        require(len({self.pow(self.g,t) for t in range(n)})==n)
    def add(self,x,y):
        q=self.q
        return x^y if self.mod else (x%q+y%q)%q+q*((x//q+y//q)%q)
    def sub(self,x,y):
        q=self.q
        return x^y if self.mod else (x%q-y%q)%q+q*((x//q-y//q)%q)
    def times(self,x,y):
        q=self.q
        if self.mod:
            z=0
            while y:
                if y&1:z^=x
                y>>=1;x<<=1
                if x&self.size:x^=self.mod
            return z
        a,b=divmod(x,q)
        c,d=divmod(y,q)
        return (b*d+a*c*self.D)%q+q*((a*d+b*c)%q)
    def pow(self,x,n):
        y=1
        while n:
            if n&1:y=self.times(y,x)
            x=self.times(x,x);n>>=1
        return y
    @lru_cache(None)
    def bar(self,x):
        return self.pow(x,self.q)
    @lru_cache(None)
    def norm(self,x):
        return self.times(x,self.bar(x))
    @lru_cache(None)
    def proj(self,j,x):
        return self.add(x,self.reflect(j,x))
    def reflect(self,j,x):
        a=1 if j==0 else self.pow(self.g,self.size-self.q)
        # g^(1-q) mod q²-1 = g^(q²-q).
        return self.times(a,self.bar(x))
    def lines(self):
        out=[]
        for j in range(self.q+1):
            shift=self.pow(self.g,j)
            direction={self.times(shift,t) for t in self.H}
            unused=set(range(self.size))
            while unused:
                a=min(unused)
                row={self.add(a,t) for t in direction}
                unused-=row
                out.append(tuple(sorted(row)))
        require(len(set(out))==len(out)==self.q*(self.q+1))
        return out
    def circle(self):
        out=[]
        for c in self.H:
            if not c:continue
            unit=tuple(x for x in range(self.size) if self.norm(x)==c)
            require(len(unit)==self.q+1)
            for a in range(self.size):
                out.append((a,c,tuple(sorted(self.add(a,u) for u in unit))))
        return out

def rank_cols(a):
    z={}
    for v in a:
        while v:
            h=v.bit_length()
            if h not in z:
                z[h]=v;break
            v^=z[h]
    return len(z)

def reference_identifiable(cols,idx):
    rank=rank_cols(cols)
    return rank>rank_cols(cols[:idx]+cols[idx+1:])

def ev(bits,places):
    return sum(bits>>u&1 for u in places)&1

def stripe_pack(f):
    a=[defaultdict(list),defaultdict(list)]
    for x in range(f.size):
        for j in range(2):a[j][f.proj(j,x)].append(x)
    require(all(len(d)==f.q and all(len(v)==f.q for v in d.values()) for d in a))
    lookup=[{k:i for i,k in enumerate(sorted(d))} for d in a]
    def col(x):
        b=1<<lookup[0][f.proj(0,x)]
        u=lookup[1][f.proj(1,x)]
        if u<f.q-1:b|=1<<(f.q+u)
        return b
    cols=[col(x) for x in range(f.size)]+[1<<(2*f.q-1)]
    return a,cols

def affine_case(f,lines,stripes,cols):
    pairs=Counter(e for F in lines for e in combinations(F,2))
    require(len(pairs)==comb(f.size,2) and set(pairs.values())=={1})
    degree=Counter(u for F in lines for u in F)
    require(set(degree.values())=={f.q+1})
    rng=Random(20000+f.q);queries=0
    for F in lines:
        require(rank_cols([cols[u] for u in F])==f.q)
        j=next(j for j in (0,1) if len({f.proj(j,u) for u in F})==f.q)
        F=set(F)
        for x in [0,(1<<f.size)-1,rng.getrandbits(f.size)]:
            for u in F:
                stripes_u=stripes[j][f.proj(j,u)]
                helpers=[v for v in stripes_u if v!=u]
                require(len(helpers)==f.q-1 and not set(helpers)&F)
                require(ev(x,stripes_u)^ev(x,helpers)==x>>u&1)
                queries+=1
    mass1=Fraction(f.q+1,len(lines))
    mass2=Fraction(1,len(lines))
    require(mass1==Fraction(f.q,f.size) and mass2==Fraction(f.q*(f.q-1),f.size*(f.size-1)))
    return {"lines":len(lines),"pair_checks":len(pairs),"recovery_checks":queries,
            "singleton_mass":str(mass1),"pair_mass":str(mass2),
            "stored_bits_upper":2*f.q-1,"side_bits_per_lost_target":f.q-1}

def erased_path(f,F):
    by=defaultdict(list)
    for u in F:
        for j in range(2):by[j,f.proj(j,u)].append(u)
    require(set(map(len,by.values()))<={1,2})
    leaf=next(v for v,m in by.items() if len(m)==1)
    chain=[(leaf,by[leaf][0])]; seen={chain[0][1]}
    while len(chain)<len(F):
        j,p=chain[-1][0]
        last=chain[-1][1]
        other=1-j,f.proj(1-j,last)
        remaining=set(by[other])-seen
        require(len(remaining)==1,f.q,F,chain,by)
        u=remaining.pop()
        seen.add(u);chain.append((other,u))
    j,p=chain[-1][0]
    other=1-j,f.proj(1-j,chain[-1][1])
    require(len(by[other])==1)
    rev=[]
    for (j,_),u in chain[::-1]:
        refl=1-j
        rev.append(((refl,f.proj(refl,u)),u))
    return chain,rev

def invert_case(f,lines,stripes,cols):
    k=f.size+1;d=f.q+1
    circ=f.circle()
    family=[tuple((*F,f.size)) for F in lines]+[s[2] for s in circ]
    require(len(set(family))==len(family)==f.q*(f.size+1))
    require(all(len(F)==d for F in family))
    masses=[];triples=None
    for t in [1,2,3] if f.q<=8 else [1,2]:
        cnt=Counter(e for F in family for e in combinations(F,t))
        require(len(cnt)==comb(k,t),f.q,t,len(cnt),comb(k,t))
        v,=set(cnt.values())
        mass=Fraction(v,len(family))
        require(mass==Fraction(comb(d,t),comb(k,t)),f.q,t,mass)
        masses.append(str(mass))
        if t==3:triples=len(cnt)
    for F in family:require(rank_cols([cols[u] for u in F])==d,f.q,F)
    checked_rotation=set();paths=0;reads=0
    rng=Random(30000+f.q)
    for a,c,F in circ:
        fixed=[]
        for j in range(2):
            G={u:f.add(a,f.reflect(j,f.sub(u,a))) for u in F}
            require(set(G.values())==set(F) and all(G[G[u]]==u for u in F))
            require(all(f.proj(j,u)==f.proj(j,v) for u,v in G.items()))
            fixed.append(sum(u==v for u,v in G.items()))
        require(sorted(fixed)==([1,1] if f.mod else [0,2]),f.q,a,c,fixed)
        if c not in checked_rotation:
            checked_rotation.add(c)
            start=u=F[0];reach=set()
            while u not in reach:
                reach.add(u)
                u=f.add(a,f.reflect(1,f.reflect(0,f.sub(u,a))))
            require(u==start and reach==set(F))
        chain,rev=erased_path(f,F)
        x=rng.getrandbits(k)
        for idx,(_,u) in enumerate(chain):
            seq=chain[:idx+1] if idx+1<=d-idx else rev[:d-idx]
            guess=0;cost=0;Fz=set(F)
            for (j,key),v in seq:
                stripe=stripes[j][key]
                live=[w for w in stripe if w not in Fz]
                cost+=len(live)
                guess^=ev(x,stripe)^ev(x,live)
                require(guess==x>>v&1,f.q,F,seq)
            require(seq[-1][1]==u and cost<=(f.q-1)*ceil(d/2),cost)
            paths+=1;reads=max(cost,reads)
    if f.q in (3,5):
        tuples={tuple(f.proj(j,x) for j in range(2)):x for x in range(f.size)}
        A=sorted(stripes[0])[:2];B=sorted(stripes[1])[:2]
        u=[tuples[ij] for ij in product(A,B)]
        w=u+[x for x in range(k) if x not in u][:d-4]
        require(rank_cols([cols[x] for x in w])<d and tuple(sorted(w)) not in family)
    if f.q==2:
        require(len(family)==comb(k,d) and len(lines)==comb(f.size,f.q))
        # Affine all pairs: d=2, k=4, sphere size 5 => 3 bits.
        # Inversive all triples: d=3, k=5, sphere size 6 => 3 bits,
        # but each binary length-5 distance-4 fibre has size at most 2:
        # at zero every other member has weight >=4 and two distinct such
        # members have mutual distance at most 2. Opposite pairs attain 2.
        check2=[x for x in range(32) if x.bit_count()>=4]
        require(all((x^y).bit_count()<=2 for x,y in combinations(check2,2)))
    return {"circles":len(family),"norm_circles":len(circ),
            "triple_checks_enumerated":triples,"subset_masses_exact":masses,
            "full_rank_checks":len(family),"norm_path_predictions":paths,
            "maximum_observed_probe_cost":reads,"stored_bits_upper":2*f.q}
def global_roster():
    k,d,t,J=16,4,9,256
    rng=Random(2026121703)
    H=[tuple(rng.getrandbits(t) for _ in range(k)) for _ in range(J)]
    wrong=0
    for F in combinations(range(k),d):
        n=sum(rank_cols([a[i] for i in F])<d for a in H)
        require(n*8<=J,F,n)
        wrong=max(n,wrong)
    return {"checked_worlds":comb(k,d),"matrix_roster_size":J,"worst_failed_matrices":wrong,
            "charged_seed_bits":J.bit_length()-1,"syndrome_bits":t}
def local_roster():
    rng=Random(2026121704);rngtest=Random(2026121705)
    k,d,t,J=121,11,6,128
    ro=[]
    for ix in range(J):
        p=list(range(k));rng.shuffle(p)
        group={u:l for l,u in enumerate(p)}
        cols=tuple(rng.getrandbits(t) for _ in range(k))
        ro.append((group,cols))
    mx=0
    for _ in range(512):
        F=tuple(sorted(rngtest.sample(range(k),d)))
        misses={u:0 for u in F}
        for g,H in ro:
            z=defaultdict(list)
            for u in F:z[g[u]//11].append(u)
            for row in z.values():
                a=[H[u] for u in row]
                for ix,u in enumerate(row):
                    ok=reference_identifiable(a,ix)
                    if not ok:misses[u]+=1
        mx=max(mx,max(misses.values()))
    # Independent exhaustive linear-solution criterion, including target
    # column zero and repeated signatures.
    checks=0
    for L in range(1,5):
        for a in product(range(4),repeat=L):
            for i in range(L):
                possible=set()
                for x in range(1<<L):
                    z=0
                    for j,v in enumerate(a):
                        if x>>j&1:z^=v
                    if z==0:possible.add(x>>i&1)
                require((possible=={0})==reference_identifiable(list(a),i))
                checks+=1
    return {"test_supports":512,"targets_per_support":d,"layouts":J,
            "worst_unidentified_layouts":mx,
            "predeclared_lt_1_over_8_passed":mx*8<J,
            "criterion_crosschecks":checks,"charged_seed_bits":7,
            "short_syndrome_bits":t*11,"max_side_reads_claim":10}
def epsilon_panel():
    out=[]
    for q in (7,31,127):
        k=q*q;d=q;L=sum(comb(k,j) for j in range(d//2+1))
        G=sum(comb(k,j) for j in range(d+1))
        for e in sorted({4,q//2,q,2*q,q*ceil(log2(q))}):
            if e<4:continue
            eta=2.0**-e; RN=1+eta*log2(eta)+(1-eta)*log2(1-eta)
            Delta=1-2*eta
            tv=log2(log2(L))-log2(log2(2.718281828*(2+1/Delta)))
            lower=max(d*RN,min(log2(L),e-1),tv)
            p_roster=ceil(2*e+log2(2*(log(comb(k,d))+1)))
            upper=min((G-1).bit_length(),d+e+1+p_roster)
            require(lower<=upper and upper<=k)
            out.append({"q":q,"neg_log2_eps":e,"log2_Hamming_ball_exact_count_rounded":round(log2(L),8),
                        "lower_bits_analytic":ceil(lower-1e-12),"upper_bits_analytic":upper})
    return out

if __name__=="__main__":
    a={}
    for q in [2,3,4,5,7,8,11]:
        f=Field(q);line=f.lines();stripe,cols=stripe_pack(f)
        a[q]={"affine":affine_case(f,line,stripe,cols),
              "inversive":invert_case(f,line,stripe,cols)}
    print(json.dumps({"geometry":a,"global_roster":global_roster(),
                      "local_roster":local_roster(),"epsilon_panel":epsilon_panel()},indent=2,sort_keys=True))

