#!/usr/bin/env python3
"""Exact one-bit gate bank enumeration and nonlinear-readout controls."""
from itertools import combinations,product
from math import prod
from random import Random
from fractions import Fraction as F


def rank(rows):
    rows=[list(map(F,row)) for row in rows]
    if not rows:return 0
    n=len(rows[0])
    pivotRow=0
    for col in range(n):
        i=next((j for j in range(pivotRow,len(rows)) if rows[j][col]),None)
        if i is None:continue
        rows[i],rows[pivotRow]=rows[pivotRow],rows[i]
        d=rows[pivotRow][col]
        for j in range(pivotRow+1,len(rows)):
            v=rows[j][col]/d
            if v:rows[j]=[a-v*b for a,b in zip(rows[j],rows[pivotRow])]
        pivotRow+=1
        if pivotRow==len(rows):break
    return pivotRow


def targets_init(a,b,c,d):
    return a*c-b*d,a*d+b*c,a*c+b*d,b*c-a*d


def targets_two(u,v,w):
    return u*(1-v*w),u*(w+v),u*(1+v*w),u*(v-w)


def targets_one(u,t,w):
    return u-t*w,u*w+t,u+t*w,t-u*w


def exact_degree(bank,target):
    k=len(bank)
    base=tuple(range(k))
    W=tuple(zip(*bank))
    for d in range(k+1):
        monoms=tuple(S for i in range(d+1) for S in combinations(base,i))
        Fmap=[tuple(prod(z[i] for i in S) for S in monoms) for z in W]
        aug=[a+b for a,b in zip(Fmap,target)]
        if rank(Fmap)==rank(aug):
            return d
    raise AssertionError("a self-contained bit transcript must realize all outputs at full degree")


def one_mode_atlas():
    sign=(-1,1)
    left=tuple(product(sign,repeat=2))
    inputs=tuple(product(sign,repeat=4))
    target=tuple(targets_init(*p) for p in inputs)
    where={x:i for i,x in enumerate(inputs)}
    both=tuple(where[-a,-b,-c,-d] for a,b,c,d in inputs)
    xonly=tuple(where[-a,-b,c,d] for a,b,c,d in inputs)
    yon=tuple(where[a,b,-c,-d] for a,b,c,d in inputs)
    normal=tuple((1,*k) for k in product(sign,repeat=3))
    all_gates=[tuple(f[i]*g[j] for i,j in product(range(4),repeat=2))
               for f,g in product(normal,normal)]
    assert len(set(all_gates))==64
    assert len(set(target))==8
    valid=0
    tally={}
    tests=0
    for bank in combinations(all_gates,3):
        table={}
        reverse={}
        for k,code in enumerate(zip(*bank)):
            y=target[k]
            known=table.setdefault(code,y)
            if known!=y:
                break
            reverse[y]=code
        else:
            assert len(table)==len(reverse)==8
            active=0
            for gate in bank:
                assert all(gate[k]==gate[both[k]] for k in range(16))
                ratios={gate[k]*gate[xonly[k]] for k in range(16)}
                assert len(ratios)==1
                assert ratios=={gate[k]*gate[yon[k]] for k in range(16)}
                active+=int(ratios=={-1})
            d=exact_degree(bank,target)
            assert d==(2 if active==2 else 3)
            tally[active]=tally.get(active,0)+1
            valid+=1
        tests+=1
    assert valid==28 and tally=={1:12,2:12,3:4}
    print(f"one mode: {tests} three-slot gate banks, {valid} exact; phases 1/2/3 counts 12/12/4; minimum degrees 3/2/3")


def single_family_fiber_cost():
    sign=(-1,1)
    # In order of binary turn about 1+i.
    X=((1,1),(-1,1),(-1,-1),(1,-1))
    state=tuple(product(range(4),repeat=2))
    fs=tuple((1,*r) for r in product(sign,repeat=3))
    gates=tuple(tuple(f[i]*g[j] for i,j in state) for f,g in product(fs,fs))
    for kind in (1,-1):
        want=tuple((i+kind*j)%4 for i,j in state)
        valid=[]
        for width in (2,3):
            passing=0
            for bank in combinations(gates,width):
                decoded={}
                fibers={s:set() for s in range(4)}
                for code,s in zip(zip(*bank),want):
                    old=decoded.setdefault(code,s)
                    if old!=s:
                        break
                    fibers[s].add(code)
                else:
                    assert all(len(words)>=2 for words in fibers.values())
                    pair_table={}
                    for code,(i,j) in zip(zip(*bank),state):
                        full=targets_init(*X[i],*X[j])
                        assert pair_table.setdefault(code,full)==full
                    passing+=1
            valid.append(passing)
        assert valid[0]==0 and valid[1]>0
        print(f"one fixed product type kind={kind}: 2016 two-slot banks impossible, {valid[1]} three-slot banks exact")
    constraints=0
    for x,y,z,w in product(range(4),repeat=4):
        if (x+y)%4==(z+w)%4 and (x+w)%4==(z+y)%4:
            assert (x-z)%2==0
            constraints+=1
    assert constraints==32
    print("all 256 crossed phase quadruples: 32 joint-equality cases preserve the left parity")


def independent_width_codes():
    count=0
    for m in range(1,5):
        targets=set()
        by_single=({}, {})
        for row in product((-1,1),repeat=3*m):
            s=[]
            for i in range(m):
                u,v,w=row[3*i:3*i+3]
                base=targets_init(1,v,u,u*w)
                assert targets_two(u,v,w)==base
                assert targets_one(u,u*v,w)==base
                s.extend(base)
            targets.add(tuple(s))
            for family in (0,1):
                val=tuple(t for i in range(m) for t in s[4*i+2*family:4*i+2*family+2])
                by_single[family][val]=by_single[family].get(val,0)+1
            count+=1
        assert len(targets)==8**m
        assert all(len(t)==4**m and set(t.values())=={2**m} for t in by_single)
    print(f"{count} exact quotient triples across 1–4 modes; both budget-matched nonlinear reconstructions")


def signed_rows_rank():
    rng=Random(39871)
    tests=0
    for m in (1,2,3,4,6):
        base=(0,)*m
        configs=[base]+[tuple(k if i==j else 0 for j in range(m))
                       for i in range(m) for k in range(1,4)]
        for _ in range(20):
            weights=[[rng.choice((-1,1)) for i in range(m)] for row in configs]
            table=[tuple(weight[i] if v==cfg[i] else 0 
                         for i in range(m) for v in range(4))
                   for cfg,weight in zip(configs,weights)]
            assert rank(table)==1+3*m
            tests+=1
    print(f"{tests} arbitrary signed one-hot evaluation matrices: rank exactly 1+3m")


def phase_character_controls():
    rng=Random(52731)
    tests=0
    for m in (2,3,4):
        local=tuple(product((-1,1),repeat=2*m))
        for _ in range(12):
            alpha=[1<<i for i in range(m)]
            for _ in range(2*m):
                i,j=rng.sample(range(m),2)
                alpha[i]^=alpha[j]
            A=[tuple(rng.choice((-1,1)) for _ in local) for i in range(m)]
            P=[tuple(z[j] for z in local) for j in range(2*m)]
            masks=tuple(alpha)+tuple([0]*(2*m))
            gates=A+P
            monoms=tuple((i,) for i in range(3*m))+tuple(combinations(range(3*m),2))
            capable=[]
            for i in range(m):
                pars=[S for S in monoms if (masks[S[0]] if len(S)==1 else
                                           masks[S[0]]^masks[S[1]])==1<<i]
                data=[tuple(prod(gates[j][k] for j in S) for S in pars) for k in range(len(local))]
                given=[(1,z[2*i],z[2*i+1],z[2*i]*z[2*i+1]) for z in local]
                aug=[a+b for a,b in zip(data,given)]
                capable.append(rank(data)==rank(aug))
            assert not all(capable)
            tests+=1
    print(f"{tests} exact phase-basis and arbitrary local-sign modulation controls: no shared quadratic decoder")


def real_injection_example():
    N=4
    values={(2**i)*(2**(N*j)) for i,j in product(range(N),repeat=2)}
    assert len(values)==16 and max(values).bit_length()==16
    print("unrestricted one-gate injection uses exact growing precision; 16 raw-pair values already at one mode")


if __name__=="__main__":
    one_mode_atlas()
    single_family_fiber_cost()
    independent_width_codes()
    signed_rows_rank()
    phase_character_controls()
    real_injection_example()

