#!/usr/bin/env python3
from itertools import product,combinations
from fractions import Fraction as F
from json import dumps

def cube_valid(q,L,r,result):
    cases=0
    for k in range(r+1):
        for U in combinations(range(L),k):
            visible=[i for i in range(L) if i not in U]
            D=set()
            for word,y in result.items():
                key=(tuple(word[i] for i in visible),y)
                if key in D:return 0
                D.add(key)
                cases+=1
    return cases
def certificate(g,symbol_state):
    n=len(symbol_state)
    value=g(symbol_state)
    for k in range(n+1):
        for U in combinations(range(n),k):
            if all(g(y)==value for y in product((0,1),repeat=n) if all(y[i]==symbol_state[i] for i in U)):
                return k
def binary():
    W=list(product((0,1),repeat=3))
    good=traces=0; min_cert=100
    # Any binary map with local input permutation is x XOR a function of its old state.
    for f1,f2,w3,f3 in product(range(2),product((0,1),repeat=2),range(2),product((0,1),repeat=4)):
        res={};states={}
        for x in W:
            a=x[0]^f1;b=x[1]^f2[a]
            u=x[2]^f3[2*a+b]
            res[x]=(u,b) if w3==0 else (a,u)
            states[x]=(a,b)
        if not cube_valid(2,3,2,res):continue
        good+=1
        for x,(a,b) in states.items():
            req=certificate(lambda y:f2[y[0]],(a,))+certificate(lambda y:f3[2*y[0]+y[1]],(a,b))
            # Any adaptive tree needs at least a certificate for its actual old-state values.
            assert req>=2
            min_cert=min(min_cert,req);traces+=1
    return good,traces,min_cert
def group_q4():
    T=[[ (i+j)%4 for j in range(4)] for i in range(4)]
    out={(a,b,c):(T[a][c],T[a][b]) for a,b,c in product(range(4),repeat=3)}
    cases=cube_valid(4,3,2,out)
    assert cases==448
    def perm_order(P):
        Q=list(range(len(P)));k=0
        while True:
            Q=[P[j] for j in Q];k+=1
            if Q==list(range(len(P))):return k
    def rel_order(a,b):
        inv={x:i for i,x in enumerate(b)}
        return perm_order([a[inv[j]] for j in range(len(a))])
    def gf_xor_rows():return [[i^j for j in range(4)] for i in range(4)]
    orders=sorted({rel_order(a,b) for a,b in product(T,repeat=2)})
    gf_orders=sorted({rel_order(a,b) for a,b in product(gf_xor_rows(),repeat=2)})
    assert orders==[1,2,4] and gf_orders==[1,2]
    return cases,orders,gf_orders
def optional():
    q=3
    out={}; reads=[]; writes=[]
    # r2,L4 projective MDS: A=x1, B=x2+A, A+=x3+B, B+=x4.
    for x in product(range(q),repeat=4):
        a=x[0];b=(x[1]+a)%q
        d=(x[2]+b)%q
        # t3+t4 can bypass own read if delta zero.
        a=(a+d)%q;b=(b+x[3])%q
        out[x]=(a,b)
        reads.append(2+(d!=0)+(x[3]!=0))
        writes.append((x[0]!=0)+((x[1]+x[0])%q!=0)+(d!=0)+(x[3]!=0))
    assert cube_valid(3,4,2,out)==81*11
    m=F(sum(reads),len(reads));w=F(sum(writes),len(writes))
    assert m==F(10,3) and w==F(8,3) and max(reads)==4
    return {"mean_reads":str(m),"mean_writes":str(w),"worst_reads":max(reads)}
if __name__=="__main__":
    b,t,m=binary()
    a,order,gf=group_q4()
    print(dumps({"binary_exact_nonlinear_table_candidates":b,"binary_baseline_certificate_checks":t,
        "binary_minimum_certificate_sum":m,"C4_full_mask_checks":a,
        "C4_relative_row_orders":order,"F4_affine_relative_row_orders":gf,
        "optional_retention_q3_L4":optional()},indent=2))
