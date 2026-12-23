#!/usr/bin/env python3
from itertools import product
from json import dumps
from functools import reduce

class Circuit:
    def __init__(self,n):
        self.n=n
        self.g=[("I",i,0) for i in range(n)]+[("C",0,0),("C",1,0)]
        self.z,self.o=n,n+1
    def node(self,p,a,b=0):
        self.g.append((p,a,b));return len(self.g)-1
    def NOT(self,a):return self.node("N",a)
    def AND(self,A):return reduce(lambda a,b:self.node("A",a,b),A,self.o)
    def OR(self,A):return reduce(lambda a,b:self.node("O",a,b),A,self.z)
    def XOR(self,a,b): return self.OR([self.AND([a,self.NOT(b)]),self.AND([self.NOT(a),b])])
    def run(self,tape,out):
        v=[]
        for p,a,b in self.g:
            if p=="I":v.append(tape[a])
            elif p=="C":v.append(a)
            elif p=="N":v.append(1-v[a])
            elif p=="A":v.append(v[a]&v[b])
            else:v.append(v[a]|v[b])
        return sum(v[g]<<(len(out)-i-1) for i,g in enumerate(out))

SAT=((1,),)
UNSAT=((1,),(-1,))
TAUT=((1,-1),)
SAT_BRANCH=((-1,),(2,))
def lit(vals,l):return vals[abs(l)-1] if l>0 else 1-vals[abs(l)-1]
def truth(cnf,vals):return all(any(lit(vals,l) for l in clause) for clause in cnf)
def sat(cnf):return any(truth(cnf,x) for x in product((0,1),repeat=2))

def cnf_gate(c,cnf,v):
    return c.AND([c.OR([v[abs(l)-1] if l>0 else c.NOT(v[abs(l)-1]) for l in cs]) for cs in cnf])
def fixture(tree,k=3):
    y=list(range(k))
    z=list(range(3*k,4*k))
    c=Circuit(4*k)
    implications=[]
    for length in range(k):
        wit=[k+2*length,k+2*length+1]
        for prefix in product((0,1),repeat=length):
            enc=c.AND([y[j] if bit else c.NOT(y[j]) for j,bit in enumerate(prefix)])
            needs=c.AND([enc,y[length]])
            implications.append(c.OR([c.NOT(needs),cnf_gate(c,tree[prefix],wit)]))
    eqs=[c.NOT(c.XOR(a,b)) for a,b in zip(z,y)]
    goodz=c.OR([c.AND(eqs)]+[c.AND(eqs[:i]+[c.NOT(z[i]),y[i]]) for i in range(k)])
    valid=c.AND(implications+[goodz])
    out=[c.AND([b,valid]) for b in z]
    real=()
    for j in range(k):real+= (int(sat(tree[real])),)
    want=sum(x<<(k-i-1) for i,x in enumerate(real))
    got={c.run(t,out) for t in product((0,1),repeat=c.n)}
    assert got==set(range(want+1))
    return {"true_oracle_transcript":"".join(map(str,real)),"gate_count":len(c.g),
             "width":len(got),"enumerated_tapes":2**c.n}

def gap(cnf,L):
    k=(L-1).bit_length()
    c=Circuit(3+k)
    trigger=c.AND([0,cnf_gate(c,cnf,[1,2])])
    out=[c.AND([trigger,z]) for z in range(3,3+k)]
    got={c.run(t,out) for t in product((0,1),repeat=c.n)}
    assert got==(set(range(L)) if sat(cnf) else {0})
    return len(got)

def additive():
    count=0
    for w in product(range(5),repeat=4):
        U=1
        for d in w:U|=U<<d
        actual={sum(a*b for a,b in zip(w,z)) for z in product((0,1),repeat=len(w))}
        got={i for i in range(sum(w)+1) if (U>>i)&1}
        assert got==actual
        count+=1
    return count

def explicit_dag():
    g=[[(1,1),(2,1),(5,0)],[(3,1),(4,1)],[(4,1)],[],[],[]]
    label={3:0,4:2,5:1}
    def recurse(i):
        if i in label:return {label[i]}
        return set().union(*(recurse(j) for j,p in g[i] if p))
    B=[0]*len(g)
    for i in reversed(range(len(g))):
        B[i]= (1<<label[i]) if i in label else reduce(int.__or__,(B[j] for j,p in g[i] if p),0)
        assert recurse(i)=={k for k in range(3) if (B[i]>>k)&1}
    return [k for k in range(3) if (B[0]>>k)&1]

if __name__=="__main__":
    keys=[p for l in range(3) for p in product((0,1),repeat=l)]
    trees=[dict.fromkeys(keys,UNSAT),dict.fromkeys(keys,TAUT),
           {**dict.fromkeys(keys,UNSAT),():SAT,(1,0):SAT_BRANCH},
           {**dict.fromkeys(keys,TAUT),(1,):UNSAT,(1,0):UNSAT}]
    print(dumps({"lexicographic_circuit_fixtures":[fixture(t) for t in trees],
       "SAT_gap_widths_L8":[gap(f,8) for f in (UNSAT,SAT_BRANCH,TAUT)],
       "bounded_additive_bitset_fixtures":additive(),"explicit_DAG_root_support":explicit_dag()},indent=2))
