#!/usr/bin/env python3
"""Integer-only verification of the mixed three- and four-child steps.
Run python3 -B forest_full.py. Includes the base check of forest.py.
"""
from itertools import chain, combinations_with_replacement, product
import json
import os
from pathlib import Path
import subprocess
import tempfile
import forest as c

E=10**10
assert c.n==22 and c.H==2500 and c.J==201 and c.L==1000 and c.ADAPTIVE
assert 9999980000**2<=9999970000*E and 9999970000*c.E==E*c.maxmass
F=[(1,f) for f in c.F]
T=[(2,c.mux(j,s,t)) for j,s,t in product(range(3),c.bit,c.bit)]
assert len(set(T))==12 and len(set(F))==10
items=list(chain(product(T,F),combinations_with_replacement(T,2)))
assert len(items)==198
root=Path(__file__).resolve().parent

def inputs(U,weights):
    assert len(weights)==len(items)
    yield E
    yield len(U)
    yield c.ceil(c.D*E,c.h)
    yield c.ceil(c.q*E,c.h)
    yield from c.ts
    for row in U:
        for t in row:
            yield t*E//c.E
            yield c.ceil(t*E,c.E)
    for k,f in F+T:
        den=c.den0**k*c.D**(k+1)*c.h
        for x in c.bit:
            for ids in product(range(c.n),repeat=k):
                B=c.branch(k,f,ids,x)
                assert len(B)==2**k
                for entry in B:
                    for a in entry:
                        yield c.ceil(a*E,den)
    for (f,g),block in zip(items,weights):
        yield (F+T).index(f)
        yield (F+T).index(g)
        assert len(block)==len(U)
        for wit in block:
            assert len(wit) in (1,2)
            yield len(wit)
            for group in wit:
                yield len(group)
                for row in group:
                    assert len(row)==4-len(wit)
                    yield from row

def verify():
    path=root/"forest.json"
    c.verify(path)
    U=json.loads(path.read_text())["U"]
    weights=json.loads((root/"forest_full.json").read_text())
    data=list(inputs(U,weights))
    assert all(type(i)==int and i>=0 for i in data)
    compiler=os.environ.get("CXX","g++")
    with tempfile.TemporaryDirectory() as td:
        binary=Path(td)/"forest_full"
        subprocess.run([compiler,"-O3","-std=c++17",str(root/"forest_full.cpp"),"-o",str(binary)],check=True)
        print("Verifying the remaining mixed cases",flush=True)
        subprocess.run([str(binary)],input=" ".join(map(str,data))+"\n",text=True,check=True)

if __name__=="__main__":
    verify()

