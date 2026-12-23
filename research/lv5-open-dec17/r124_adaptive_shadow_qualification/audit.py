from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
import json
N=3;H=3
# Miniature actual refresh schedule: +2 clears and -2 is adverse. Labels are paid only
# when a precommitted live singleton matches U and V on a fresh root.
def calc(flip,n,k):
    @cache
    def f(state,roots,truth):
        live=[j for j,x in enumerate(state) if x<2][:H-1]
        if not live:return (1,0,0)
        if not roots or not truth:return (0,0,1)
        z=[(1-F(len(live),N*N))*v for v in f(state,roots-1,truth)]
        for j in live:
            for step in (-1,1):
                p=F(3 if (step==1)!=(j==flip) else 1,4*N*N)
                nxt=list(state);nxt[j]+=step
                r=(0,1,0) if nxt[j]==-2 else f(tuple(nxt),roots-1,truth-1)
                for a,v in enumerate(r):z[a]+=p*v
        return tuple(z)
    out=f((0,)*N,n,k)
    assert sum(out)==1
    return out
nom=calc(-1,48,12); changed=calc(2,48,12)
assert nom[0]>changed[0] and nom[1]<changed[1]
# Full oracle distinct-context mixture: enumerate all U,V and signed outcomes.
p={}
for u,v,x in product(range(N),range(N),(-1,1)):
    p[u,v,x]=(1+x*F(1,2)*(u==v))/(2*N*N)
laws=[]
for j in range(N):
    laws.append({(u,v,x):(1+x*F(1,2)*(u==v)*(1-2*(v==j)))/(2*N*N) for u,v,x in p})
D=[]
for i,Q in enumerate(laws):
    D.append(sum(Q[z]*Q[z]/p[z] for z in p)-1)
    for R in laws[:i]:assert sum(Q[z]*R[z]/p[z] for z in p)==1
assert len(set(D))==1
# Partition capacity identity, allowing empty names.
assert all(sum(F(1,a.count(v)) for v in a)==len(set(a)) for a in product(range(H),repeat=N))
print(json.dumps(dict(nominal_release_adverse_incomplete=list(map(str,nom)),
                      remote_flip_release_adverse_incomplete=list(map(str,changed)),
                      full_oracle_pairwise_cross=1,full_oracle_diag_chi=str(D[0]),
                      partition_identity_cases=H**N),indent=2,sort_keys=True))
