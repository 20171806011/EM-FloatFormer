from fractions import Fraction as F
import json
n,k,p=4,2,F(1,3)
N=1<<n
cols=[sum(1<<x for x in range(N) if x>>i&1) for i in range(n)]
allw=(1<<N)-1
def costs(f):
    c=f.bit_count()
    e=[min((col&f).bit_count(),c-(col&f).bit_count()) for col in cols]
    return sum(e[:k]),p*sum(e)
mins=[F(N*n)]*3
for f in range(1<<N):
    a,b=costs(f),costs(allw^f)
    mins=list(map(min,zip(mins,(a[0]+b[0],a[1]+b[1],min(a)+min(b)))))
branch=[x for x in range(N) if x&3==0]
assert len(branch)==4 and {x&3 for x in branch}=={0}
a,b,c=[str(x/F(N*n)) for x in mins]
assert (a,b,c)==("1/8","5/48","5/48")
print(json.dumps({"fixed_D":a,"fixed_N":b,"fiber_selected":c,
                  "entropy_witness_branch_probability":str(F(len(branch),N)),
                  "entropy_witness_bits_lost":2},separators=(",",":")))
