from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import json
p=F(1,4)
vec=list(product((0,1),repeat=2))
e1,e2,e3=(1,0),(0,1),(1,1)
def dot(x,y):return sum(a*b for a,b in zip(x,y))%2
def law(a,queries,y):
    z=1
    for x,b in zip(queries,y):z*=p if dot(a,x)!=b else 1-p
    return z
out={}
for name,qs in [('repeat',[e1,e1]),('basis',[e1,e2]),('single_check',[e1,e2,e3]),('coded_repeat',[e1]*3+[e2]*3)]:
    ml=F(0); pred=F(0); equal=F(0); null=True
    for y in product((0,1),repeat=len(qs)):
        weights=[law(a,qs,y)/4 for a in vec]
        total=sum(weights)
        ml+=max(weights)
        pred+=max(sum(w for a,w in zip(vec,weights) if dot(a,e2)==z) for z in (0,1))
        equal+=total*(y[0]==y[1])
        null &= total==F(1,2**len(qs))
    out[name]=dict(row_recovery=str(ml),predict_second_basis=str(pred),first_pair_equal=str(equal),exact_null=null)
assert out['repeat']['first_pair_equal']=='5/8' and out['repeat']['predict_second_basis']=='1/2'
assert out['basis']['exact_null'] and out['basis']['row_recovery']==out['single_check']['row_recovery']=='9/16'
assert out['coded_repeat']['row_recovery']=='729/1024'
# Fixed observed repeats (0,0) in one row, (1,1) in another; on the covered e1
# posterior errors are 1/10. On e2 both errors are fair via the nullspace.
production={}
for s in (e1,e2):
    p_err=[]
    for y in ((0,0),(1,1)):
        w=[law(a,[e1,e1],y) for a in vec]
        m=min(sum(z for a,z in zip(vec,w) if dot(a,s)==b) for b in (0,1))
        p_err.append(m/sum(w))
    prob=defaultdict(F)
    for mask in vec:
        mass=1
        for d,b in zip(p_err,mask):mass*=d if b else 1-d
        prob[sum(mask)]+=mass
    production[str(s)]=dict(minority=list(map(str,p_err)),no_archive=str(sum(z/2**i for i,z in prob.items())),one_parity=str(1-prob[2]/2))
assert production[str(e1)]['minority']==['1/10','1/10'] and production[str(e2)]['no_archive']=='9/16'
print(json.dumps(dict(design=out,production=production),indent=2,sort_keys=True))
