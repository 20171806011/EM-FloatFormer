from math import exp,cos,sin,pi
from fractions import Fraction
from itertools import product
from pathlib import Path
import json,random
mu=[(cos(2*pi*i/5),sin(2*pi*i/5)) for i in range(5)]
gap=2*sin(pi/5)
MAIN=0.15; SMALL=.11
def bound(s):return 12*exp(-gap**2/(8*s*s))
assert bound(MAIN)<1/160<min(1/32,1/16,1/128)
assert bound(SMALL)<1e-5<min(1/(32*124),1/(16*312),1/(128*624))
W=((0,0,0,0),(0,1,2,3),(1,3,0,2),(2,4,3,4),(3,1,4,2))
def h(x):return (x[2]-x[1])%5
reps={h(x):x for x in W}
P=json.loads(Path(__file__).with_name('POLICIES.json').read_text())
def phase(y,Z):
 a,b=mu[y]
 return (a+Z[0],b+Z[1])
def nearest(Z):
 return min(range(5),key=lambda j:(mu[j][0]-Z[0])**2+(mu[j][1]-Z[1])**2)
def read_tree(x,q,query):
 w=reps[h(x)]
 a=tuple((u-v)%5 for u,v in zip(x,w))
 t=P[q]; seen=[]
 while len(t)==2:
  addr=t[0];assert addr not in seen and len(seen)<3
  seen.append(addr); z=query(addr)
  t=t[1][(z-a[addr])%5]
 if not t:return 0,len(seen)
 assert seen[0]==q
 return (t[0]+a[q])%5,len(seen)
def fix_label(x):
 a,b,c,d=x
 # choose base with first coordinate 0 in the coset of (1,2,3)
 return ((b-2*a)%5,(c-3*a)%5,a//2,d)
def fixed_oracle(q,label,returns):
 b,c,j,d=label
 if q==3:return d
 found=[]
 for a in range(5):
  if a//2!=j:continue
  x=(a,(b+2*a)%5,(c+3*a)%5)
  if any(all((y-v)%5 in (0,s) for y,v in zip(returns,x)) for s in (1,2)):
   found.append(x[q])
 return found[0] if found and len(set(found))==1 else 0
rows=list(product(range(5),repeat=4)); fixed=0
assert len({fix_label(x) for x in rows})==375
for x,s,z,q in product(rows,[1,2],list(product((0,1),repeat=4)),range(4)):
 y=tuple((a+s*b)%5 for a,b in zip(x,z))
 assert fixed_oracle(q,fix_label(x),y[:3] if q<3 else y[3:])==x[q]
 fixed+=1
R=random.Random(38209); E=E0=diffs=reads=0; N=4000
for _ in range(N):
 x=tuple(R.randrange(5) for _ in range(4));q=R.randrange(4);s=R.choice((1,2))
 y=[(x[i]+s*R.randrange(2))%5 for i in range(4)]
 noise=[(R.gauss(0,MAIN),R.gauss(0,MAIN)) for _ in range(4)]
 # Dither is sampled once per address; the policy is only given its paid query callback.
 a,r=read_tree(x,q,lambda j:nearest(phase(y[j],noise[j])))
 b,t=read_tree(x,q,lambda j:y[j])
 E+=a!=x[q];E0+=b!=x[q];diffs+=(a,r)!=(b,t);reads=max(reads,r)
assert E0==0 and reads<=3
print(json.dumps(dict(sigma_main=MAIN,sigma_private=SMALL,three_read_bound_main=bound(MAIN),
    three_read_bound_private=bound(SMALL),minimum_private_drift_error_below_625=1/(128*624),
    fixed_list_verified_discrete_calls=fixed,synthetic_continuous_calls=N,
    exploratory_error_count=E,paired_output_or_cost_differences=diffs,max_actual_reads=reads),
    indent=2,sort_keys=True))
