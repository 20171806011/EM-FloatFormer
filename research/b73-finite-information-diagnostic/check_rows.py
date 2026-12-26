"""Check all published policies by recomputing decision paths for every original atom.
No dynamic-programming code or solver import. Also audit policy incidence and denominators.
"""
from itertools import groupby, product,permutations
from fractions import Fraction as F
from collections import defaultdict,Counter
from decimal import Decimal as D,getcontext
from pathlib import Path
import csv,json
getcontext().prec=70
base=Path(__file__).resolve().parent
cfg=json.loads((base/'freeze/input.json').read_text())
R=base/'results'
def table(n):
    with (R/(n+'.csv')).open() as f:return list(csv.DictReader(f))
def dr(x):
    p=F(x);return D(p.numerator)/p.denominator
atoms=table('atoms');leaves=table('leaves');allp=table('policies')
nodes={(r['world'],r['s'],r['cost'],r['history']):r for r in table('nodes')}
reach={(r['world'],r['s'],r['cost'],r['policy'],r['history']):r for r in table('reach')}
letters='ABCD'
def matches(x,h):return all(a=='-' or a==k for a,k in zip(h,x))
def select(q):
    k=max(range(3),key=q.__getitem__)
    return (k if q[k]>=F(3,5)*sum(q) else -1,k)
labels=defaultdict(lambda:[0,0,0]);byworld=defaultdict(list)
for r in atoms:
    w,s,x,t=r['world'],r['s'],r['x'],int(r['t']);p=F(r['p'])
    assert p>0 and p==F(int(r['count']),int(r['den']))
    byworld[w].append((s,x,t,p))
    for mask in product((False,True),repeat=4):
        h=''.join(k if z else '-' for k,z in zip(x,mask))
        labels[w,s,h][t]+=p
n=0;stats=[];whole=table('interval_nodes')
all_interval={(r['world'],r['s'],r['history']):r for r in whole}
for p in allp:
    w,c,pol=p['world'],p['cost'],p['policy']
    assert sum(r[3] for r in byworld[w])==1
    loss=D();cnt=Counter();cross=Counter()
    for s,x,t,mass in byworld[w]:
        h='----';seen=[];blocked=False;inherently_wrong=False
        a0,m0=select(labels[w,s,h])
        while h.count('-')>1:
            node=nodes[w,s,c,h]; rr=reach[w,s,c,pol,h];dec=rr['node_action']
            assert F(rr['mass'])==sum(labels[w,s,h])
            if pol=='G':assert dec==node['best_single']
            if pol in ('g','L','O'):assert dec==node[pol+'_action']
            if pol=='S':assert dec=='.'
            if pol=='F':assert dec==letters[len(seen)]
            if dec=='.':
                if int(node['optimal_continue']):cnt['premature']+=mass
                break
            if F(node['Q'])<0:cnt['avoidable']+=mass
            if all_interval[w,s,h]['force_excluded']=='1':blocked=True
            if all_interval[w,s,h]['g_excluded']=='1':inherently_wrong=True
            k=letters.index(dec);assert h[k]=='-' and dec not in seen
            h=h[:k]+x[k]+h[k+1:];seen.append(dec)
        l=labels[w,s,h];a,ma=select(l)
        subset=[v for v in leaves if (v['world'],v['s'],v['cost'],v['policy'],v['history'])==(w,s,c,pol,h)]
        assert len(subset)==1 and int(subset[0]['final'])==a
        loss-=dr(mass)*dr(l[t]/sum(l)).ln()
        cross[a0,a,t]+=mass
        data=dict(reject=a<0,error=a>=0 and t!=a,correct=t==a,harm=a0==t and a not in {t,-1},
             repair=a0 not in {t,-1} and a==t,cover=a0<0<=a,withdraw=a<0<=a0,
             wrong_switch=a0>=0 and a>=0 and a!=a0 and a!=t,map_harm=m0==t!=ma,
             map_repair=m0!=t==ma,map_error=ma!=t,reads=len(seen),answered=a>=0)
        for k,v in data.items():cnt[k]+=int(v)*mass
        cnt['any_full_excluded_force']+=int(blocked)*mass
        n+=1
    assert abs(loss-D(p['loss']))<D('1e-29')
    for k in list(data)+['premature','avoidable']:assert F(p[k])==cnt[k],(p,k,cnt[k])
    for (a0,a,t),joint in sorted(cross.items()):
        stats.append(dict(world=w,cost=c,policy=pol,initial=a0,final=a,target=t,probability=str(joint)))
    if pol=='F':print(w,c,'F probability of at least one full-band excluded continuation',cnt['any_full_excluded_force'])
    if pol=='g':print(w,c,'g actual early stop probability',cnt['premature'])
with (R/'transitions.csv').open('w',newline='') as f:
    wr=csv.DictWriter(f,fieldnames=list(stats[0]),lineterminator='\n');wr.writeheader();wr.writerows(stats)
print(n,'complete-atom policy paths /',len(allp),'world-price-policy combinations passed.')
