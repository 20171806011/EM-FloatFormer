"""B73-F1. Exact count-weighted log forms. No floating-point decision paths.
All inputs are synthetic and immutable. Standard library only, Python >=3.10.
"""
from __future__ import annotations
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from itertools import product,combinations,permutations
from math import prod,comb,isqrt
import json, csv, hashlib

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
for line in (ROOT/'freeze/SHA256SUMS').read_text().splitlines():
    expected,p=line.split()
    assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==expected
I=json.loads((ROOT/'freeze/input.json').read_text())
assert I['version']=='B73-F1' and I['budget']==3
L=''.join(I['columns']); assert L=='ABCD'
S=I['label_mass']; W=I['shared_by_world']; T=tuple(I['target'])
prices=tuple(map(F,I['cost_endpoints'])); MIN,MAX=prices
b=I['bernoulli_one']
D=sum(S.values())*sum(I['target_conditional_weights']['u'])*prod(x['den'] for x in b.values())
assert D==1280000000
START='----'
ACTIONS=range(4)
TH=F(I['reject_below']); ml,mh=map(F,I['mass_breaks'])
assert ml<mh
def export(fn,rows):
    if not rows:return
    with (OUT/(fn+'.csv')).open('w',newline='',encoding='utf8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader();w.writerows(rows)
def frac(num,den):return F(num,den) if den else 'NA'
def display(x,k=30):
    x=F(x)
    if x<0:return '-'+display(-x,k)
    a,z=divmod(round(x*10**k),10**k)
    return str(a)+'.'+str(z).zfill(k)
def massgroup(n):
    p=F(n,D)
    return 'rare' if p<ml else 'middle' if p<mh else 'common'

# An exact log expression is a rational linear combination of 1 and logs of
# integers. Positive log arguments have no units. The 0 key stores the constant.
# To compare, first use certified interval arithmetic, then factor any suspected
# exact identity using the uniqueness of prime factorization. Otherwise fail closed.
K=10**60
N=72
def ceildiv(a,b):return -((-a)//b)
def series(x,y):
    # ln[(y+x)/(y-x)] = 2 atanh(x/y); 0<=x/y<=1/3.
    assert 0<=3*x<=y
    if x==0:return 0,0
    a=x;b0=y;lo=0
    for j in range(N):
        lo+=(2*K*a)//((2*j+1)*b0)
        a*=x*x;b0*=y*y
    tail=ceildiv(2*K*a*y*y,(2*N+1)*b0*(y*y-x*x))
    return lo,lo+N+tail
LN2=series(1,3)
@lru_cache(None)
def ilog(n):
    assert n>=1
    k=n.bit_length()-1
    a,z=series(n-(1<<k),n+(1<<k))
    return a+k*LN2[0],z+k*LN2[1]
@lru_cache(None)
def factors(n):
    assert n>=1
    a=[];p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0:n//=p;k+=1
            a.append((p,k))
        p=3 if p==2 else p+2
    if n>1:a.append((n,1))
    return tuple(a)
STATS=Counter()
class Form:
    __slots__=('terms','lo','hi')
    def __init__(self,values=None):
        v={k:x for k,x in (values or {}).items() if k!=1 and x}
        self.terms=v
        lo=hi=0
        for n,x in v.items():
            a,z=ilog(n) if n else (K,K)
            lo+=x*(a if x>0 else z)
            hi+=x*(z if x>0 else a)
        self.lo=lo;self.hi=hi
    def add(self,v,sign):
        if not isinstance(v,Form):v=Form({0:v})
        t=self.terms.copy()
        for n,x in v.terms.items():
            y=t.get(n,0)+sign*x
            if y:t[n]=y
            else:t.pop(n,None)
        return Form(t)
    def __add__(self,v):return self.add(v,1)
    __radd__=__add__
    def __sub__(self,v):return self.add(v,-1)
    def __mul__(self,n):
        if n==1:return self
        return Form({i:k*n for i,k in self.terms.items()})
    __rmul__=__mul__
    def identity(self):
        if self.terms.get(0):return False
        acc=Counter()
        for i,k in self.terms.items():
            for p,t in factors(i):acc[p]+=t*k
        return all(x==0 for x in acc.values())
    def cmp(self,v=0):
        if not isinstance(v,Form):v=Form({0:v})
        if self.lo>v.hi:
            STATS['positive']+=1;return 1
        if self.hi<v.lo:
            STATS['negative']+=1;return -1
        if (self-v).identity():
            STATS['exact_tie']+=1;return 0
        raise ArithmeticError(('unseparated',self.terms,v.terms))
    def __lt__(self,v):return self.cmp(v)<0
    def __gt__(self,v):return self.cmp(v)>0
    def __le__(self,v):return self.cmp(v)<=0
    def __ge__(self,v):return self.cmp(v)>=0
    def string(self,n=1):
        assert n>0
        # ±1e-30 around rendered number is guaranteed for every log quantity.
        assert (self.hi-self.lo)*10**45<K*n
        ans=display(F(self.lo+self.hi,2*K*n))
        if ans=='-0.'+'0'*30:return ans[1:]
        return ans
ZERO=Form()
def entropy(masses):
    v=tuple(masses)
    n=sum(v)
    a=Counter({n:n})
    for u in v:a[u]-=u
    return Form(a)
def select(items): # keep first in ties
    return max(items,key=lambda pair:pair[0])
def mark(lower,upper):
    assert lower<=upper
    return '+' if lower>0 else '-' if upper<=0 else '?'
def child(h,j,x):return h[:j]+str(x)+h[j+1:]
def kids(h,j):return child(h,j,0),child(h,j,1)
def pending(h):return tuple(i for i,x in enumerate(h) if x=='-')
def generation(d):
    for idx in combinations(ACTIONS,d):
        for bits in product('01',repeat=d):
            h=['-']*4
            for i,x in zip(idx,bits):h[i]=x
            yield ''.join(h)
def ordermask(h):return ''.join(l for l,k in zip(L,h) if k!='-') or '.'
def marginal(t,letter,bit,z):
    line=b[letter]; n=line['base'][t]+z*line['shift'][t]
    return n if bit=='1' else line['den']-n
def joint(s,t,bits,shared):
    den=prod(r['den'] for r in b.values())
    zs=(-1,1) if shared else (0,)
    return F(sum(prod(marginal(t,j,v,z) for j,v in zip(L,bits)) for z in zs),len(zs)*den)
def rounded(t,l):
    q=F(I['negative_control_quantum']);ex=F(b[l]['base'][t],b[l]['den'])
    return q*((ex/q+F(1,2))//1)
def rounded_product(t,x):
    return prod(rounded(t,l) if bit=='1' else 1-rounded(t,l) for l,bit in zip(L,x))

ATOMS=[];MARGINAL=[];LOCAL=[];NUMROWS=[];TRAJ=[];LEAVES=[];BYLABEL=[];PC=[];PROOFS=[];NEG=[];MOVES=[];TREES=[];BRANCH=[];REACH=[];FIXED=[]
NODES={};SOL={};AGG={}
class Table:
    def __init__(self,w,s):
        self.w=w;self.s=s;self.shared=s in W[w]
        ps=F(S[s],sum(S.values()))
        target=I['target_conditional_weights'][s]
        allx=list(map(''.join,product('01',repeat=4)))
        atoms={}; mismatch=0; lost=F();tv=F()
        for t in T:
            prior=ps*F(target[t],sum(target))
            rows={x:joint(s,t,x,self.shared) for x in allx}
            assert sum(rows.values())==1 and all(p>0 for p in rows.values())
            for j,l in enumerate(L):
                p=sum(v for k,v in rows.items() if k[j]=='1')
                assert p==F(b[l]['base'][t],b[l]['den'])
                MARGINAL.append(dict(world=w,s=s,t=t,letter=l,p_one=p,rounded=rounded(t,l),shared=int(self.shared)))
            for x,p in rows.items():
                pm=prior*p;wt=pm*D
                assert wt.denominator==1
                p0=joint(s,t,x,False)
                qt=rounded_product(t,x)
                mismatch+=int(p!=p0)
                if qt==0:lost+=pm
                tv+=prior*abs(p-qt)/2
                atoms[t,x]=int(wt)
                ATOMS.append(dict(world=w,s=s,t=t,x=x,prior=prior,p_cond=p,p_product=p0,p_round_product=qt,p=pm,count=int(wt),den=D))
        assert (mismatch==0)==(not self.shared)
        self.atoms=atoms
        NEG.append(dict(world=w,s=s,shared=int(self.shared),product_mismatches=mismatch,atom_count=48,
                        quant_zero_mass=lost,quant_zero_conditional=lost/ps,quant_TV_joint_contribution=tv))
        self.hist=[];self.m={};self.t={};self.h={};self.tc={};self.gain={};self.most={}
        for d in range(4,-1,-1):
            for h in generation(d):
                self.hist.append(h)
                rows={(t,x):n for (t,x),n in atoms.items() if all(u=='-' or u==v for u,v in zip(h,x))}
                byT=[tuple(n for (t,x),n in rows.items() if k==t) for k in T]
                cnt=self.t[h]=tuple(map(sum,byT))
                m=self.m[h]=sum(cnt)
                assert m>0
                self.h[h]=entropy(cnt)
                tc=ZERO
                if d<=2:
                    for k in T:
                        tc+=sum((entropy(self.t[q][k] for q in kids(h,j)) for j in pending(h)),ZERO)-entropy(byT[k])
                    assert tc>=0
                    has_pair=self.shared and h[0:2]=='--'
                    assert (tc>0)==has_pair
                self.tc[h]=tc
                if d<4:
                    for j in pending(h):
                        a,z=kids(h,j)
                        assert self.m[a]+self.m[z]==m
                        assert tuple(y+x for y,x in zip(self.t[a],self.t[z]))==cnt
                        gain=self.gain[h,j]=self.h[h]-self.h[a]-self.h[z]
                        assert gain>=0
                    self.most[h]=select([(self.gain[h,j],j) for j in pending(h)])
                    # Conditional information bound by data processing + entropy subadditivity.
                    all_info=self.h[h]-sum((self.h[x] for x in allx if all(u=='-' or u==v for u,v in zip(h,x))),ZERO)
                    assert all_info<=sum((self.gain[h,j] for j in pending(h)),ZERO)+tc
        assert self.m[START]==ps*D
        for d in range(5):
            assert sum(self.m[h] for h in generation(d))==comb(4,d)*self.m[START]
        # Raw histories are canonical partial words. Verify every ordered prefix yields
        # the same posterior via exact sequential integer filtering.
        for d in range(1,4):
            for idx in permutations(ACTIONS,d):
                for vals in product('01',repeat=d):
                    selected=atoms.copy();key=START
                    for j,y in zip(idx,vals):
                        selected={(t,x):n for (t,x),n in selected.items() if x[j]==y}; key=child(key,j,y)
                    assert tuple(sum(n for (t,x),n in selected.items() if t==k) for k in T)==self.t[key]
                    STATS['checked_ordered_prefixes']+=1
        for d in range(2):
            for h in generation(d):
                for i in pending(h):
                    for j in pending(h):
                        if i==j:continue
                        for a in kids(h,i):
                            rise=self.gain[a,j]*self.m[h]-self.gain[h,j]*self.m[a]
                            if rise>0:
                                MOVES.append(dict(world=w,s=s,h=h,reveal=L[i],after=a,other=L[j],pre=self.gain[h,j].string(self.m[h]),
                                    post=self.gain[a,j].string(self.m[a]),mass=F(self.m[a],D)))
    def label(self,h,forced=False):
        t=self.t[h]; a=max(T,key=t.__getitem__)
        return a if forced or t[a]>=TH*self.m[h] else -1
    def solve(self,price,mean):
        m=self.m;data={}
        for d in range(2,-1,-1):
            for h in generation(d):
                M,best=self.most[h]; cost=m[h]*price
                l0=M-cost
                gsum=sum((self.gain[h,i] for i in pending(h)),ZERO)
                def cup(dep):return min(self.h[h],gsum+dep)-cost if d<2 else l0
                u0=cup(self.tc[h])
                bad=cup(ZERO);avg=cup(mean*F(m[h],D))
                def step(var,j):
                    return self.gain[h,j]-cost+(sum((max(ZERO,data[q][var]) for q in kids(h,j)),ZERO) if d<2 else ZERO)
                def action(var):
                    return select([(step(var,j),j) for j in pending(h)])
                l1,li=action('l0'); u1,ui=action('u0')
                Q,oi=action('Q');N=max(ZERO,Q)
                assert l0<=l1 and l1<=Q and Q<=u0 and Q<=u1
                if d>=1:assert l1.cmp(Q)==0 and u1.cmp(Q)==0
                if d==2:assert l0.cmp(Q)==0 and u0.cmp(Q)==0
                k0=mark(l0,u0);k1=mark(l1,u1)
                o='.' if Q<=0 else L[oi]
                g='.' if l0<=0 else L[best]
                la=L[li] if k1=='+' else '.'
                tree='.' if o=='.' else o+(''.join(data[q]['tree'] for q in kids(h,oi)) if d<2 else '..')
                data[h]=dict(l0=l0,u0=u0,l1=l1,u1=u1,Q=Q,N=N,action=o,tree=tree,la=la,g=g,k0=k0,k1=k1,bad=bad,avg=avg,li=li,oi=oi)
                for j in pending(h):
                    a,z=kids(h,j)
                    BRANCH.append(dict(world=self.w,s=self.s,history=h,cost=price,letter=L[j],p0=F(m[a],m[h]),p1=F(m[z],m[h]),
                        delta=self.gain[h,j].string(m[h]),forced=step('Q',j).string(m[h]),
                        lower=step('l0',j).string(m[h]),upper=step('u0',j).string(m[h])))
                co=dict(world=self.w,s=self.s,history=h,cost=price,depth=d,remaining=3-d,mass=F(m[h],D),
                        stratum=massgroup(m[h]),audit_weight=F(m[h],3*comb(4,d)*D),mask=ordermask(h))
                nums=dict(H=self.h[h],C=self.tc[h],M=M,Q=Q,N=N,l0=l0,u0=u0,l1=l1,u1=u1,bad_u=bad,mean_u=avg)
                for a in '012':co['q'+a]=F(self.t[h][int(a)],m[h])
                co.update({k:v.string(m[h]) for k,v in nums.items()})
                for j in ACTIONS:co['gain_'+L[j]]=self.gain[h,j].string(m[h]) if j in pending(h) else ''
                co.update(cert0=k0,cert1=k1,g_action=g,O_action=o,L_action=la,O_tree=tree,best_single=L[best],forced_first=L[oi],witness=L[li],
                    g_false_stop=int(g=='.' and Q>0),L_fallback_miss=int(k1=='?' and Q>0),bad_false_stop=int(bad<=0 and Q>0),
                    mean_false_stop=int(avg<=0 and Q>0),bad_upper_fail=int(bad<Q),mean_upper_fail=int(avg<Q),optimal_continue=int(Q>0))
                LOCAL.append(co)
                NUMROWS.append(dict(world=self.w,s=self.s,history=h,cost=price,
                        **{k:form.string(m[h]) for k,form in nums.items()}))
                for name,form in nums.items():
                    # Store rational outward bounds separately so rounding a decimal never decides a sign.
                    den=K*m[h]
                    assert form.hi-form.lo<den*F(1,10**45)
                    PROOFS.append(dict(world=self.w,s=self.s,history=h,cost=price,quantity=name,
                            lo=F(form.lo,den),hi=F(form.hi,den),sign=form.cmp(0)))
        return data
    def strategy(self,price,data,policy):
        # K commits to one order conditional on s, then may stop by observed history.
        # F and G always spend all three reads. A period encodes a leaf.
        def fixed(h,order,d):
            if d==3:return ZERO,'.'
            j=order[d]
            options=[fixed(a,order,d+1) for a in kids(h,j)]
            v=self.gain[h,j]-price*self.m[h]+options[0][0]+options[1][0]
            return (v,L[j]+options[0][1]+options[1][1]) if v>0 else (ZERO,'.')
        if policy=='K':
            opts=[]
            for p in permutations(ACTIONS,3):
                gain,tree=fixed(START,p,0)
                chosen=''.join(L[a] for a in p)
                FIXED.append(dict(world=self.w,s=self.s,cost=price,order=chosen,tree=tree,net=gain.string(self.m[START])))
                opts.append((gain,(tree,chosen)))
            value,(tree,order)=select(opts)
            assert value<=data[START]['N']
            return tree,order
        def make(h,d):
            if d==3:return '.'
            if policy=='S':return '.'
            if policy=='O':return data[h]['tree']
            if policy=='F':letter=I['fixed_order'][d]
            if policy=='G':letter=L[self.most[h][1]]
            if policy=='g':letter=data[h]['g']
            if policy=='L':letter=data[h]['la']
            if letter=='.':return '.'
            j=L.index(letter)
            assert h[j]=='-'
            return letter+''.join(make(h2,d+1) for h2 in kids(h,j))
        return make(START,0),''
    def evaluate(self,price,data,policy):
        tree,order=self.strategy(price,data,policy)
        idx=0;calc=Counter();loss=ZERO;observed=set();reaches=[];net_from_steps=ZERO
        m=self.m
        start=self.label(START); startmap=self.label(START,True)
        def visit(h,d,path):
            nonlocal idx,loss,net_from_steps
            token=tree[idx];idx+=1
            if d<3:
                rec=data[h]
                reaches.append(dict(world=self.w,s=self.s,cost=price,policy=policy,depth=d,history=h,path=path or '.',mass=F(m[h],D),
                    node_action=token,oracle=rec['action'],cert1=rec['k1'],unresolved=int(rec['k1']=='?'),premature=int(token=='.' and rec['Q']>0),
                    avoidable=int(token!='.' and rec['Q']<0)))
                calc['visit']+=m[h]
                if rec['k1']=='?':calc['undecided_visit']+=m[h]
                if token=='.' and rec['Q']>0:calc['premature']+=m[h]
                if token!='.' and rec['Q']<0:calc['avoidable']+=m[h]
            if token!='.':
                j=L.index(token); assert h[j]=='-' and d<3
                net_from_steps+=self.gain[h,j]-price*m[h]
                for value,a in enumerate(kids(h,j)):visit(a,d+1,path+token+str(value))
                return
            loss+=self.h[h]
            a=self.label(h); amap=self.label(h,True)
            # A prefix partitions atoms. No target or unread letter enters the decision.
            group={k for k in self.atoms if all(x=='-' or x==y for x,y in zip(h,k[1]))}
            assert not (group & observed);observed.update(group)
            assert sum(self.atoms[k] for k in group)==m[h]
            row=dict(world=self.w,s=self.s,cost=price,policy=policy,history=h,path=path or '.',depth=d,
                    n0=self.t[h][0],n1=self.t[h][1],n2=self.t[h][2],den=D,mass=F(m[h],D),
                    initial=start,final=a,initial_MAP=startmap,final_MAP=amap,loss=self.h[h].string(m[h]))
            LEAVES.append(row)
            for t,x in group:
                n=self.atoms[t,x]
                score=dict(mass=1,reads=d,answered=a>=0,reject=a<0,error=a>=0 and a!=t,correct=a==t,
                   init_correct=start==t,init_error=start>=0 and start!=t,init_reject=start<0,
                   harm=start==t and a>=0 and a!=t,repair=0<=start!=t and a==t,
                   cover=start<0<=a,withdraw=a<0<=start,
                   cover_correct=start<0 and a==t,cover_error=start<0 and 0<=a!=t,
                   withdraw_correct=start==t and a<0,withdraw_error=0<=start!=t and a<0,
                   switch=0<=start!=a and a>=0,wrong_switch=0<=start!=a and 0<=a!=t,
                   map_harm=startmap==t and amap!=t,map_repair=startmap!=t and amap==t,
                   map_error=amap!=t,map_correct=amap==t,map_initial_correct=startmap==t,
                   map_initial_error=startmap!=t,map_wrong_switch=startmap!=amap and amap!=t,
                   class_change=start!=a)
                for k,y in score.items():calc[k]+=int(y)*n
        visit(START,0,'')
        assert idx==len(tree) and observed==set(self.atoms)
        assert calc['mass']==m[START] and calc['correct']+calc['error']+calc['reject']==m[START]
        assert calc['correct']==calc['init_correct']+calc['repair']-calc['harm']+calc['cover_correct']-calc['withdraw_correct']
        assert calc['map_error']==calc['map_initial_error']+calc['map_harm']-calc['map_repair']
        assert calc['reject']==calc['init_reject']-calc['cover']+calc['withdraw']
        gain=self.h[START]-loss
        net=gain-price*calc['reads']
        assert net.cmp(net_from_steps)==0 and net<=data[START]['N']
        if policy=='O':assert net.cmp(data[START]['N'])==0
        if policy in ('L','g','K'):assert net>=0
        if policy in ('F','G'):assert calc['reads']==3*m[START]
        if policy=='L':assert calc['premature']<=calc['undecided_visit']
        REACH.extend(reaches)
        BYLABEL.append(dict(world=self.w,s=self.s,policy=policy,cost=price,tree=tree,order=order,prior=F(m[START],D),
                    loss=loss.string(m[START]),gain=gain.string(m[START]),net=net.string(m[START]),
                    **{k:F(calc[k],m[START]) for k in sorted(set(calc)|{'premature','undecided_visit','avoidable','visit'})}))
        return calc,loss,gain,net,tree
def world_summary(w,c,policy,results):
    agg=Counter()
    for z in results:agg.update(z[0])
    loss,gain,net=(sum((z[i] for z in results),ZERO) for i in (1,2,3))
    assert agg['mass']==D
    row=dict(world=w,cost=c,policy=policy,loss=loss.string(D),gain=gain.string(D),net=net.string(D),
             **{k:F(agg[k],D) for k in sorted(set(agg)|{'premature','undecided_visit','avoidable','visit'})})
    for num,den in [('error','answered'),('harm','init_correct'),('repair','init_error'),('map_harm','map_initial_correct'),
                    ('map_repair','map_initial_error'),('wrong_switch','switch'),('undecided_visit','visit')]:
        row[num+'_given_'+den]=frac(agg[num],agg[den])
    PC.append(row)
    AGG[w,c,policy]=(agg,loss,gain,net)
def audit_summaries():
    counts=[];together=[];lowhigh=[];bycost=[]
    for w in W:
        for c in prices:
            allr=[v for v in LOCAL if v['world']==w and v['cost']==c]
            assert len(allr)==99 and sum(x['audit_weight'] for x in allr)==1
            for stratum in ['all','common','middle','rare','d0','d1','d2']:
                sub=[x for x in allr if stratum=='all' or x['stratum']==stratum or 'd'+str(x['depth'])==stratum]
                assert sub
                flags=dict(total=lambda r:True,oracle_read=lambda r:r['optimal_continue'],
                           g_stop=lambda r:r['g_action']=='.',g_false_stop=lambda r:r['g_false_stop'],
                           g_continue_when_stop=lambda r:r['g_action']!='.' and not r['optimal_continue'],
                           invalid_indep_stop=lambda r:r['bad_false_stop'],invalid_mean_stop=lambda r:r['mean_false_stop'],
                           indep_bound_failure=lambda r:r['bad_upper_fail'],mean_bound_failure=lambda r:r['mean_upper_fail'])
                for k in [0,1]:
                    name='cert'+str(k)
                    flags.update({name+'_stop':lambda r,n=name:r[n]=='-',name+'_read':lambda r,n=name:r[n]=='+',
                         name+'_undecided':lambda r,n=name:r[n]=='?',name+'_false_stop':lambda r,n=name:r[n]=='-' and r['optimal_continue'],
                         name+'_false_read':lambda r,n=name:r[n]=='+' and not r['optimal_continue'],
                         name+'_unknown_read':lambda r,n=name:r[n]=='?' and r['optimal_continue']})
                base=sum(r['audit_weight'] for r in sub)
                for kind in ['count','weight','rate']:
                    x=dict(world=w,cost=c,stratum=stratum,kind=kind)
                    for k,p in flags.items():
                        ss=[r for r in sub if p(r)]
                        y=len(ss) if kind=='count' else sum((r['audit_weight'] for r in ss),F())
                        x[k]=y/base if kind=='rate' else y
                    for k in ('cert0','cert1'):
                        assert x[k+'_false_stop']==0 and x[k+'_false_read']==0
                        assert x[k+'_stop']+x[k+'_read']+x[k+'_undecided']==x['total']
                    counts.append(x)
        for s in S:
            table=NODES[w,s];m=table.m
            for d in range(3):
                for h in generation(d):
                    u=SOL[w,s,MIN][h];v=SOL[w,s,MAX][h]
                    for k in ('Q','N','l0','l1','u0','u1'):
                        assert u[k]>=v[k]
                    # Q-Lipschitz and monotonicity follow because every eligible continuation
                    # consumes between one and r additional observations on every path.
                    dif=u['Q']-v['Q']
                    assert dif>=(MAX-MIN)*m[h] and dif<=(MAX-MIN)*m[h]*(3-d)
                    row=dict(world=w,s=s,history=h,d=d,stratum=massgroup(m[h]),mass=F(m[h],D),
                             weight=F(m[h],3*comb(4,d)*D),full_Q='+' if v['Q']>0 else '-' if u['Q']<=0 else 'sensitive',
                             full0=mark(v['l0'],u['u0']),full1=mark(v['l1'],u['u1']),
                             g_stops_all=int(u['l0']<=0),g_excluded=int(u['l0']<=0 and v['l1']>0),
                             force_excluded=int(u['u1']<0),g_miss_all=int(u['l0']<=0 and v['Q']>0),
                             lower_Q=v['Q'].string(m[h]),upper_Q=u['Q'].string(m[h]),
                             lower_cert=v['l1'].string(m[h]),upper_cert=u['u1'].string(m[h]),
                             g_max=u['l0'].string(m[h]))
                    lowhigh.append(row)
        by=[r for r in lowhigh if r['world']==w]
        for group in ['all','rare','middle','common','d0','d1','d2']:
            sub=[x for x in by if group=='all' or x['stratum']==group or 'd'+str(x['d'])==group]
            together.append(dict(world=w,group=group,n=len(sub),weight=sum(x['weight'] for x in sub),
                O_read=sum(x['full_Q']=='+' for x in sub),O_stop=sum(x['full_Q']=='-' for x in sub),
                sensitive=sum(x['full_Q']=='sensitive' for x in sub),
                C0_unknown=sum(x['full0']=='?' for x in sub),C1_unknown=sum(x['full1']=='?' for x in sub),
                C1_read=sum(x['full1']=='+' for x in sub),C1_stop=sum(x['full1']=='-' for x in sub),
                g_stops_all=sum(x['g_stops_all'] for x in sub),g_excluded=sum(x['g_excluded'] for x in sub),
                force_excluded=sum(x['force_excluded'] for x in sub),g_miss_all=sum(x['g_miss_all'] for x in sub)))
        for p in ['S','F','G','g','K','L','O']:
            lo=AGG[w,MIN,p];hi=AGG[w,MAX,p]
            tr=[next(r['tree'] for r in BYLABEL if r['world']==w and r['s']==s and r['cost']==MIN and r['policy']==p)==
                next(r['tree'] for r in BYLABEL if r['world']==w and r['s']==s and r['cost']==MAX and r['policy']==p) for s in S]
            # To avoid unproved global claims for a changing rule, evaluate each endpoint tree
            # at both prices. Only globally optimal O/K or price-invariant S/F/G automatically
            # bound the reoptimized family. The selected g/L endpoints are separately frozen.
            bycost.append(dict(world=w,policy=p,same_endpoint_tree=int(all(tr)),
              lo_tree_low_c=lo[3].string(D),lo_tree_high_c=(lo[2]-MAX*lo[0]['reads']).string(D),
              hi_tree_low_c=(hi[2]-MIN*hi[0]['reads']).string(D),hi_tree_high_c=hi[3].string(D)))
    export('summary',counts);export('interval_nodes',lowhigh);export('interval_summary',together);export('tree_cost_ranges',bycost)
def run():
    for w in W:
        for s in S:NODES[w,s]=Table(w,s)
        mean=sum((NODES[w,s].tc[START] for s in S),ZERO)
        for s in S:
            table=NODES[w,s]
            for c in prices:SOL[w,s,c]=table.solve(c,mean)
        for c in prices:
            for policy in ['S','F','G','g','K','L','O']:
                scores=[NODES[w,s].evaluate(c,SOL[w,s,c],policy) for s in S]
                world_summary(w,c,policy,scores)
            assert AGG[w,c,'K'][3]>=AGG[w,c,'F'][3] and AGG[w,c,'O'][3]>=AGG[w,c,'K'][3]
        for s in S:
            which='H' if s in W[w] else 'I'
            if (which,s) in NODES:assert NODES[w,s].atoms==NODES[which,s].atoms
    audit_summaries()
    for name,rows in [('atoms',ATOMS),('marginals',MARGINAL),('negative_controls',NEG),('nodes',LOCAL),('enclosures',PROOFS),
       ('branches',BRANCH),('policies',PC),('label_policies',BYLABEL),('leaves',LEAVES),('reach',REACH),('one_step_rises',MOVES),
       ('fixed_orders',FIXED)]:export(name,rows)
    stats=dict(version=I['version'],D=D,log_scale=K,series_terms=N,**STATS,atoms=len(ATOMS),enclosures=len(PROOFS),nodes=len(LOCAL),
               branches=len(BRANCH),policies=len(PC),leaves=len(LEAVES),visits=len(REACH),rises=len(MOVES),
               orders=len(FIXED),max_decimal_error='1e-30',max_enclosure_width='1e-45')
    print(stats)
    (OUT/'checks.json').write_text(json.dumps(stats,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':run()
