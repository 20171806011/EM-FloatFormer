"""只读复核。仅 Python 标准库。无需求解器或归档副本。
从联合概率独立重算超额。通过逐顶点增量法核验所有极大集合及解码分布。
"""
import sys, hashlib, json, time, math
from pathlib import Path
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from functools import lru_cache
if not __debug__:raise SystemExit('不要关闭断言')
P=Path(__file__).resolve().parents[1]
def read(f):return json.loads((P/f).read_bytes())
def sha(f):return hashlib.sha256((P/f).read_bytes()).hexdigest()
def fixed(f,h):assert sha(f)==h,f
def ft(v):return tuple(map(F,v))
p=read('protocol.json'); seed=read('records/freeze.json'); receipt=read('records/blind_receipt.json')
fixed('protocol.json',seed['protocol'])
fixed('records/locked.json',receipt['locked_sha256'])
for f,h in read('records/locked.json')['sha256'].items():fixed(f,h)
for k,h in seed['challenge_sha256'].items():fixed('holdout/'+k+'.json',h)
for k,h in receipt['result_sha256'].items():fixed('review/'+k+'.json',h)
assert seed['utc']<read('records/locked.json')['utc']<receipt['utc']
assert receipt['utc']<=next(z['utc'] for z in read('records/cpu_study.json')['runs'] if z['tag']=='reveal')
if (P/'SHA256SUMS').exists():
    for s in (P/'SHA256SUMS').read_text().splitlines():
        h,f=s.split('  ',1);fixed(f,h)
stats=Counter()
def rot(u):
    return [[v[(s-i)%4]/len(u) for v in u for i in range(4)] for s in range(4)]
def base(t,d=F(0)):
    z=(1-t)/4
    return [z+t,z+d,z-d,z]
def check_law(name,d):
    law=[list(ft(r)) for r in d['channel']]
    prior=ft(d['prior']);assert prior==(F(1,4),)*4
    assert all(min(r)>=0 and sum(r)==1 for r in law)
    assert F(d['reject'])==(F(3,8) if name=='cheaper_refusal' else F(7,16))
    q=list(p['score']['queries'].values())
    if name=='one_bit':q=q[:1]
    if name=='class_only':q=[[0]*4]
    assert d['queries']==q
    if name.endswith('_grid1024'):
        assert all((F(a)*1024).denominator==1 for x in d['rows'] for a in x['posterior'])
    elif name in ('B1','B2'):
        assert d['channel']==read('holdout/'+name+'.json')['P_x_given_theta']
        pairs=[]
        for idx in (0,4):
            u=[row[idx]*2 for row in law];t=(4*u[0]-1)/3;delta=u[1]-u[3]
            assert u==base(t,delta) and delta*2000 in (-3,-1,1,3)
            pairs.append((t,delta))
        assert pairs[0][0]*100 in set(range(72,75))|set(range(52,60))
        assert pairs[1][0]*100 in range(3,11)
        assert law==rot([base(*o) for o in pairs])
    else:
        hi,lo=F(3,4),F(1,16)
        if name=='near_boundary':hi=F(63,100)
        if name=='snapped':hi,lo=F(5,8),F(1,8)
        assert law==rot([base(hi)]+([] if name=='H_only' else [base(lo)]))
    ncol=len(law[0]); c=[]; r=[]
    assert ncol==len(d['rows'])
    for i,x in enumerate(d['rows']):
        hm=[law[j][i]*prior[j] for j in range(4)]
        assert sum(hm)==F(1,ncol)==F(x['mass'])
        z=tuple(a*ncol for a in hm)
        assert z==ft(x['posterior']) and x['x']==i
        cr=[];rr=[]
        for j,g in enumerate(q):
            w=sum(v*b for v,b in zip(z,g))
            t=(w,1-w,F(d['reject']))
            u=tuple(v-min(t) for v in t)
            assert t==ft(x['c'][j]) and u==ft(x['r'][j])
            cr.append(t);rr.append(u)
        c.append(cr);r.append(rr)
    assert len({tuple(x['posterior']) for x in d['rows']})==ncol
    return c,r
def maximal(adj):
    """对已读顶点保留所有极大相容子集。不假定成对相容就一定可行。"""
    fam={0}
    for i,links in enumerate(adj):
        temp=fam|{(1<<i)|(x&links) for x in fam}
        best=[]
        for z in sorted(temp,key=int.bit_count,reverse=True):
            if not any(z&b==z for b in best):best.append(z)
        fam=set(best)
    return fam
def verifier(d):
    name=d['name']
    c,r=check_law(name,d)
    m=len(c);qn=len(c[0])
    @lru_cache(None)
    def score(x,b,act):
        assert len(act)==3 and sum(act)==1 and min(act)>=0
        return sum(a*b for a,b in zip(act,r[x][b]))
    def clean(dec,scale=1):
        return [[tuple(F(a)/scale for a in z) for z in row] for row in dec]
    def value(w,dec,avg):
        vals=[max(score(x,b,act) for b,act in enumerate(row)) for x,row in zip(w,dec)]
        assert len(w)==len(dec) and all(len(row)==qn for row in dec)
        return sum(vals)/len(w) if avg else max(vals)
    def audit(rule,words,t):
        dec=[clean(a) for a in t['decoder']]
        assert len(words)==len(t['encoding'])
        assert set(t['encoding'])==set(range(len(dec)))
        hist=Counter();peak=F(-1); ave=F(-1); total=F(); ref=F(); raw=F(); cnt=0
        for w,k in zip(words,t['encoding']):
            a=dec[k]
            assert len(a)==len(w) and all(len(row)==qn for row in a)
            for qs in product(range(qn),repeat=len(w)):
                vals=[score(x,b,row[b]) for x,b,row in zip(w,qs,a)]
                mean=sum(vals)/len(w)
                assert all(type(z)==F for z in vals)
                peak=max(peak,max(vals));ave=max(ave,mean);total+=mean
                raw+=mean+sum(min(c[x][b]) for x,b in zip(w,qs))/len(w)
                ref+=sum(row[b][2] for b,row in zip(qs,a))/len(w)
                hist.update([str(mean)] if rule=='avg2' else map(str,vals));cnt+=1
        v=t['audit']; z=ave if rule=='avg2' else peak
        assert (z,peak,ave,total/cnt,raw/cnt,ref/cnt)==tuple(F(v[k]) for k in
               ('worst','worst_position','worst_mean','prior_mean_excess','prior_mean_raw','prior_refuse_rate'))
        assert hist==v['histogram'] and sum(hist.values())==v['scalar_denominator']
        act=v['attainment'];w=tuple(act['word']);i=words.index(w);k=t['encoding'][i]
        assert act['z']==k and value(w,dec[k],rule=='avg2')==z
        assert ft(act['excess'])==tuple(score(x,b,row[b]) for x,b,row in zip(w,act['queries'],dec[k]))
        stats['scored_scalars_rechecking_replays_included']+=sum(hist.values())
        return z
    sep={(x,y):max(min(a+b for a,b in zip(t,s)) for t,s in zip(r[x],r[y]))/2 for x in range(m) for y in range(m)}
    review=read('review/'+name+'.json') if name in ('main','H_only','B1','B2') else None
    gates=['1/4'] if name in ('snapped','near_boundary') else ['1/4','7/24']
    assert [(t['D'],t['rule']) for t in d['checks']]==list(product(gates,('single','pos2','avg2')))
    for ti,t in enumerate(d['checks']):
        D=F(t['D']); rule=t['rule']; avg=rule=='avg2'
        n=1 if rule=='single' else 2
        words=list(product(range(m),repeat=n));N=len(words)
        assert t['N']==N and t['K']==len(t['decoder'])==len(t['clique'])
        assert t['bits']==(t['K']-1).bit_length()
        assert audit(rule,words,t)<=D
        adj=[0]*N; edges=0
        for i,j in combinations(range(N),2):
            val=[sep[x,y] for x,y in zip(words[i],words[j])]
            if (sum(val)/n if avg else max(val))<=D:
                adj[i]|=1<<j;adj[j]|=1<<i
            else:edges+=1
        mm=maximal(adj)
        assert mm=={int(f['word_mask'],16) for f in t['family']}
        assert len(mm)==len(t['family'])
        for f in t['family']:
            mask=int(f['word_mask'],16); policy=clean(f['decoder'])
            assert mask.bit_count()==f['size']
            assert max(value(w,policy,avg) for k,w in enumerate(words) if (mask>>k)&1)==F(f['worst'])<=D
            stats['maximal_policy_checks']+=1
        alpha=max(v.bit_count() for v in mm)
        assert alpha==t['alpha'] and (N+alpha-1)//alpha==t['coarse']
        core=sum(1<<i for i,w in enumerate(words) if max(w)<4)
        cap=max((v&core).bit_count() for v in mm)
        assert core.bit_count()==t['core_size'] and cap==t['core_cap'] and t['K']==t['core_count']==(core.bit_count()+cap-1)//cap
        for B in p['candidate_capacity_labels']:
            assert t['candidates'][str(B)]==('uniform_exclusion' if B<t['coarse'] else 'extra_exclusion' if B<t['K'] else 'lookup_feasible')
        assert list(combinations(t['clique'],2))==[(f['u'],f['v']) for f in t['pair_proofs']]
        assert len(set(map(tuple,t['clique'])))==t['K'] and all(tuple(x) in words for x in t['clique'])
        for proof in t['pair_proofs']+t['core_proofs']:
            vals=[min(a+b for a,b in zip(r[x][b],r[y][b]))/2 for x,y,b in zip(proof['u'],proof['v'],proof['q'])]
            assert tuple(vals)==ft(proof['site_lb'])
            assert (sum(vals)/len(vals) if avg else max(vals))==F(proof['lower'])>D
        if review:
            rev=review['checks'][ti]
            assert edges==rev['edges'] and mm=={int(g['mask'],16) for g in rev['family']}
            assert all(t[k]==rev[k] for k in ('K','alpha','coarse','rule','D','N'))
            assert len(rev['solution_family_indices'])==t['K']
            union=0
            for idx in rev['solution_family_indices']:union|=int(rev['family'][idx]['mask'],16)
            assert union==(1<<N)-1
            for g in rev['family']:
                b=int(g['mask'],16);pol=clean(g['policy_12'],12)
                assert max(value(w,pol,avg) for k,w in enumerate(words) if b>>k&1)<=D
                stats['independent_witnesses']+=1
        if 'grid' in d:
            gp=d['grid']; gr=gp['result']; gt=gr['checks'][ti]; bound=F(gp['bound'])
            assert max(sum(abs(a-b) for a,b in zip(ft(a1['posterior']),ft(a2['posterior']))) for a1,a2 in zip(d['rows'],gr['rows']))==bound==2*F(gp['TV'])
            assert all(F(e['lower'])-D>bound for e in t['pair_proofs']+t['core_proofs'])
            assert F(t['audit']['worst'])+bound<=D and all(F(z['worst'])+bound<=D for z in t['family'])
            assert t['K']==gt['K'] and t['alpha']==gt['alpha'] and all(t['grid_checks'].values())
            assert F(gp['exact_max_delta_r'])==max(abs(a-b) for u,v in zip(d['rows'],gr['rows']) for a0,b0 in zip(u['r'],v['r']) for a,b in zip(ft(a0),ft(b0)))<=bound
            for u,v in zip(d['rows'][::4],gr['rows'][::4]):
                scaled=[1024*z for z in ft(u['posterior'])]
                jumps=1024-sum(map(int,scaled))
                order=sorted(range(4),key=lambda j: (-(scaled[j]%1),j))
                assert tuple(F(int(z)+(j in order[:jumps]),1024) for j,z in enumerate(scaled))==ft(v['posterior'])
        stats['threshold_rule_cells']+=1
    if 'grid' in d:verifier(d['grid']['result'])
    if name=='main':
        z=read('results/frontier.json')
        expected={'single':['5/16']*3+['5/176','0','0'],'pos2':['5/16']*5+['5/176'],'avg2':['5/16']*3+['15/88','5/32','5/176']}
        for rule,u in z['frontier'].items():
            assert [v['risk'] for v in u]==expected[rule] and [v['labels'] for v in u]==p['candidate_capacity_labels']
            for v in u:
                witness=z['constructive'][v['policy']]
                ww=list(product(range(m),repeat=1 if rule=='single' else 2))
                assert len(witness['decoder'])==v['used']<=v['labels']
                assert audit(rule,ww,witness)==F(v['risk'])
                stats['risk_curve_entries']+=1
        # The two first bits use four labels, but the two diagonal words collide.
        f=lambda w:tuple((x%4)//2 for x in w)
        assert len({f(w) for w in product(range(8),repeat=2)})==4
        assert f((0,0))==f((1,1)) and sep[0,1]==F(5,16)
        assert sum(sum(row[2] for row in block) for block in r)/(m*qn)==F(5,32)
    print(name,'OK')
for nm in ['main','B1','B2','H_only','one_bit','class_only','cheaper_refusal','near_boundary','snapped']:
    data=read('results/'+nm+'.json')
    inp=read('inputs/'+nm+'.json')
    assert data['channel']==inp['P_x_given_theta'] and all(data[k]==inp[k] for k in ('prior','queries','reject'))
    verifier(data)
a,b=[F(read('results/'+s+'.json')['rows'][0]['posterior'][0]) for s in ['B1','B2']]
assert min(a,b)<F(3,4)<max(a,b)
print('All checks complete',dict(stats))
print('CPU',time.process_time())
