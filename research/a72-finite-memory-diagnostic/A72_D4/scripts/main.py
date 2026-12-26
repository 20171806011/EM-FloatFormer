"""主证书 A。直接构造查询策略和冲突打包，不调用图算法或线性规划。
python3 -IB scripts/main.py primary|blind
"""
import hashlib,json,sys,math
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
from functools import lru_cache
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'scripts'))
from score import costs,degenerate,score
if not __debug__:raise SystemExit('Do not turn off assertions.')
pr=json.loads((root/'protocol.json').read_text())
settings=pr['score']
ALL=list(settings['queries'].values())
R=F(settings['refuse'])
D0=F(settings['primary_gate'])
labels=pr['candidate_capacity_labels']
def dump(obj):return json.dumps(obj,sort_keys=True,ensure_ascii=False,indent=2,default=str)+'\n'
def put(path,obj):
    (root/path).write_text(dump(obj),encoding='utf-8')
def synthetic(*tiers):
    bases=[]
    for t,d in tiers:
        t=F(t);d=F(d);a=(1-t)/4
        bases.append([a+t,a+d,a-d,a])
    return rotate(bases)
def rotate(bases):
    return [[u[(k-i)%4]/len(bases) for u in bases for i in range(4)] for k in range(4)]
def nearest(law,M=1024):
    g=len(law[0])//4
    bases=[[v[4*i]*g for v in law] for i in range(g)]
    assert rotate(bases)==law
    ans=[]
    for u in bases:
        a=[int(M*v) for v in u]; count=M-sum(a)
        ix=sorted(range(4),key=lambda j:(a[j]-M*u[j],j))
        for j in ix[:count]:a[j]+=1
        ans.append([F(v,M) for v in a])
    return rotate(ans)

def coarsemask(rows):
    return max(r[2] for x in rows for r in x['r'])
def combs(data,n):
    return list(product(data,repeat=n))
def lower_pair(rows,u,v,avg):
    """选一共同问题。任意策略至少在这对词之一承担给出的期望超额。"""
    a=[];ch=[]
    for x,y in zip(u,v):
        val,j=max((min((b+c)/2 for b,c in zip(r,s)),j)
                  for j,(r,s) in enumerate(zip(rows[x]['r'],rows[y]['r'])))
        a.append(val);ch.append(j)
    return {'u':u,'v':v,'q':ch,'site_lb':a,'lower':sum(a)/len(u) if avg else max(a)}
def dot(row,act):return sum(v*w for v,w in zip(row,act))
def upper_of(rows,S,policy,avg):
    mx=F(0)
    for w in S:
        v=[max(dot(t,a) for t,a in zip(rows[x]['r'],slot)) for x,slot in zip(w,policy)]
        mx=max(mx,sum(v)/len(v) if avg else max(v))
    return mx
def mask(indices):
    return hex(sum(1<<i for i in indices))
def compose(rows,qs,D,rule):
    n=1 if rule=='single' else 2;avg=rule=='avg2'
    m=len(rows); words=combs(range(m),n); N=len(words)
    profiles=[tuple(v[x%4] for v in qs) for x in range(m)]
    seq=list(dict.fromkeys(profiles[:4]))
    reps=[profiles.index(p) for p in seq]
    nc=len(seq); profile=[seq.index(p) for p in profiles]
    assert all(profile[:4].count(j)*nc==4 for j in range(nc))
    refuse=degenerate(2); reject=[refuse for _ in qs]
    def policy(j,p=F(1)):
        return [tuple(p*b+(1-p)*a for a,b in zip(refuse,degenerate(bit))) for bit in seq[j]]
    constant=coarsemask(rows)<=D
    if constant or nc==1:
        unit=[reject if constant else policy(0) for _ in range(n)]
        core=[(0,)*n]; codes=[0]*N; decode=[unit]; fac=[(list(range(N)),unit)]
    else:
        # The first four rows are the designated strong core, remaining rows are weak.
        if avg:
            core=[(i,i) for i in reps]
            codes=[profile[w[0]] for w in words]
            decode=[[policy(j),reject] for j in range(nc)]
            fac=[]
            for i in range(2):
                for j in range(nc):
                    idx=[k for k,w in enumerate(words) if max(w)>=4 or profile[w[i]]==j]
                    dec=[reject,reject];dec[i]=policy(j,F(5,12))
                    fac.append((idx,dec))
        else:
            core=combs(reps,n)
            patterns=combs(range(nc),n)
            codes=[patterns.index(tuple(profile[x] for x in w)) for w in words]
            decode=[[policy(j) for j in p] for p in patterns]
            fac=[([k for k,w in enumerate(words)
                   if all(x>=4 or profile[x]==j for x,j in zip(w,p))],table)
                 for p,table in zip(patterns,decode)]
    proofs=[lower_pair(rows,u,v,avg) for u,v in combinations(core,2)]
    assert all(z['lower']>D for z in proofs)
    K=len(core); assert K==len(decode)
    aud=score(rows,rule,codes,decode)
    assert aud['worst']<=D
    family=[]
    for idx,dec in fac:
        worst=upper_of(rows,[words[t] for t in idx],dec,avg)
        assert worst<=D
        family.append(dict(word_mask=mask(idx),size=len(idx),decoder=dec,worst=worst))
    # Every set outside the proposed downward closure must contain a forbidden pair.
    # Positionwise: at most one strong profile per coordinate.
    # Average: on H x H, a feasible subset of profile pairs lies in one row or column.
    # Verify every strong-profile difference, not just the selected clique.
    sep=[]
    if K>1:
        for i,j in combinations(range(4),2):
            if profile[i]!=profile[j]:
                a=lower_pair(rows,(i,),(j,),False)
                assert a['lower']>D
                sep.append(a)
        alpha=N-16+16//nc if avg else (m-4+4//nc)**n
        core_cap=4**n//K
    else:
        alpha=N;core_cap=4**n
    assert all(z['size']==alpha for z in family)
    assert all(sum(max(words[i])<4 for i in idx)==core_cap for idx,_ in fac)
    assert 4**n==K*core_cap
    count=(N+alpha-1)//alpha
    verdicts={str(B):("uniform_exclusion" if B<count else "extra_exclusion" if B<K else "lookup_feasible") for B in labels}
    return dict(rule=rule,D=D,N=N,alpha=alpha,coarse=count,core_size=4**n,
                core_cap=core_cap,core_count=K,K=K,bits=(K-1).bit_length(),
                clique=core,pair_proofs=proofs,core_proofs=sep,
                lower=min((x['lower'] for x in proofs),default=None),family=family,
                encoding=codes,decoder=decode,audit=aud,candidates=verdicts)
def scenario(name,law,qs=ALL,reject=R,gates=None,grid=False):
    if gates is None:gates=settings['gates']
    assert len(law[0]) in (4,8)
    tab=costs(law,pr['source']['prior'],qs,reject)
    assert sum(x['mass'] for x in tab)==1
    assert all(x['mass']==F(1,len(tab)) for x in tab)
    trials=[compose(tab,qs,F(D),rule) for D in gates for rule in settings['rules']]
    result=dict(name=name,channel=law,queries=qs,reject=reject,prior=pr['source']['prior'],rows=tab,checks=trials)
    if grid:
        near=nearest(law)
        qresult=scenario(name+'_grid1024',near,qs,reject,gates,False)
        qtab=qresult['rows']
        tv=max(sum(abs(a-b) for a,b in zip(u['posterior'],v['posterior']))/2 for u,v in zip(tab,qtab))
        delta=max(abs(a-b) for x,y in zip(tab,qtab) for r,s in zip(x['r'],y['r']) for a,b in zip(r,s))
        assert delta<=2*tv
        result['grid']={'denominator':1024,'TV':tv,'bound':2*tv,'exact_max_delta_r':delta,'result':qresult}
        for test,qtest in zip(trials,qresult['checks']):
            D=test['D']; is_lower=test['lower'] is None or test['lower']-D>2*tv
            is_upper=D-test['audit']['worst']>=2*tv
            is_cap=D-max(z['worst'] for z in test['family'])>=2*tv
            is_sep=all(a['lower']-D>2*tv for a in test['core_proofs'])
            test['grid_checks']=dict(lower=is_lower,upper=is_upper,cap=is_cap and is_sep,
                                      same_K_alpha=(test['K'],test['alpha'])==(qtest['K'],qtest['alpha']))
    return result

def save(name,law,**kwargs):
    d=scenario(name,law,**kwargs)
    put('inputs/'+name+'.json',dict(P_x_given_theta=law,prior=d['prior'],queries=d['queries'],reject=d['reject']))
    put('results/'+name+'.json',d)
    print(name,[(str(t['D']),t['rule'],t['K'],t['alpha'],t['coarse'],str(t['audit']['worst'])) for t in d['checks']])
def primary():
    a=pr['source']['primary']
    base=synthetic(a['H'],a['L'])
    save('main',base,grid=True)
    save('H_only',synthetic(a['H']))
    save('class_only',base,qs=[[0]*4])
    save('one_bit',base,qs=ALL[:1])
    save('cheaper_refusal',base,reject=F(3,8))
    t=F(63,100);l=F(a['L'][0])
    round8=lambda x:F(int(8*x+F(1,2)),8)
    save('near_boundary',synthetic((t,0),(l,0)),gates=[str(D0)])
    save('snapped',synthetic((round8(t),0),(round8(l),0)),gates=[str(D0)])
def reveal():
    log=json.loads((root/'records/freeze.json').read_text())
    for name,h in log['challenge_sha256'].items():
        src=(root/'holdout'/(name+'.json')).read_bytes()
        assert hashlib.sha256(src).hexdigest()==h
        law=[list(map(F,row)) for row in json.loads(src)['P_x_given_theta']]
        save(name,law,grid=True)
if __name__=='__main__':
    assert len(sys.argv)==2
    {'primary':primary,'blind':reveal}[sys.argv[1]]()
