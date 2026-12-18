from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import comb
import json
P=json.loads(Path(__file__).with_name('PLAN.json').read_text())
N=P['roots']; Q=2**16; arms=('raw','evidence','native')
A=F(P['familywise_alpha'])/10
@lru_cache(None)
def tail(n,k,x):
    z=sum(comb(n,j)*x**j*(Q-x)**(n-j) for j in range(k,n+1))
    return F(z,Q**n)
@lru_cache(None)
def L(k):
    if k==0:return F(0)
    a,b=0,Q
    while b-a>1:
        mid=(a+b)//2
        if tail(N,k,mid)<=A:a=mid
        else:b=mid
    return F(a,Q)
def ci(k):return L(k),1-L(N-k)
def contrast(x,y):
    pos=sum(a>b for a,b in zip(x,y));neg=sum(b>a for a,b in zip(x,y))
    p,q=ci(pos),ci(neg)
    n=pos+neg
    sig=F(sum(comb(n,j) for j in range(pos,n+1)),2**n)
    return (p[0]-q[1],p[1]-q[0]),(pos,neg),sig
def judge(rows,truth):
    if (len(rows)!=N or len({r['block'] for r in rows})!=N or len({r['id'] for r in rows})!=N
        or any(r['declared_pass'] is not True for r in rows)):
        return dict(code='INVALID_PANEL')
    X={arm:[] for arm in arms}
    for r in rows:
        t=truth.get(r['id'])
        if (t not in ((-1,1),(1,-1)) or set(r['ans'])!=set(arms) or set(r['cost'])!=set(arms)
            or any(len(r['ans'][a])!=2 or any(z not in (-1,1,None) for z in r['ans'][a])
                   or type(r['cost'][a]) is not int or not 0<=r['cost'][a]<=P['total_paid_caps_per_root'][a] for a in arms)):
            return dict(code='INVALID_PANEL')
        for a in arms:X[a].append(int(tuple(r['ans'][a])==t))
    raw=ci(sum(X['raw']))
    re,D1,g1=contrast(X['raw'],X['evidence'])
    en,D2,g2=contrast(X['evidence'],X['native'])
    tau,eq,gap=map(F,[P['raw_min'],P['equivalence_margin'],P['gap_margin']])
    if raw[1]<tau:code='RAW_NO_COVERAGE'
    elif raw[0]<tau:code='INSUFFICIENT'
    elif re[0]>gap:code='ARM_GAP'
    elif re[0]>-eq and re[1]<eq and en[0]>gap:code='NATIVE_UNDERUSE_ON_PANEL'
    else:code='INSUFFICIENT'
    return dict(code=code,passed_by_arm={a:sum(X[a]) for a in arms},
        raw_ci=list(map(float,raw)),re_ci=list(map(float,re)),en_ci=list(map(float,en)),
        paired_discordances=[D1,D2],equality_diagnostic=[str(g1),str(g2)])
def fixture(name):
    if name=='raw_no_coverage':fail=[set(range(64))]*3
    elif name=='reader_gap':fail=[set(),set(range(48)),set(range(48))]
    elif name=='underuse':fail=[set(),set(),set(range(48))]
    elif name.startswith('same_marginal'):
        fail=[set(range(8)),set(range(8)) if name.endswith('aligned') else set(range(8,16)),set(range(60))]
    else:fail=[set()]*3
    truth={i:(-1,1) if i%2 else (1,-1) for i in range(N)}
    public=[dict(id=i,refs=(10*i+3,10*i+9)) for i in range(N)]
    assert all(set(r)=={'id','refs'} for r in public)
    rows=[]
    for ticket in public:
        i=ticket['id'];v=truth[i] # fixture generator only, not any actual decoder
        answers={a:(v if i not in s else (v[0],None)) for a,s in zip(arms,fail)}
        rows.append(dict(id=i,block=i,declared_pass=True,ans=answers,cost=P['total_paid_caps_per_root'].copy()))
    if name=='missing_reference':rows[-1]['ans']['evidence']=[1]
    if name=='reused_block':rows[-1]['block']=0
    if name=='over_budget':rows[-1]['cost']['native']+=1
    if name=='missing_arm':del rows[-1]['ans']['raw']
    if name=='reused_root':rows[-1]['id']=0
    if name=='negative_cost':rows[-1]['cost']['evidence']=-1
    return rows,truth
if __name__=='__main__':
    out={name:judge(*fixture(name)) for name in P['expected']}
    for n,e in P['expected'].items():assert out[n]['code']==e,(n,out[n])
    assert out['same_marginal_aligned']['passed_by_arm']==out['same_marginal_discordant']['passed_by_arm']
    print(json.dumps(dict(panels=out,independent_synthetic_roots_per_panel=N,
      confidence_family=1-float(F(P['familywise_alpha'])),paid_caps_per_root=P['total_paid_caps_per_root'],
      actual_native_or_physical_operations=0),indent=2))
