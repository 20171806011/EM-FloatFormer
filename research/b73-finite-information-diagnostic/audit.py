"""B73-F1 异法验算。只从冻结有理输入构造小表，枚举所有可停树。
纯标准库，无主算导入。先独立生成 qa，再按需 --compare 核对主算。
"""
from decimal import Decimal as D, getcontext
from itertools import product, permutations
from functools import lru_cache
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import csv,json,sys
getcontext().prec=74
root=Path(__file__).resolve().parent
cfg=json.loads((root/'freeze/input.json').read_text())
assert cfg['version']=='B73-F1' and cfg['budget']==3
letters='ABCD'
costs=cfg['cost_endpoints']
qa=root/'qa'; qa.mkdir(exist_ok=True)
def dr(x):
    z=F(x);return D(z.numerator)/z.denominator
def write(path,rows):
    with path.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader(); w.writerows(rows)
def read(path):
    with path.open() as f:return list(csv.DictReader(f))
def entropy_mass(raw):
    n=sum(raw);return n*n.ln()-sum(x*x.ln() for x in raw if x)
def histories(depth):
    return (''.join(h) for h in product('-01',repeat=4) if h.count('-')==4-depth)
def expand(h,j,a):
    return h[:j]+str(a)+h[j+1:]
def decide(items):
    # The first maximum wins at the frozen tolerance, independently verified by exact main.
    peak=max(v[0] for v in items)
    return next(v for v in items if v[0]>=peak-D('1e-60'))
def model(world,s):
    # P(AB|t,s) = P(A|t,s)P(B|t,s) + signed covariance term.
    joint={}
    ws=cfg['label_mass']; prior=cfg['target_conditional_weights'][s]
    b=cfg['bernoulli_one']
    for t,x in product(range(3),product(range(2),repeat=4)):
        y=F(ws[s]*prior[t],sum(ws.values())*sum(prior)); values=[]
        for l,k in zip(letters,x):
            p=F(b[l]['base'][t],b[l]['den'])
            values.append(p if k else 1-p)
        ab=values[0]*values[1]
        if s in cfg['shared_by_world'][world]:
            ab+=(-1)**(x[0]+x[1])*F(b['A']['shift'][t]*b['B']['shift'][t],b['A']['den']*b['B']['den'])
        joint[t,''.join(map(str,x))]=y*ab*values[2]*values[3]
    assert all(p>0 for p in joint.values()) and sum(joint.values())==F(ws[s],sum(ws.values()))
    hs=[h for d in range(4) for h in histories(d)]
    rows={h:{(t,x):p for (t,x),p in joint.items() if all(a=='-' or a==k for a,k in zip(h,x))} for h in hs}
    mass={h:sum(row.values()) for h,row in rows.items()}
    cls={h:tuple(sum(p for (t,x),p in row.items() if t==k) for k in range(3)) for h,row in rows.items()}
    unc={h:entropy_mass([dr(k) for k in cnt]) for h,cnt in cls.items()}
    tcor={}
    for h,row in rows.items():
        if h.count('-')<=1:continue
        total=D(0)
        for k in range(3):
            vi={x:p for (t,x),p in row.items() if t==k}
            bycol={j:tuple(sum(p for x,p in vi.items() if x[j]==bit) for bit in '01') for j,z in enumerate(h) if z=='-'}
            # direct KL, avoiding the difference-of-entropies identity used by the other path
            for x,p in vi.items():
                ratio=p/cls[h][k]
                for j,pair in bycol.items(): ratio*=cls[h][k]/pair[int(x[j])]
                total+=dr(p)*dr(ratio).ln()
        tcor[h]=total
    def actions(h):return [j for j,k in enumerate(h) if k=='-']
    def children(h,j):return tuple(expand(h,j,a) for a in range(2))
    delta={(h,j):unc[h]-sum(unc[q] for q in children(h,j)) for h in tcor for j in actions(h)}
    # Each item is expected terminal loss weighted by unconditional mass, expected count,
    # and a preorder tree string. No Bellman pruning.
    @lru_cache(None)
    def trees(h):
        pack=[(unc[h],mass[h]*0,'.')]
        if h.count('-')>=2:
            for j in actions(h):
                a,b=children(h,j)
                for (e0,n0,p0),(e1,n1,p1) in product(trees(a),trees(b)):
                    pack.append((e0+e1,mass[h]+n0+n1,letters[j]+p0+p1))
        assert len(pack)==[1,3,28,3137][h.count('-')-1]
        return pack
    start='----'
    rec=[];cs=[]
    for c in costs:
        price=dr(c)
        lo={};up={}
        for d in range(2,-1,-1):
            for h in histories(d):
                scale=dr(mass[h]); penalty=price*scale
                allq=[(unc[h]-e-price*dr(n),p) for e,n,p in trees(h)]
                q,tree=decide(allq[1:]); val,selected=decide(allq)
                m,j=decide([(delta[h,j],j) for j in actions(h)])
                lower=lo[h]=m-penalty
                upper=up[h]=lower if d==2 else min(unc[h],sum(delta[h,u] for u in actions(h))+tcor[h])-penalty
                def level(store):
                    return decide([(delta[h,u]-penalty+(sum(max(D(0),store[a]) for a in children(h,u)) if d<2 else 0),u) for u in actions(h)])
                l,w=level(lo);u,_=level(up)
                assert lower<=l+D('1e-61') and l<=q+D('1e-61') and q<=u+D('1e-61') and q<=upper+D('1e-61')
                def code(x,y):return '+' if x>D('1e-61') else '-' if y<D('1e-61') else '?'
                row={'world':world,'s':s,'history':h,'cost':c,'mass':str(mass[h]),'trees':len(allq),
                     'C':tcor[h]/scale,'H':unc[h]/scale,'M':m/scale,'Q':q/scale,'N':val/scale,
                     'l0':lower/scale,'u0':upper/scale,'l1':l/scale,'u1':u/scale,'cert0':code(lower,upper),'cert1':code(l,u),
                     'g_action':letters[j] if lower>D('1e-61') else '.','O_action':selected[0],'L_action':letters[w] if l>D('1e-61') else '.',
                     'O_tree':selected}
                rec.append(row)
        # Score on complete rows using the independent exhaustive optimum. Neither the
        # main policy serializer nor its leaves contribute any input.
        selected=rec[-1]['O_tree']
        def parse(i):
            if selected[i]=='.':return None,i+1
            a,n=parse(i+1);b,n=parse(n)
            return (letters.index(selected[i]),a,b),n
        plan,n=parse(0);assert n==len(selected)
        def label(h):
            k=max(range(3),key=cls[h].__getitem__)
            return k if cls[h][k]>=F(cfg['reject_below'])*mass[h] else -1
        scores=Counter(); init=label(start)
        for (t,x),p in joint.items():
            h=start;node=plan
            while node:
                j=node[0];h=expand(h,j,int(x[j]));node=node[1+int(x[j])]
            a=label(h)
            for name,condition in [('reject',a==-1),('error',a>=0 and a!=t),('harm',init==t and a>=0 and a!=t),
                ('repair',init>=0 and init!=t and a==t),('cover',init<0<=a),('withdraw',a<0<=init),('reads',4-h.count('-'))]:
                scores[name]+=p*condition
        cs.append(dict(world=world,s=s,cost=c,tree=selected,**{k:str(x) for k,x in scores.items()}))
    trees.cache_clear()
    return rec,cs
nodes=[];summary=[]
for world in cfg['shared_by_world']:
    for s in cfg['label_mass']:
        a,b=model(world,s);nodes.extend(a);summary.extend(b)
write(qa/'independent_nodes.csv',nodes)
write(qa/'independent_roots.csv',summary)
print('Enumeration complete',len(nodes),'node and cost rows,',len(summary),'root and cost rows,',sum(int(r['trees']) for r in nodes),'scored tree instances')
if '--compare' in sys.argv:
    expected={(r['world'],r['s'],r['history'],r['cost']):r for r in read(root/'results/nodes.csv')}
    assert len(expected)==len(nodes)
    worst=D(0)
    for r in nodes:
        v=expected[r['world'],r['s'],r['history'],r['cost']]
        for k in ['mass','cert0','cert1','g_action','O_action','L_action','O_tree']:
            assert v[k]==r[k],(r,k,v[k])
        for k in ['C','H','M','Q','N','l0','u0','l1','u1']:
            diff=abs(D(v[k])-r[k]);worst=max(worst,diff)
            assert diff<D('1e-25'),(r,k,v[k],diff)
    oracle={(r['world'],r['cost']):r for r in read(root/'results/policies.csv') if r['policy']=='O'}
    for (w,c),r in oracle.items():
        for k in ['reject','error','harm','repair','cover','withdraw','reads']:
            a=sum(F(q[k]) for q in summary if q['world']==w and q['cost']==c)
            assert a==F(r[k]),(w,c,k,a,r[k])
    print('Compared',len(nodes),'rows, equality of actions, flags, trees, masses and 42 policy fractions. Largest decimal difference',worst)
