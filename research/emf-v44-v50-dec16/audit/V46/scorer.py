import re,json
from collections import Counter,defaultdict
from itertools import product,permutations
def require(p,m):
 if not p:raise ValueError(m)
def normal(s,kind):
 if not isinstance(s,str):return 'INVALID'
 s=s.strip(' \r\n\t\v\f')
 if s.endswith('.'):s=s[:-1]
 if kind=='bind':return s if s in ('P','Q','ABSENT') else 'INVALID'
 return s if re.fullmatch(r'NONE|R(?:[0-5][0-9]|6[0-3])',s) else 'INVALID'
def bind_answer(h,j):
 return 'P' if h[0]==j else 'Q' if h[1]==j else 'ABSENT'
def index(rr,key,n):
 d={key(x):x for x in rr}
 require(len(d)==len(rr)==n,'unique keyed roster')
 return d
def content(truth,output,Cequiv):
 t=index(truth,lambda r:r['uid'],36);G=defaultdict(dict)
 for uid,r in t.items():
  h=tuple(r['history']);j=r['ref_symbol'];k=(h,j)
  require(k not in G[r['root']], 'duplicate logical cell')
  require(r['answer']==bind_answer(h,j),'truth disagreement')
  G[r['root']][k]=uid
 require(len(G)==2,'two roots')
 roster=set(product(permutations(range(3),2),range(3)))
 for g in G.values():
  require(g.keys()==roster,'all permutations')
  for j in range(3):
   require(len({t[u]['ref_sha'] for (h,a),u in g.items() if a==j})==1,'same reference bytes')
  for h in permutations(range(3),2):
   require(len({t[u]['main_sha'] for (a,j),u in g.items() if a==h})==1,'same main bytes')
 f=index([r for r in output if r['arm']=='F'],lambda r:r['uid'],36)
 n=index([r for r in output if r['arm']=='N'],lambda r:r['uid'],36)
 c=index([r for r in output if r['arm']=='C'],lambda r:r['uid'],6)
 require(f.keys()==n.keys()==t.keys() and c.keys()<=t.keys() and len(output)==78,'content branch roster')
 require(Cequiv.keys()==t.keys(),'full C equivalence roster')
 out={}
 for root,g in G.items():
  reps={t[u]['ref_symbol']:u for u in c if t[u]['root']==root}
  require(reps.keys()=={0,1,2},'C representative')
  for (h,j),u in g.items():require(Cequiv[reps[j]]==Cequiv[u],'C incomplete bytes')
  by={}
  for label,arm in [('F',f),('N',n),('C',c)]:
   q=Counter()
   for (h,j),u in g.items():
    s=normal(arm[reps[j] if label=='C' else u]['raw'],'bind');a=bind_answer(h,j)
    q['n']+=1;q['correct']+=s==a;q['invalid']+=s=='INVALID';q[a+'_correct']+=s==a;q[a+'_n']+=1
   by[label]=dict(q)
  require(by['C']['correct'] in (0,2,4,6),'C control even ceiling')
  out[root]=by
 return out
def address(truth,output):
 t=index(truth,lambda r:r['uid'],6);G=defaultdict(dict)
 for u,r in t.items():
  G[r['root']][r['layout']]=r
 require(len(G)==2 and all(g.keys()=={0,1,2} for g in G.values()),'address roster')
 require({tuple(g[0]['slot_order']) for g in G.values()}=={('P','Q'),('Q','P')},'slot counterbalance')
 o=index(output,lambda r:(r['uid'],r['arm'],r['forced_z']),36)
 require(set(o)==set(product(t,('plain','clock'),('P','Q','ABSENT'))),'all forced choices')
 result={}
 for arm in ('plain','clock'):
  q=Counter();support=Counter()
  for g in G.values():
   track={}
   for l,r in g.items():
    so=r['slot_order'];require(so==g[0]['slot_order'],'slot order drift')
    table=dict(zip(so,[('R12','R38'),('R19','R38'),('R12','R51')][l]))
    for z in ('P','Q','ABSENT'):
     a=table.get(z,'NONE');b=normal(o[r['uid'],arm,z]['raw'],'address')
     q['n']+=1;q['correct']+=a==b;q['invalid']+=b=='INVALID';q[z+'_correct']+=a==b;q[z+'_n']+=1
     track[l,z]=(a,b);support[b]+=1
   for l,z in product((1,2),('P','Q','ABSENT')):
    a,b=track[0,z];c,d=track[l,z]
    tag='fixed' if a==c else 'moved'
    q[tag+'_correct']+=a==b and c==d;q[tag+'_n']+=1
  result[arm]=dict(overall=q,support=support)
 return result

def gate(text,expected,adr,ct):
 t=index(text,lambda x:x['uid'],6)
 require(t.keys()==expected.keys() and Counter(expected.values())=={'P':2,'Q':2,'ABSENT':2},'text roster')
 numer=sum(normal(t[k]['raw'],'bind')==a for k,a in expected.items())
 clock=adr['clock']['overall']['correct']==18
 near=all(g['N']['correct']==18 for g in ct.values())
 far=all(g['F']['correct']==18 for g in ct.values())
 far_low=all(g['F']['correct']<=12 for g in ct.values())
 clean=all(g['C']['correct']<=6 for g in ct.values())
 return dict(text=numer,clock=clock,near=near,far=far,far_low=far_low,clean=clean,
  paired_near_rescue=numer==6 and near and far_low and clean,
  authorize_precommitted_closed_loop=numer==6 and clock and near and clean)

