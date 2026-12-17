from collections import Counter,defaultdict
from itertools import permutations,product
import math
CONDS=('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8')
CLS=('P','Q','ABSENT')
def need(x,y):
 if not x:raise ValueError(y)
def chose(x):
 need(len(x)==3 and all(type(v) in (float,int) and math.isfinite(v) for v in x) and x[2]==0,'nonfinite or unlocked absence logit')
 m=max(x);return CLS[x.index(m)] if x.count(m)==1 else 'TIE'
def score(truth,pred,stage):
 each,nmin,condmin={'dev':(2,16,1),'final':(8,65,6)}[stage]
 n=each*9*18
 tt={r['uid']:r for r in truth};pp={r['uid']:r for r in pred}
 need(len(tt)==len(pp)==len(truth)==len(pred)==n and pp.keys()==tt.keys(),'full UID bijection')
 G=defaultdict(dict);conds={};scores=Counter()
 for u,t in tt.items():
  c,r=t['condition'],t['root'];x=tuple(t['history']);j=t['ref_symbol'];b=CLS[x.index(j)] if j in x else 'ABSENT'
  need(c in CONDS and conds.setdefault(r,c)==c and t['answer']==b and (x,j) not in G[r],'truth or root invalid')
  q=chose(pp[u]['logits'])
  G[r][x,j]=(b,q)
  scores[b+'_n']+=1;scores[b+'_correct']+=q==b;scores['ties']+=q=='TIE'
 need(Counter(conds.values())=={c:each for c in CONDS},'condition imbalance')
 grid=set(product(permutations(range(3),2),range(3)))
 sub=defaultdict(Counter)
 for r,g in G.items():
  need(g.keys()==grid,'incomplete root grid')
  c=sub[conds[r]]
  c['roots']+=1;c['strict']+=all(a==b for a,b in g.values())
  c['questions']+=18;c['correct']+=sum(a==b for a,b in g.values())
  for j in range(3):
   # Two matched histories for each present counterpart; count unordered swaps.
   for other in range(3):
    if other==j:continue
    c['fixed_ref_swap_n']+=1
    c['fixed_ref_swap_both']+=all(g[k,j][0]==g[k,j][1] for k in [(j,other),(other,j)])
   for s in range(3):
    if s==j:continue
    o=3-j-s
    for i in range(2):
     h1=(s,j) if i==0 else (j,s); h2=(s,o) if i==0 else (o,s)
     c['fixed_slot_toggle_n']+=1;c['fixed_slot_toggle_both']+=all(g[k,j][0]==g[k,j][1] for k in [h1,h2])
  for h in permutations(range(3),2):
   c['fixed_history_three_refs_n']+=1
   c['fixed_history_three_refs_all']+=all(g[h,j][0]==g[h,j][1] for j in range(3))
 strict=sum(c['strict'] for c in sub.values())
 return dict(strict=strict,root_n=9*each,passed=strict>=nmin and all(c['strict']>=condmin for c in sub.values()),stage=stage,per_condition=sub,classes=scores)
