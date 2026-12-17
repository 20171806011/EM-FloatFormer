from collections import Counter,defaultdict
from itertools import product
def need(v,m):
 if not v:raise ValueError(m)
def normalize(raw):
 q=raw.strip(' \t\r\n\f\v')
 return q[:-1] if q.endswith('.') else q
def score(T,O):
 t={r['branch_uid']:r for r in T};o={r['branch_uid']:r for r in O}
 need(len(t)==len(T)==len(o)==len(O)==12 and t.keys()==o.keys(),'branch roster')
 pairs=defaultdict(dict); q=Counter()
 for u,h in t.items():
  r=o[u];s=h['query_slot'];v=normalize(r['raw'])
  need(s in ('P','Q') and r['query_slot']==s and r['pair_uid']==h['pair_uid'],'question binding')
  need(s not in pairs[h['pair_uid']],'duplicate slot')
  a=tuple(h['history']);j=h['ref_symbol']
  b='PQ'[a.index(j)] if j in a else 'ABSENT'
  need(h['binding']==b and h['expected']==('YES' if b==s else 'NO'),'truth relation')
  ok=v==h['expected'];q['correct']+=ok;q['legal']+=v in ('YES','NO')
  q['positive_cells_correct' if b!='ABSENT' else 'absent_cells_correct']+=ok
  q['positive_cells' if b!='ABSENT' else 'absent_cells']+=1
  q['raw_'+(v if v in ('YES','NO') else 'INVALID')]+=1
  pairs[h['pair_uid']][s]=(a,j,b,v,ok)
 need(len(pairs)==6,'six paired cells')
 G={}; pat=defaultdict(Counter)
 for g in pairs.values():
  need(g.keys()=={'P','Q'} and g['P'][:3]==g['Q'][:3],'same logical evidence')
  a,j,b,v,ok=g['P'];w=g['Q'][3];both=ok and g['Q'][4]
  need((a,j) not in G,'duplicate evidence')
  G[a,j]=both;q['pairs_both_correct']+=both
  q['absent_double_no']+=b=='ABSENT' and (v,w)==('NO','NO')
  tag=lambda u:u if u in ('YES','NO') else 'INVALID'
  pat[b][tag(v)+'/'+tag(w)]+=1
 hs={a for a,j in G};refs={j for a,j in G}
 need(len(hs)==2 and len(refs)==3 and set(product(hs,refs))==G.keys(),'crossed swap matrix')
 a=next(iter(hs));need(a[0]!=a[1] and a[::-1] in hs and set(a)<=refs,'two actual swap identities')
 q['true_refs_both_layouts_correct']=sum(G[a,j] and G[a[::-1],j] for j in a)
 return dict(counts=q,paired_patterns=pat,stage2=q['correct']==q['legal']==12 and q['pairs_both_correct']==6 and q['true_refs_both_layouts_correct']==2 and q['absent_double_no']==2)
