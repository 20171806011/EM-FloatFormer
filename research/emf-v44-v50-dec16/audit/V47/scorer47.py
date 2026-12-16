import re
from itertools import product,permutations
from collections import Counter
def need(ok,why):
 if not ok:raise ValueError(why)
def lookup(rows,n,key=lambda x:x['uid']):
 out={key(r):r for r in rows}
 need(len(out)==len(rows)==n,'wrong row roster')
 return out
def trim(raw):
 q=raw.strip(' \t\r\n\f\v')
 return q[:-1] if q.endswith('.') else q
def oracle(truth,pred):
 t=lookup(truth,18);d=lookup(pred,18)
 need(t.keys()==d.keys(),'oracle uid mismatch')
 need(len({x['root'] for x in t.values()})==1,'one root')
 grid={};z=Counter()
 for uid,h in t.items():
  p,q=h['history'];j=h['ref_symbol'];a='P' if p==j else 'Q' if q==j else 'ABSENT'
  need(h['answer']==a and (p,q,j) not in grid,'oracle logical cells')
  grid[p,q,j]=uid
  b=trim(d[uid]['raw']);z['correct']+=a==b;z['n']+=1;z['invalid']+=b not in ('P','Q','ABSENT')
  z[a+'_correct']+=a==b;z[a+'_n']+=1
 need(grid.keys()=={(p,q,j) for (p,q),j in product(permutations(range(3),2),range(3))},'oracle grid')
 k=z['correct']
 return dict(counts=z,second_root_trigger=k==18,inference='PASS' if k==18 else 'above_single_slot_only' if k>12 else 'not_above_single_slot' if k>6 else 'not_above_single_side')
def answer(got,surface,short_ids,eos):
 b=trim(got['raw'])
 if surface=='short':
  if b not in short_ids:return None
  ids=got['token_ids']
  ids=ids[:-1] if ids and ids[-1] in eos else ids
  return b if ids==[short_ids[b]] else None
 return b if re.fullmatch(r'NONE|R(?:[0-5][0-9]|6[0-3])',b) else None
def address(truth,pred,short_ids,eos,native_absent='NONE'):
 n=len(truth);need(n in (6,8),'address cell count')
 t=lookup(truth,n);d=lookup(pred,n*2,lambda r:(r['uid'],r['surface']))
 need(d.keys()==set(product(t,('short','full'))),'address surface roster')
 res={}
 for surface in ('short','full'):
  z=Counter()
  for u,r in t.items():
   slot=r['slot_table'];codes=r['code_table'];expected=r['z']
   need(slot.keys()=={'P','Q'} and codes.keys()=={'U','V'} and len(set(slot.values()))==2 and set(slot.values())==set(codes.values()),'two complete bijective tables')
   a=slot.get(expected,native_absent)
   if surface=='short' and expected!='ABSENT':a={v:k for k,v in codes.items()}[a]
   b=answer(d[u,surface],surface,short_ids,eos)
   tag='correct' if b==a else 'invalid' if b is None else 'out_of_table' if surface=='full' and b!=native_absent and b not in slot.values() else 'false_reject' if b==native_absent else 'false_accept' if expected=='ABSENT' else 'wrong_in_table'
   z[tag]+=1;z['n']+=1
   if expected=='ABSENT':z['absent_n']+=1;z['absent_correct']+=b==a
  res[surface]=dict(z)
 return res
