from score45 import *
def fhash(v):return hashlib.sha256(repr(v).encode()).hexdigest()
def fixture():
 out=[]
 for c,u in product(sorted(CONDS),range(2)):
  root=f'{c}-{u}';jitter=13-26*u
  for d,l,v in product(range(3),range(2),product(range(2),repeat=2)):
   x=1600+1664*d+jitter;cs=[x,x+1664][::(-1 if l else 1)]
   refs=list(product(range(2),repeat=2))
   if (l,v)==(0,(0,0)):refs.extend([(0,2),(1,2)])
   for t,j in refs:
    family='iid' if j==2 else ('true' if j==v[t] else 'edit2')
    out.append(dict(uid=fhash((root,d,l,v,t,j)),root=root,condition=c,shift=d,layout=l,world=list(v),target=t,
      ref_variant=j,family=family,main_sha=fhash((root,d,l,v)),ref_sha=fhash(('ref',root,t,j)),
      code_sha=fhash(('code',root,t,j)),parent_sha=fhash(root),k=[0,1],jitter=jitter,crop_start=3328-1664*d,
      centers=cs,at=[a-384 for a in cs]))
 return out
if __name__=='__main__':
 ts=schema(fixture());pred=[]
 for r in ts:
  pos=r['family']=='true';b=r['center']//128
  pred.append(dict(uid=r['uid'],wording=0,raw='PRESENT R%02d'%b if pos else 'ABSENT NONE'))
 x=score(ts,pred,'A',[0])[0];o=x['overall']
 assert x['strict']==18 and o['correct']==1836 and o['exact_13_pairs']==o['shift_pairs_pass']==576
 assert o['trajectories_pass']==288 and o['swaps_pass']==432
 for t,r in zip(ts,pred):
  yes=t['family']=='true';r.update(raw='YES' if yes else 'NO',yes_logit=int(yes),no_logit=int(not yes))
 x=score(ts,pred,'B',[0])[0]
 assert x['strict']==18 and x['overall']['tetrads_pass']==432
 pred[0]['yes_logit']=pred[0]['no_logit']
 x=score(ts,pred,'B',[0])[0]
 assert x['strict']==17 and x['overall']['tetrads_pass']==431
 assert answer(' PRESENT R63.\n')==63 and answer('PRESENT R64')==-1 and answer('ABSENT NONE') is None
 assert answer('YES')==-1 and answer('PRESENT R05..')==-1
 for c in range(1472,6721):assert any(located(b,c) for b in range(64))
 print('fictional full-panel checks pass')
