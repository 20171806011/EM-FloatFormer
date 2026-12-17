"""Post-hoc CPU replay of published frozen-host logits, no fresh inference."""
from pathlib import Path
import argparse,csv,json,hashlib,sys,itertools
from io import StringIO
from decimal import Decimal as D
from urllib.request import urlopen
from collections import Counter
REF='b41d10d66e916ef27ea738e6067b14063635b5be'
URL='https://raw.githubusercontent.com/20171806011/EM-FloatFormer/'+REF+'/research/dec08_revision_scope/'
IDS=('RIVER','GROVE')
def main(raw):
 def table(n):return list(csv.DictReader(StringIO(raw[n])))
 rows=sorted((r for r in table('source.csv') if r['robust']!='BEHUMA'),key=lambda x:x['id'])
 assert len(rows)==85
 def truth(row,kind):
  vals=[D(row[s+'_'+kind]).quantize(D('.001')) for s in ('robust','fixed')]
  assert vals[0]!=vals[1]
  return 1 if vals[0]>vals[1] else -1
 def evaluate(marg, indices):
  out={}; patterns={}
  for i in indices:
   j=(i+37)%85; ui=i%2; stable=1-ui
   t=[0,0]; t[ui]=truth(rows[i],'contrast');t[stable]=truth(rows[j],'target')
   vs=[[marg[(i,k,ask)] for k in (0,1)] for ask in IDS]
   delta=[a-b for a,b in vs]
   joint=int(all(v*z>0 for v,z in zip(delta,t)))
   equiv=int(all(a*z>0 and b*z<0 for (a,b),z in zip(vs,t)))
   # Agreement/disagreement is an extra perfect side-information bit (unavailable natively):
   # project antisymmetric scores onto the two label vectors allowed by this bit.
   # Build both candidate vectors using only the equality bit; never use a target sign in decoding.
   relation=t[0]*t[1]
   proj=delta[0]+relation*delta[1]
   orient=int(proj>0)-int(proj<0)
   constrained=int([orient,relation*orient]==t)
   assert constrained==int(sum(x*y for x,y in zip(delta,t))>0)
   present='different' if t[0]!=t[1] else 'same'
   for label in ('all',present):
    c=out.setdefault(label,Counter())
    c['parents']+=1;c['one_pass_both_orientations']+=equiv;c['swap_joint']+=joint;c['swap_update']+=delta[ui]*t[ui]>0;c['swap_stable']+=delta[stable]*t[stable]>0;c['oracle_relation_joint']+=constrained
    c['swap_tie_episodes']+=any(x==0 for x in delta);c['oracle_ties']+=sum(x*y for x,y in zip(delta,t))==0
    c['same_pred_nonzero']+=delta[0]*delta[1]>0
   patterns[i]=tuple((value>0)-(value<0) for value in delta)
  return out,patterns
 def vals(r):return D(r['logp_A'])-D(r['logp_B'])
 results={};replicates={};templates={};checksums={n:hashlib.sha256(v.encode()).hexdigest() for n,v in raw.items()}
 for mode,rep in itertools.product(('history','current'),('numeric','categorical')):
  name=mode+'-'+rep
  if rep=='categorical':
   inputs=set()
   for i,p in enumerate(rows):
    j=(i+37)%85; u=i%2
    curr=[0,0];curr[u]=truth(p,'contrast');curr[1-u]=truth(rows[j],'target')
    init=curr[:];init[u]=truth(p,'target')
    for swap,ask in itertools.product((1,-1),IDS):
     if mode=='current': key=(ask,*(swap*v for v in curr))
     else: key=(ask,u,*(swap*v for v in init),swap*curr[u])
     inputs.add(key)
   templates[name]=len(inputs)
  tt=table('logits-'+name+'.csv'); lookup={(int(x['index']),int(x['swap']),x['ask']):vals(x) for x in tt}
  assert len(tt)==len(lookup)==340
  results[name],p0=evaluate(lookup,range(85))
  subsets=[r for r in table('subset-logits.csv') if r['mode']==mode and r['rep']==rep]
  for run in sorted({r['replay'] for r in subsets}):
   m={(int(r['index']),int(r['swap']),r['field']):D(r['A'])-D(r['B']) for r in subsets if r['replay']==run}
   ids=sorted({i for i,_,_ in m})
   assert len(ids)==5 and len(m)==20
   c,p=evaluate(m,ids)
   replicates[name+' '+run]={'n':5,'matches_full_pair_predictions':sum(p[i]==p0[i] for i in ids),'joint':c['all']['swap_joint'],'oracle_relation_joint':c['all']['oracle_relation_joint']}
 return {'source_commit':REF,'input_sha256':checksums,'distinct_visible_categorical_prompts_by_source_template':templates,'results':results,'five_index_replays':replicates}
NAMES=['source.csv','subset-logits.csv']+['logits-'+m+'-'+r+'.csv' for m,r in itertools.product(('history','current'),('numeric','categorical'))]
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--input-dir',type=Path);ap.add_argument('--stdin',action='store_true');args=ap.parse_args()
 raw=json.load(sys.stdin) if args.stdin else {n:((args.input_dir/n).read_text() if args.input_dir else urlopen(URL+n,timeout=40).read().decode()) for n in NAMES}
 print(json.dumps(main(raw),indent=2,sort_keys=True))

