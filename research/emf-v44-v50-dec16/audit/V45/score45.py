#!/usr/bin/env python3
from collections import Counter,defaultdict
from itertools import product
import json,re,math,argparse,hashlib
def need(x,msg):
 if not x: raise ValueError(msg)
def pairs(z):
 d={}
 for k,v in z:
  need(k not in d,'duplicate JSON key');d[k]=v
 return d
def rows(path):
 with open(path) as f:return [json.loads(r,object_pairs_hook=pairs,parse_constant=lambda v:None) for r in f]
def answer(raw):
 if not isinstance(raw,str):return -1
 q=raw.strip(' \t\r\n\f\v')
 if q.endswith('.'):q=q[:-1]
 if q=='ABSENT NONE':return None
 m=re.fullmatch(r'PRESENT R([0-5][0-9]|6[0-3])',q,flags=re.ASCII)
 return int(m[1]) if m else -1
def located(b,c):
 if type(b) is not int or b<0:return False
 return abs(128*b+64-c)<=128 and min(128*(b+1),c+384)-max(128*b,c-384)>=96
def score(truth,pred,track,stems):
 keys={(r['uid'],w) for r in truth for w in stems}
 need(len(keys)==1836*len(stems),'truth roster')
 out={}
 for r in pred:
  k=r['uid'],r.get('wording',0)
  need(k in keys and k not in out,'prediction roster')
  out[k]=r
 need(out.keys()==keys,'missing prediction')
 allscore={}
 for w in stems:
  grid=defaultdict(dict);n=Counter();per=defaultdict(Counter)
  for t in truth:
   r=out[t['uid'],w];g=grid[t['root']]
   index=(t['shift'],t['layout'],tuple(t['world']),t['target'],t['ref_variant']) if t['family']!='iid' else ('iid',t['shift'],t['target'])
   need(index not in g,'duplicate semantic cell')
   real=t['family']=='true'
   if track=='B':
    a,z=r.get('yes_logit'),r.get('no_logit')
    s=a-z if all(type(x) in (int,float) and math.isfinite(x) for x in (a,z)) else None
    raw=r.get('raw','').strip(' \t\r\n')
    valid=raw in ('YES','NO')
    ok=valid and raw==('YES' if real else 'NO')
    sign=type(s) in (int,float) and math.isfinite(s) and (s>0 if real else s<0)
    b=None
   else:
    b=answer(r.get('raw',r.get('answer')))
    valid=b!=-1
    ok=located(b,t['center']) if real else b is None
    sign=False
   g[index]=(ok,sign,b,t['center'])
   for c in (n,per[t['condition']]):
    c['rows']+=1;c['correct']+=ok;c['invalid']+=not valid;c[t['family']+'_correct']+=ok;c[t['family']+'_n']+=1
  need(len(grid)==18,'18 independent roots')
  root_pass={}
  for k,g in grid.items():
   dims=range(2);ds=(-1664,0,1664)
   needed=set((d,l,v,t,j) for d,l,v,t,j in product(ds,dims,tuple(product(dims,repeat=2)),dims,dims))
   needed|={('iid',d,t) for d,t in product(ds,dims)}
   need(g.keys()==needed,'incomplete root grid')
   c=Counter()
   if track=='B':
    for d,l,t,u in product(ds,dims,dims,dims):
     v=lambda i:(i,u) if t==0 else (u,i)
     c['tetrads']+=1;c['tetrads_pass']+=all(g[d,l,v(i),t,j][1] for i,j in product(dims,repeat=2))
    root_pass[k]=all(v[0] for v in g.values()) and c['tetrads_pass']==24 and all(g['iid',d,t][1] for d,t in product(ds,dims))
   else:
    for l,v,t in product(dims,tuple(product(dims,repeat=2)),dims):
     mid=g[0,l,v,t,v[t]]
     tr=True
     for d in (-1664,1664):
      x=g[d,l,v,t,v[t]]
      good=bool(x[0] and mid[0] and abs(128*(x[2]-mid[2])-d)<=128)
      exact=bool(x[0] and mid[0] and 128*(x[2]-mid[2])==d)
      c['shift_pairs']+=1;c['shift_pairs_pass']+=good;c['exact_13_pairs']+=exact;tr &= good
     c['trajectories']+=1;c['trajectories_pass']+=tr
    for d,v,t in product(ds,tuple(product(dims,repeat=2)),dims):
     c['swaps']+=1;c['swaps_pass']+=all(g[d,l,v,t,v[t]][0] for l in dims)
    root_pass[k]=all(v[0] for v in g.values()) and c['trajectories_pass']==16 and c['swaps_pass']==24
   n.update(c)
  allscore[w]=dict(overall=n,by_condition=per,strict=sum(root_pass.values()),strict_by_root=root_pass)
 return allscore

CONDS={'flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8'}
def schema(rs):
 G=defaultdict(list)
 need(len(rs)==1836 and len({x['uid'] for x in rs})==1836,'unique truth rows')
 for r in rs:
  for k,domain in [('shift',range(3)),('layout',range(2)),('target',range(2)),('jitter',range(-128,129)),('ref_variant',range(3))]:
   need(type(r[k]) is int and r[k] in domain,k)
  for k in ('world','k'):
   need(len(r[k])==2 and all(type(x) is int and x in (0,1) for x in r[k]),k)
  for k in ('main_sha','ref_sha','code_sha','parent_sha'):
   need(re.fullmatch('[a-f0-9]{64}',r[k]) is not None,k)
  need(r['crop_start']==3328-1664*r['shift'],'crop')
  a=1600+1664*r['shift']+r['jitter'];cs=[a,a+1664]
  if r['layout']:cs.reverse()
  need(cs==r['centers'] and r['at']==[p-384 for p in cs],'center/onset')
  t=r['target'];j=r['ref_variant']
  need(r['family']==('iid' if j==2 else 'true' if j==r['world'][t] else 'edit2'),'truth relation')
  G[r['root']].append(r)
  r['center']=cs[t];r['shift']=(r['shift']-1)*1664
 need(Counter(x[0]['condition'] for x in G.values())=={c:2 for c in CONDS},'condition balance')
 all_main={};all_ref={};all_code={}
 for root,group in G.items():
  need(len(group)==102 and len({(r['condition'],r['jitter'],tuple(r['k'])) for r in group})==1,'root identity/nuisance')
  mh={};rh={};ch={};foils=set()
  for r in group:
   hd=(r['shift'],r['layout'],tuple(r['world']))
   rd=(r['target'],r['ref_variant'])
   if r['family']=='iid':foils.add(hd[1:])
   for mp,ix,key in [(mh,hd,'main_sha'),(rh,rd,'ref_sha'),(ch,rd,'code_sha')]:
    need(mp.setdefault(ix,r[key])==r[key],key+' reuse')
  need(len(mh)==len(set(mh.values()))==24 and len(rh)==len(set(rh.values()))==6 and len(ch)==len(set(ch.values()))==6 and len(foils)==1,'root byte grid')
  for glob,loc in [(all_main,mh),(all_ref,rh),(all_code,ch)]:
   for h in loc.values():need(glob.setdefault(h,root)==root,'cross-root collision')
 return rs
def digest(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def main():
 p=argparse.ArgumentParser()
 for key in ('truth','truth-sha','pred','pred-sha','complete','complete-sha'):p.add_argument('--'+key,required=True)
 p.add_argument('--track',choices=['A','B','witness'],required=True)
 a=p.parse_args()
 for path,seal in ((a.complete,a.complete_sha),(a.truth,a.truth_sha),(a.pred,a.pred_sha)):
  need(re.fullmatch('[a-f0-9]{64}',seal) and digest(path)==seal,'invalid seal: '+path)
 t=schema(rows(a.truth)); v=rows(a.pred)
 if a.track!='witness':
  pmap={r['uid']:r for r in t}; f=set(); prev={}
  for r in v:
   need(r['uid'] in pmap,'unknown uid')
   need(type(r['wording']) is int and r['wording']==0,'wording')
   need(isinstance(r['raw'],str) and bool(r['token_ids']) and all(type(i) is int and 0<=i<151936 for i in r['token_ids']),'native receipt')
   need(isinstance(r['fork_id'],str) and r['fork_id'] not in f,'fork identity');f.add(r['fork_id'])
   need(all(re.fullmatch('[0-9a-f]{64}',r[k]) for k in ('main_sha','ref_sha','cache_before')),'prefix digest')
   need(prev.setdefault(r['main_sha'],r['cache_before'])==r['cache_before'],'prefix drift')
   if a.track=='B' and all(type(r.get(k)) in (int,float) and math.isfinite(r[k]) for k in ('yes_logit','no_logit','top_logit','logz')):
    need(r['top_id']==r['token_ids'][0] and r['logz']>=r['top_logit']>=max(r['yes_logit'],r['no_logit']),'B observer mismatch')
 res=score(t,v,a.track,[0])
 print(json.dumps(res,sort_keys=True,allow_nan=False,indent=2))
if __name__=='__main__':
 try: main()
 except (ValueError,TypeError,KeyError,OSError) as e:
  raise SystemExit('BLOCKED: '+str(e))

