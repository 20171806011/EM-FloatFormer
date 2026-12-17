#!/usr/bin/env python3
import argparse,json,math
def require(ok, msg):
 if not ok: raise ValueError(msg)
def sample(z,n):return [[z,0] for _ in range(n)]
def fixture():
 for name in ('reset','stable','route_alias','shared_source','missing_witness'):
  flip=name=='reset'; pilot_flip=flip or name=='shared_source'
  yield {'id':name,'query':1,'known_sign':[1,1],
    'slot':dict(old0=1,old1=2,p0=3,seal=4,reset=5,p1=6,query=7,new0=8,new1=8),
    'old':[sample(1,16),sample(1,16)],'new':[sample(-1 if flip else 1,1) for j in range(2)],
    'pilot':[sample(1,16),sample(-1 if pilot_flip else 1,16)],
    'backup':[sample(1,16),sample(-1 if pilot_flip else 1,16)],
    'witness':None if name=='missing_witness' else [sample(1,1),sample(-1 if flip else 1,1)],
    'commanded_flip':flip,'routes':dict(old=[0,1],new=[0,0] if name=='route_alias' else [0,1],
       marker_independent=True),
    'provenance':dict(pilot_domain='main',backup_domain='main',witness_domain='separate',
       witness_independent=name!='missing_witness',fixture='synthetic')}
def sign(y,n):
 require(isinstance(y,list) and len(y)==n and all(isinstance(z,list) and len(z)==2 and all(type(a) in (int,float) and math.isfinite(a) for a in z) for z in y),'invalid I/Q shape or numeric value')
 v=sum(z[0] for z in y)
 return (1 if v>0 else -1) if v else 0
def view(row,arm,after):
 # Reference, truth and commands are not part of this policy export.
 if not after:
  z={'old':row['old']}
  if arm=='early': z['pilot']=row['pilot'][0]
 else:
  z={'index':row['query'],'new':row['new'][row['query']]}
  if arm=='late':z['pilot']=row['pilot'][1]
 return z
def diagnose(r):
 s=r['slot'];q=r['query']
 require(type(q) is int and q in (0,1) and all(type(s[key]) is int for key in ('old0','old1','p0','seal','reset','p1','query','new0','new1')) and max(s['old0'],s['old1'],s['p0'])<s['seal']<s['reset']<s['p1']<s['query']<min(s['new0'],s['new1']),'invalid query or time order')
 require(all(isinstance(r[key],list) and len(r[key])==2 for key in ('old','new','pilot','backup','known_sign')) and all(type(x) is int and x in (-1,1) for x in r['known_sign']),'missing paired views or invalid known signs')
 require(type(r['routes']['marker_independent']) is bool and type(r['provenance']['witness_independent']) is bool and type(r['commanded_flip']) is bool,'untyped independence or reset flag')
 old=[sign(y,16) for y in r['old']]
 new=[sign(y,1) for y in r['new']]
 pilot=[sign(y,16) for y in r['pilot']]
 backup=[sign(y,16) for y in r['backup']]
 for arm in ('early','late'):
  a,b=(view(r,arm,t) for t in (False,True))
  require('index' not in a and 'old' not in b and len(b['new'])==1 and ('pilot' in a)+('pilot' in b)==1,'seal view leak')
 names=r['provenance']
 if not r['routes']['marker_independent']:return 'inconclusive_route'
 if r['routes']['old']!=[0,1] or r['routes']['new']!=[0,1]:return 'wrong_target'
 if not r['witness'] or not names['witness_independent'] or names['witness_domain'] in (names['pilot_domain'],names['backup_domain']):
  return 'inconclusive_witness'
 require(isinstance(r['witness'],list) and len(r['witness'])==2,'invalid witness pair')
 wit=[sign(y,1) for y in r['witness']]
 if not all(old+new+pilot+backup+wit):return 'inconclusive_signal'
 if any([old[j]*x,new[j]*x]!=wit for j,x in enumerate(r['known_sign'])):return 'target_phase_mismatch'
 if pilot==backup and pilot!=wit and names['pilot_domain']==names['backup_domain']:
  return 'co_source_false_reference'
 if pilot!=wit:return 'reference_mismatch'
 if ((wit[0]!=wit[1])!=r['commanded_flip']):return 'command_mismatch'
 return 'common_reset' if wit[0]!=wit[1] else 'stable'
def main():
 p=argparse.ArgumentParser()
 p.add_argument('mode',choices=['fixture','check','selftest']);p.add_argument('path',nargs='?')
 arg=p.parse_args()
 if arg.mode=='fixture':
  for r in fixture():print(json.dumps(r,separators=(',',':')))
  return
 if arg.mode=='check':
  with open(arg.path) as f:rows=[json.loads(line) for line in f if line.strip()]
 else:rows=list(fixture())
 if len({r['id'] for r in rows})!=len(rows) or not rows:raise ValueError('missing or duplicate episode IDs')
 out={r['id']:diagnose(r) for r in rows}
 if arg.mode=='selftest':
  require(list(out.values())==['common_reset','stable','wrong_target','co_source_false_reference','inconclusive_witness'],'selftest mismatch')
 print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()

