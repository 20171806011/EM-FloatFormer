#!/usr/bin/env python3
"""No-fit, offline exact collision audit for a signed-off pair packet.
No model, network, loading pickle, external byte paths, or automatic credits.
Default input is an invented self-test. See CUTS.zh.md for the data contract.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
from copy import deepcopy
import json,argparse,re
ALPH={'u8':1,'i8':1,'bool':1,'i16le':2,'f16le':2,'bf16le':2,
      'i32le':4,'f32le':4,'i64le':8,'f64le':8,'bytes':1,'none':0}
COMMON={'prior_fork','mask','positions','cache_position','tokens','other_visible'}
FIELDS={'adapter':COMMON|{'history24','reference12'},'host':COMMON|{'prefix_state','query_embedding'}}
REQUIRED={'same_frozen_checkpoint','no_refit','all_visible_channels_listed','independent_v39_on_same_waves',
          'same_continuation_law','same_original_parser','same_root_schedule','sealed_before_diagnosis'}
def require(ok,s):
    if not ok:raise ValueError(s)
def exact_keys(d,keys):
    require(type(d)is dict and set(d)==set(keys),'missing, duplicate or unexpected fields')
def ustr(s):
    require(type(s)is str and s,'expected a nonempty string')
    return s
def unique(items):
    require(len(dict(items))==len(items),'duplicate JSON field')
    return dict(items)
def bytefield(d):
    exact_keys(d,{'dtype','shape','hex'})
    dtype,shape,data=d['dtype'],d['shape'],d['hex']
    require(type(dtype)is str and dtype in ALPH,'unsupported dtype')
    require(type(shape)is list and len(shape)<=16 and all(type(v)is int and 0<v<=2**32 for v in shape),'invalid shape')
    require(type(data)is str and re.fullmatch('[0-9a-f]*',data) is not None,'expected lowercase hex')
    require(len(data)==2*ALPH[dtype]*prod(shape) and (dtype!='none' or shape==[]),'byte length mismatch')
    require(dtype!='bytes' or len(shape)==1,'bytes require vector shape')
    return (dtype,tuple(shape),bytes.fromhex(data))
def cut(d,k):
    if d is None:return None
    exact_keys(d,FIELDS[k])
    vals={x:bytefield(d[x])for x in sorted(FIELDS[k])}
    primary=('history24','reference12')if k=='adapter'else('prefix_state','query_embedding')
    require(all(vals[x][0]!='none'for x in primary),'missing primary boundary value')
    return tuple(vals.items())
def classify(a,b):
    if not a or not b:return ['MISSING',[]]
    u,v=dict(a),dict(b)
    fields=[k for k in u if u[k]!=v[k]]
    if not fields:return ['COLLISION',[]]
    return ['DIFFERENT',fields]
def audit(data):
    exact_keys(data,{'schema','checkpoint_sha256','attest','mode','rows','pairs'})
    require(data['schema']=='emf-cut-v1' and re.fullmatch('[a-f0-9]{64}',ustr(data['checkpoint_sha256'])),'wrong schema or run digest')
    exact_keys(data['attest'],REQUIRED)
    require(all(v is True for v in data['attest'].values()),'unresolved evidence or release declaration')
    require(data['mode'] in ('deterministic','equal_law'),'unsupported continuation model')
    require(type(data['rows'])is list and type(data['pairs'])is list and data['pairs'],'pairs required')
    R={};ks={'id','condition','root','history','context','reference','allowed','v39','native','adapter','host'}
    for row in data['rows']:
        exact_keys(row,ks)
        ident=ustr(row['id']);require(ident not in R,'duplicate row ID')
        context=(ustr(row['condition']),ustr(row['root']),bytefield(row['history']),bytefield(row['context']))
        ref=bytefield(row['reference'])
        require(all(x[0]!='none'for x in context[2:]+(ref,)),'missing history, context or reference')
        ok=row['allowed']
        require(type(ok)is list and ok and len(set(map(ustr,ok)))==len(ok),'incomplete legal answer set')
        R[ident]=dict(context=context,ref=ref,legal=set(ok),v39=ustr(row['v39']),native=ustr(row['native']),
            adapter=cut(row['adapter'],'adapter'),host=cut(row['host'],'host'))
    seen=set();evidence=[];excluded=Counter();kept=set()
    for pair in data['pairs']:
        require(type(pair)is list and len(pair)==2,'invalid pairing')
        x,y=map(ustr,pair);edge=tuple(sorted(pair))
        require(x!=y and x in R and y in R and edge not in seen,'duplicate or absent row')
        seen.add(edge);a,b=R[x],R[y]
        if a['context']!=b['context']:excluded['different_root_history_or_controls']+=1;continue
        if a['ref']==b['ref']:excluded['identical_raw_reference']+=1;continue
        if a['legal']&b['legal']:excluded['legal_output_sets_overlap']+=1;continue
        if any(z['v39']not in z['legal']for z in (a,b)):excluded['v39_not_both_correct']+=1;continue
        kept.update(pair)
        entry={'pair':pair,'condition':a['context'][0],'root':a['context'][1]}
        for k in FIELDS:
            flag,diff=classify(a[k],b[k])
            entry[k]=flag;entry[k+'_different_fields']=diff
        entry['same_native']=a['native']==b['native']
        entry['both_correct']=all(z['native']in z['legal']for z in (a,b))
        evidence.append(entry)
    # Group exactly equal full boundaries, never hash equality. A row in
    # several labelled pairs contributes at most once. Restrict claims to the
    # same matched context. All queries of one group have a single output law.
    summaries={};conflicts=[]
    for k in FIELDS:
        G=defaultdict(list);ids=set()
        for i in sorted(kept):
            a=R[i]
            if a[k] is not None:G[a['context'],a[k]].append(i);ids.add(i)
        lower=0;groups=[];forced_roots=set()
        for (context,state),members in G.items():
            if len(members)<2:continue
            C=Counter(y for i in members for y in R[i]['legal'])
            loss=len(members)-max(C.values())
            if k=='adapter' and len({R[i]['host']for i in members if R[i]['host']is not None})>1:
                # A deterministic frozen numerical interface is required here.
                if data['mode']=='deterministic':conflicts.append([k,'downstream host states differ',members])
            if data['mode']=='deterministic'and len({R[i]['native']for i in members})>1:
                conflicts.append([k,'different native output for identical full boundary',members])
            if loss:
                lower+=loss;groups.append(dict(rows=members,minimum_expected_wrong=loss))
                forced_roots.add(context[:2])
        summaries[k]=dict(pair_status=Counter(v[k]for v in evidence),eligible_rows_with_cut=len(ids),
            groups_with_incompatible_requirements=groups,minimum_expected_wrong_on_unique_rows=lower,
            rate_lower_on_all_eligible_rows=str(F(lower,len(kept)))if kept else None,
            roots_with_a_conflict_group=len(forced_roots))
    status='INCONSISTENT_CHAIN' if conflicts else 'NO_ELIGIBLE_PAIR' if not evidence else 'DIAGNOSTIC_ONLY'
    if conflicts:
        # Fail closed: incompatible provenance cannot support a lower bound.
        summaries=None
    return dict(status=status,eligible_pairs=len(evidence),unique_eligible_rows=len(kept),
        eligible_roots=len({R[i]['context'][:2]for i in kept}),excluded=excluded,details=evidence,
        summaries=summaries,chain_conflicts=conflicts,mode=data['mode'],
        interpretation='Bounds are conditional on complete, verified visibility and common continuation laws. Inequality of bytes never certifies sufficiency.')
def fixture():
    def val(x):return dict(dtype='u8',shape=[1],hex='%02x'%x)
    none=dict(dtype='none',shape=[],hex='')
    rows=[]
    def make(name,root,raw,ref,host,ok,native='INVALID'):
        a={k:val(1)for k in sorted(FIELDS['adapter'])}
        h={k:val(1)for k in sorted(FIELDS['host'])}
        a['reference12']=val(ref);h['query_embedding']=val(host)
        a['other_visible']=none;h['other_visible']=none
        row=dict(id=name,condition='TINY_FIXTURE',root=root,history=val(9),context=val(8),
                 reference=val(raw),allowed=[ok],v39=ok,native=native,adapter=a,host=h)
        rows.append(row);return row
    make('x','root1',1,1,1,'yes')
    make('y','root1',2,1,1,'no')
    make('z','root1',3,2,1,'no')
    d=make('m','root1',4,2,1,'no')
    d['host']['mask']=val(0);d['adapter']['mask']=val(0)
    d=make('p','root1',5,3,1,'no');d['host']['positions']=val(2)
    d=make('f','root1',6,4,1,'no');d['host']['prior_fork']=val(4)
    d=make('a','root1',7,5,1,'no');d['host']=None
    d=make('u','root1',8,6,1,'no')
    d['host']['query_embedding']={'dtype':'i8','shape':[1],'hex':'01'}
    d=make('j','root1',9,7,1,'no');d['host']['other_visible']=val(4)
    d=make('e','root1',10,8,1,'no');d['v39']='INVALID'
    d=make('c','root1',11,9,1,'no');d['context']=val(7)
    d=make('t','root1',12,10,2,'yes')
    return dict(schema='emf-cut-v1',checkpoint_sha256='0'*64,attest={k:True for k in sorted(REQUIRED)},
                mode='deterministic',rows=rows,pairs=[['x',r['id']] for r in rows[1:]])
def selftest():
    p=fixture();r=audit(p);s=r['summaries']
    assert r['status']=='DIAGNOSTIC_ONLY'and r['eligible_pairs']==8 and r['unique_eligible_rows']==9
    assert s['host']['pair_status']=={'COLLISION':2,'DIFFERENT':5,'MISSING':1}
    assert s['adapter']['pair_status']=={'COLLISION':1,'DIFFERENT':7}
    assert s['host']['minimum_expected_wrong_on_unique_rows']==1
    invalid=[]
    for name,change in (
        ('incomplete_channel_list',lambda v:v['rows'][0]['host'].pop('other_visible')),
        ('malformed_hex',lambda v:v['rows'][0]['host']['mask'].update(hex='00ff')),
        ('missing_attestation',lambda v:v['attest'].update(no_refit=False)),
        ('duplicate_pair',lambda v:v['pairs'].append(['y','x'])),
        ('duplicate_row',lambda v:v['rows'].append(v['rows'][0]))):
        a=deepcopy(p);change(a)
        try:audit(a)
        except ValueError:invalid.append(name)
        else:raise AssertionError('accepted '+name)
    a=deepcopy(p);a['rows'][1]['native']='no'
    deterministic=audit(a);assert deterministic['summaries'] is None
    a['mode']='equal_law';stochastic=audit(a)
    assert stochastic['summaries']['host']['minimum_expected_wrong_on_unique_rows']==1
    b=deepcopy(p);b['rows'][1]['host']['query_embedding']['hex']='fe'
    assert audit(b)['status']=='INCONSISTENT_CHAIN'
    return dict(scope='invented byte fixtures only, not an audit of V42',rejected_inputs=invalid,
                conflicting_deterministic_chain=deterministic['status'],randomized_mode=stochastic['status'],fixture=r)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packet',type=Path)
    ap.add_argument('--sha256')
    ap.add_argument('--show-fixture',action='store_true')
    args=ap.parse_args()
    if args.packet:
        require(not args.show_fixture and args.sha256,'expected independent SHA-256 for input')
        data=args.packet.read_bytes()
        require(sha256(data).hexdigest()==args.sha256,'packet seal mismatch')
        out=audit(json.loads(data,object_pairs_hook=unique));out['packet_sha256']=args.sha256
    else:
        require(not args.sha256,'missing input')
        out=fixture()if args.show_fixture else selftest()
    print(json.dumps(out,indent=2,sort_keys=True,ensure_ascii=False))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main()
