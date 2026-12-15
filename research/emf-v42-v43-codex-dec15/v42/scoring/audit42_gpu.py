#!/usr/bin/env python3
"""Cold independent V42 GPU native-answer auditor. No model/data generator imports.

Accepts immutable answer tapes and a separate truth join, only after authorized
reveal. Does not train, generate, select checkpoints, or infer truth from model
responses. See AUDIT42-CONTRACT.md. Standard library only; one CPU.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys

CONDS=('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8')
TEXT_LAYOUTS=('base','swap','move0','move1')
WAVE_LAYOUTS=('base','swap','move_late','move_early')
DOMAINS=('text','wave','retention')
ARMS=('before','after')
CONTROLS=('late_swap','physical','zero','wrong_mother','chronology','power_position','conflict')
ABLATIONS=('zero','wrong_mother','chronology','power_position')
ASSIGNED_FAMILIES=('main',*ABLATIONS,'conflict')
MODES=('A1','A2','A3','class','literal')
RF_FAMILIES=('true','iid','edit2','edit5','burst8')
MODE_BY_DOMAIN={'text':('A1','A2','A3'),'wave':('A1','A2','A3','class'),'retention':MODES}
VOCAB=151936; HORIZON=7
BASE='060db6499f32faf8b98477b0a26969ef7d8b9987'
STOP_IDS=(151643,151645)
STOP_TEXT=('\n','\r','.')
FP=re.compile(r'[0-9a-f]{64}\Z')
BIN=re.compile(r'PRESENT R([0-5][0-9]|6[0-3])\Z')
NAME=re.compile(r'[A-Za-z0-9][A-Za-z0-9_.:/-]*\Z')
CLASSES=('BPSK','QPSK')
INTAKE_SHA_FIELDS=('input_sha','prompt_sha','main_sha','ref_sha','append_sha','shape_sha')
CAP={"text":64,"wave":32}
TRAIN_STEPS=345
TRAIN_ROOTS=5520
MIN_ATOM={"text":61,"wave":31}
MIN_STRICT={"text":58,"wave":31}
W_FILES=('before.jsonl','after.jsonl','v39.jsonl','checkpoints.json','parameter_audit.json')
TRUTH_NAME='truth.jsonl'
INTAKE_NAME='intake.jsonl'
LEDGERS=('train_fingerprints.json','legacy_fingerprints.json')
H66=2**63

class Invalid(ValueError):
    pass

def require(ok,reason):
    if not ok:raise Invalid(reason)

def h(b):return hashlib.sha256(b).hexdigest()
def fingerprint(v):return type(v) is str and FP.fullmatch(v) is not None
def name(v):return type(v) is str and NAME.fullmatch(v) is not None
def integer(v):return type(v) is int
def strict_obj(pairs):
    d={}
    for k,v in pairs:
        require(k not in d,f'duplicate JSON key {k!r}')
        d[k]=v
    return d

def parse(b):
    def no(v):raise Invalid(f'nonfinite JSON constant: {v}')
    def floating(v):
        x=float(v);require(math.isfinite(x),'float overflow');return x
    return json.loads(b,object_pairs_hook=strict_obj,parse_constant=no,parse_float=floating)

def rows(b):
    require(bool(b),'empty JSONL stream')
    return [parse(a) for a in b.splitlines()]

def exact(o,keys,label):
    require(type(o) is dict and set(o)==set(keys),f'{label}: missing or extra fields')

def sha_fields(x,optional=()):
    for k,v in x.items():
        require(fingerprint(v) or k in optional and v is None,f'malformed SHA-256: {k}')

def source_bytes(d,n,wanted):
    require(name(n) and '/' not in n and ':' not in n and n not in ('.','..'),'unsafe receipt path')
    p=Path(d)/n
    require(p.is_file() and not p.is_symlink(),f'not an ordinary receipt file: {n}')
    b=p.read_bytes()
    require(fingerprint(wanted) and h(b)==wanted,f'receipt SHA mismatch: {n}')
    return b

def seal(d,name,wanted):
    b=source_bytes(d,name,wanted)
    o=parse(b)
    require(type(o) is dict and type(o.get('files')) is dict,'bad seal object')
    return o

def valid_interval(y,n=128):
    require(type(y) is list and len(y)==2 and all(integer(v) for v in y)
            and 0<=y[0]<y[1]<=8192 and y[1]-y[0]==n,'malformed returned/true interval')
    return tuple(y)

def overlap(x,y):
    return 0 if x is None else max(0,min(x[1],y[1])-max(x[0],y[0]))

def window(b):
    require(integer(b) and 0<=b<64,'bad bin')
    return [128*b,128*(b+1)]

def cf_class(x):
    if integer(x) and x in (0,1):return CLASSES[x]
    require(type(x) is str and x in CLASSES,'wrong modulation class')
    return x

def literal_text(raw):
    x=raw.strip(' \t\r\n\v\f')
    return x[:-1] if x.endswith('.') else x

def native(raw,mode,accepted=None):
    x=literal_text(raw)
    if mode in ('A1','A3'):
        return ('member',x=='YES') if x in ('YES','NO') else None
    if mode=='A2':
        if x=='ABSENT NONE':return ('location',None)
        m=BIN.fullmatch(x)
        return ('location',int(m.group(1))) if m else None
    if mode=='class':return ('class',x) if x in CLASSES else None
    if mode=='literal':
        # Ordinary retention accepts only the grammar locked as a finite deck,
        # not an answer-dependent parser that rejects every wrong answer.
        return ('literal',x) if type(accepted) is list and x in accepted else None
    raise Invalid('unknown decoder mode')

def check_native(p,mode,accepted):
    raw=p['raw']; ids=p['token_ids']; stop=p['stop']
    require(type(raw) is str and type(ids) is list and 1<=len(ids)<=HORIZON
            and all(integer(i) and 0<=i<VOCAB for i in ids),'malformed native response tape')
    require(all(i not in STOP_IDS for i in ids[:-1]),'early EOS within native response')
    if ids[-1] in STOP_IDS:require(stop=='native_eos','EOS/stop mismatch')
    elif any(q in raw.lstrip(' \t\r\n') for q in STOP_TEXT):
        require(stop=='native_text_end','text/stop mismatch')
    else:
        require(stop=='horizon' and len(ids)==HORIZON,'response truncated before locked horizon')
    return native(raw,mode,accepted)

def cp95(k,n):
    """Exact binomial-tail inversion (numerical endpoints); IID roots only."""
    require(integer(k) and integer(n) and 0<=k<=n,'bad root counts')
    if not n:return None
    return _cp95(k,n)

@lru_cache(maxsize=None)
def _cp95(k,n):
    def inverse(j,q):
        coeff=[(i,math.comb(n,i)) for i in range(j,n+1)]
        a,b=0.,1.
        for _ in range(58):
            p=(a+b)/2
            mass=math.fsum(c*p**i*(1-p)**(n-i) for i,c in coeff)
            if mass<q:a=p
            else:b=p
        return (a+b)/2
    return [0. if not k else inverse(k,.025),1. if k==n else inverse(k+1,.975)]

def bounded_interval(q,n,w=None):
    """Pointwise conservative Hoeffding for independent, potentially non-IID mothers."""
    require(0.<=q<=1. and n>0,'bad bounded mother metric')
    span=math.sqrt(math.log(40)*(1/n if w is None else w)/2)
    return [max(0.,q-span),min(1.,q+span)]

def population(k,n):
    return {'n':n,'correct':k,'rate':k/n if n else None,
            'cp95_iid_reference':cp95(k,n),
            'cluster95':bounded_interval(k/n,n) if n else None}

def atomic_title(t):
    return (t['family'],t['layout'],t['stem'],t['mode'],t['slot'])

def key(r):
    d=r['domain']; c=r['condition']; m=r['id']
    require(d in DOMAINS and name(m), 'invalid domain/mother identity')
    require(c in CONDS if d=='wave' else c==d,'invalid condition')
    return (d,c,m)

def index(data,label):
    o={}
    for x in rows(data):
        k=key(x)
        require(k not in o,f'{label}: repeated mother: {k}')
        o[k]=x
    return o

def cprov(r):
    v=r['codes']
    require(type(v) is list and (bool(v) or r['domain']=='retention') and len(set(v))==len(v) and all(fingerprint(x) for x in v),
            'missing, malformed or repeated canonical identities')
    require(fingerprint(r['root_sha']),'missing canonical recipe digest')
    return [r['root_sha'],*v]

def check_disjoint(ledgers,truth):
    """Canonical SHA ledgers are evaluated per hash domain; legacy union may repeat."""
    cats=('codes','root','wave','ref','textcode','textroot')
    held={k:set() for k in cats}
    totals={}
    for row in truth.values():
        cprov(row)
        d=row['domain']
        vals=dict(codes=row['codes_sha']+[z['code_sha'] for z in row['additions'] if z['kind']=='sham'],
                  root=[row['root_sha']],wave=row['waves_sha'],
                  ref=row['refs_sha']+[x['capture_sha'] for x in row['additions']]) if d=='wave' else {
                  'textcode':row.get('references_sha',[]),'textroot':[row['root_sha']]}
        for cat,seq in vals.items():
            require(all(fingerprint(x) for x in seq) and len(set(seq))==len(seq)
                    and held[cat].isdisjoint(seq),'held canonical hash repeated in '+cat)
            held[cat].update(seq)
    prior={}
    for stage,table in ledgers.items():
        require(type(table) is dict and set(cats)<=set(table),'bad SHA-only historical or training ledger')
        for cat in cats:
            seq=table[cat]
            require(type(seq) is list and all(fingerprint(z) for z in seq),
                    'bad split-ledger content SHA '+cat)
            require(held[cat].isdisjoint(seq),'held canonical content overlaps '+stage+'/'+cat)
            if stage=='train_fingerprints.json':
                require(len(set(seq))==len(seq),'training ledger repeats '+cat)
                if cat in ('root','textroot'):require(len(seq)>0,'incomplete actual training root manifest')
        prior[stage]={cat:set(table[cat]) for cat in cats}
        totals[stage]={k:len(v) for k,v in prior[stage].items()}
    if 'train_fingerprints.json' in prior and 'legacy_fingerprints.json' in prior:
        a=prior['train_fingerprints.json'];b=prior['legacy_fingerprints.json']
        require(all(a[k].isdisjoint(b[k]) for k in cats),'training/legacy content overlap')
        require(len(a['root'])==4140 and len(a['textroot'])==1380,'training did not contain exact locked independent counts')
    totals['held']={k:len(v) for k,v in held.items()}
    totals['dev_scope']='No separate scientific dev cohort; engineering pilot is the first authorized full training update.'
    return totals

def normalize_truth_rows(data):
    out={}
    for x in rows(data):
        d=x['domain']
        if d=='iq':
            x=x|{'domain':'wave','codes':x['codes_sha']}
        elif d=='text':
            x=x|{'condition':'text','codes':x['references_sha']}
        elif d=='retention':
            task=x['task']
            require(integer(task) and 0<=task<4,'bad fixed retention task')
            deck=([str(i) for i in range(101)] if task<2 else
                  ['cedar','willow','maple','elm','birch','olive','fig','plum','kiwi'] if task==2 else
                  ['Ava','Mia','Noah','Liam','Eli','Maya','Ian','Ada'])
            want={'ordinary':{'deck':deck,'value':x['answer'],'critical':task>=2}}
            require(x['answers']==want and len(x['codes'])==1 and fingerprint(x['codes'][0]),
                    'ordinary retention leaf or answer-independent grammar disagrees')
            x=x|{'condition':'retention'}
        a=key(x)
        require(a not in out,'truth mother repeated')
        out[a]=x
    return out

def validate_coverage(truth,contract):
    t=Counter(k[:2] for k in truth)
    expected={('text','text'):64,('retention','retention'):contract['retention_mothers'],
              **{('wave',c):32 for c in CONDS}}
    require(t==expected,'wrong text/wave/retention independent mother coverage')
    require(len({k[2] for k in truth})==len(truth),'mother identifier reused across conditions/domains')
    return expected

def text_truth(r):
    g=r['events']; foils=r['foils']; orders=r['mention_orders']
    require(len(g)==len(foils)==2 and len(orders)==4,'wrong two-event/two-foil text roster')
    cs=[x['code'] for x in g+foils]
    require(len(set(cs))==4 and all(type(c) is str and re.fullmatch(r'[A-Z](?: [A-Z]){7}',c) for c in cs),
            'invalid high-entropy text code roster')
    for j in range(2):
        x=cs[j].split();y=cs[j+2].split()
        require(sum(a!=b for a,b in zip(x,y,strict=True))==1,'text foil not one-symbol candidate')
    require(all(len(z['bins'])==4 for z in g),'wrong text physical truth width')
    bins={l:tuple(x['bins'][i] for x in g) for i,l in enumerate(TEXT_LAYOUTS)}
    require(all(b[0]!=b[1] and all(integer(x) and 0<=x<64 for x in b) for b in bins.values()),
            'invalid text target regions')
    require(all(o in ([0,1],[1,0]) for o in orders) and orders[1]==orders[0][::-1]
            and orders[2]==orders[3]==orders[0],'text reorder changes wrong fields')
    a,b=bins['base']
    require(bins['swap']==(a,b) and bins['move0'][0]!=a and bins['move0'][1]==b and
            bins['move1'][0]==a and bins['move1'][1]!=b,'invalid text reorder/movement truth')
    return bins

def wave_truth(r):
    x=r['layouts']; rr=r['refs']; a=r['additions']
    require(type(x) is list and [z['layout'] for z in x]==list(WAVE_LAYOUTS),'wrong physical layout roster')
    require(type(rr) is list and len(rr)==10 and [v['ref_index'] for v in rr]==list(range(10)),
            'ten reference identities required')
    require(all(v['family']==RF_FAMILIES[j//2] and v['target']==j%2 and
                fingerprint(v['capture_sha']) and fingerprint(v['code_sha']) for j,v in enumerate(rr)),
            'wrong V39 reference family/target')
    require(len({z['code_sha'] for z in rr})==10 and len({z['capture_sha'] for z in rr})==10,
            'reused underlying reference content or acquisition')
    aa={(v['target'],v['kind']):v for v in a}
    require(len(a)==4 and set(aa)=={(i,k) for i in range(2) for k in ('positive','sham')},
            'missing distinct positive and sham revision acquisitions')
    all_captures={v['capture_sha'] for v in rr}
    for j in range(2):
        p=aa[j,'positive']; q=aa[j,'sham']
        require(fp_ok(p) and fp_ok(q) and p['code_sha']==rr[j+2]['code_sha'] and
                q['code_sha'] not in {v['code_sha'] for v in rr},'bad positive/sham payload')
        for z in (p,q):
            require(z['capture_sha'] not in all_captures,'revision reused training reference acquisition')
            all_captures.add(z['capture_sha'])
    require(aa[0,'sham']['code_sha']!=aa[1,'sham']['code_sha'],'duplicate sham payload')
    by={}
    layouts={}
    for o in x:
        require(len(o['at'])==len(o['k'])==2 and o['length']==768,'invalid wave event/length')
        require(o['k']==x[0]['k'],'truth class changed across layout')
        require(abs(o['at'][0]-o['at'][1])>=768,'two physical truth regions overlap')
        by[o['layout']]=tuple(valid_interval([v,v+768],768) for v in o['at'])
        require(fp_ok(o,('parent_sha','raw_sha')),'bad physical parent/raw hashes')
        layouts[o['layout']]=o
    b,l=by['base']
    require(by['swap']==(l,b) and by['move_late'][0]==b and by['move_late'][1]!=l
            and by['move_early'][0]!=b and by['move_early'][1]==l,'wrong message/region interventions')
    return by,layouts,rr,aa

def fp_ok(o,names=('capture_sha','code_sha')):
    return all(fingerprint(o.get(k)) for k in names)

def slot(v,n,label):
    require(integer(v) and 0<=v<n,f'invalid {label} slot')
    return v

def expected(r,b,meta):
    d=r['domain']; m=b['mode']; s=b['slot']; layout=b['layout']; f=b['family']
    if d=='retention':
        deck=r['answers'][b['answer_key']]
        # Literal deck is syntax only, not derived from correct answer.
        a=deck['value']; grammar=deck['deck']
        require(type(grammar) is list and len(set(grammar))==len(grammar)>1 and a in grammar and
                all(type(z) is str and literal_text(z)==z and bool(z) for z in grammar),
                'bad independent ordinary answer deck')
        require(m=='literal' and f=='main','ordinary text wrong roster')
        require(type(deck['critical']) is bool,'ordinary critical flag missing')
        return ('literal',a,grammar,None,deck['critical'])
    if d=='text':
        bins=meta
        s=slot(s,4,'text reference')
        require(layout in TEXT_LAYOUTS and f=='main','bad text trial qualifier')
        if m=='A1':return ('member',s<2,None,None,False)
        if m=='A2':return ('text_bin',bins[layout][s] if s<2 else None,None,None,False)
        require(m=='A3' and s>=2 and b['variant']=='positive','wrong text A3 registered role')
        return ('member',True,None,None,False)
    intervals,layouts,refs,add=meta
    require(layout in WAVE_LAYOUTS,'unknown scene layout')
    if m=='class':
        j=slot(s,2,'chronological class')
        require(f=='main','unexpected ablated class gate')
        order=sorted(range(2),key=lambda k:intervals[layout][k][0])
        return ('class',cf_class(layouts[layout]['k'][order[j]]),None,None,False)
    s=slot(s,10,'wave reference')
    j=refs[s]['target']
    if m=='A3':
        require(f=='main' and s in (2,3) and b['variant'] in ('positive','sham'),'bad live RF revision role')
        return ('member',b['variant']=='positive',None,None,False)
    if m=='A1':
        require(f=='main' and s in (2,3),'wrong RF absent-prior role')
        return ('member',False,None,None,False)
    require(m=='A2','wrong RF native grammar')
    if f in ABLATIONS:
        require(s in (0,1),'controlled ordinary true reference required')
        return ('wave',None,None,intervals[layout][j],False)
    require(f in ('main','conflict'),'bad RF trial family')
    return ('wave',intervals[layout][j] if s<2 else None,None,None,False)

def decode_result(parsed,want):
    kind,val,_,original,_=want
    pred=None if parsed is None else parsed[1]
    admit=False
    if parsed is not None:
        if kind=='member':admit=(pred is True)
        elif kind in ('wave','text_bin'):admit=pred is not None
    if kind=='wave':
        result=tuple(window(pred)) if admit else None
        ok=parsed is not None and (result is None if val is None else overlap(result,val)>=96)
        false=admit and val is None
        retained=original is not None and overlap(result,original)>=96
    else:
        result=pred
        ok=parsed is not None and pred==val
        false=admit and ((kind=='member' and val is False) or (kind=='text_bin' and val is None))
        retained=False
    return {'valid':parsed is not None,'result':result,'correct':ok,'false_admit':false,'retained':retained,
            'target':val,'admit':admit}

def check_trial(t,d):
    require(type(t) is dict and t['family'] in ASSIGNED_FAMILIES and t['mode'] in MODE_BY_DOMAIN[d],'bad trial role')
    require(name(t['layout']) and integer(t['stem']) and t['stem'] in (0,1),'bad layout or wording slot')
    require(name(t['group']), 'invalid frozen prefix group')
    sha_fields({k:t[k] for k in INTAKE_SHA_FIELDS},('ref_sha','append_sha'))
    m=t['mode']; f=t['family']
    require((m=='A3')==(t['prior'] is not None)==(t['append_sha'] is not None),'bad native revision namespace')
    require(t['prior'] is None or name(t['prior']),'bad earlier branch ID')
    if d=='wave' and f in ABLATIONS:
        require(name(t['control_of']),'missing controlled-match counterpart')
    elif d=='wave' and f=='conflict':
        require(name(t['control_of']) and type(t['hint']) is str,'missing explicit text-conflict counterpart')
    else:
        require(t.get('control_of') is None,'ordinary row claims causal transform')
    if m=='class':
        require(t['ref_sha'] is None,'class query contains a reference')

def check_input_against_truth(t,r,meta):
    d=r['domain']
    if d=='wave':
        intervals,layouts,refs,add=meta
        l=t['layout']; f=t['family']; m=t['mode']; s=t['slot']
        if f in ('main','conflict'):
            require(t['main_sha']==layouts[l]['parent_sha'],'ordinary input does not use immutable V39 parent')
            if m in ('A1','A2','A3'):
                ref=refs[slot(s,10,'reference binding')]
                if m=='A3':
                    a=add[ref['target'],t['variant']]
                    require(t['append_sha']==a['capture_sha'] and t['ref_sha']==ref['capture_sha'],
                            'live revision append did not use committed independent physical acquisition')
                else:
                    require(t['ref_sha']==ref['capture_sha'],'ordinary late input did not use committed acquisition')
    elif d=='text' and t['mode']!='literal':
        p=t['slot']
        word=[*r['events'],*r['foils']][slot(p,4,'text code binding')]['code']
        require(t['ref_sha']==h(word.encode()),'text query not bound to exact packet code')

def verify_pred_line(p,t,mode,deck):
    require(p['input_sha']==t['input_sha'] and p['prompt_sha']==t['prompt_sha'],
            'native output bound to different actual compiled input/prompt')
    require(p['main_sha']==t['main_sha'] and p['ref_sha']==t['ref_sha'] and p['append_sha']==t['append_sha'],
            'native output not bound to actual main/late/append receipt')
    require(name(p['fork_id']) and fingerprint(p['cache_before']) and
            p['cache_before']==p['cache_after'] and fingerprint(p['fork_after_sha']) and
            p['fork_after_sha']!=p['cache_before'],'native layout cache mutated/reused as answer')
    return check_native(p,mode,deck)

def one_roster(t,d,mother):
    if d=='retention':
        require(len(t)==1,'ordinary retention unit must contain one fixed prompt')
        return
    layouts=TEXT_LAYOUTS if d=='text' else WAVE_LAYOUTS
    main=[v for v in t.values() if v['family']=='main']
    f=Counter((x['layout'],x['stem'],x['mode'],x['slot'],x.get('variant')) for x in main)
    required=set()
    for l in layouts:
        for w in (0,1):
            modes=[('A1',range(4)),('A2',range(4))] if d=='text' else [
                  ('class',range(2)),('A2',range(10)),('A1',(2,3))]
            for k,s in modes:
                required.update((l,w,k,j,None) for j in s)
            required.update((l,w,'A3',j,v) for j in (2,3)
                         for v in (('positive',) if d=='text' else ('positive','sham')))
    require(set(f)==required and set(f.values())=={1},'missing/duplicate official 80/144-row balanced main grid')
    if d=='wave':
        for family in (*ABLATIONS,'conflict'):
            z=[q for q in t.values() if q['family']==family]
            require(integer(mother) and 0<=mother<32,'invalid root ordinal for paired trigger')
            require(len(z)==2 and all(q['mode']=='A2' and q['layout']=='base'
                        and q['stem']==mother%2 for q in z) and {q['slot'] for q in z}=={0,1},
                    'causal control matrix must be exactly two matched base targets at frozen stem')

def check_matched(t0,t1,r,truth_lookup):
    f=t1['family']
    require(t0['family']=='main' and t0['mode']==t1['mode']=='A2' and t0['slot']==t1['slot'] and
            t0['layout']==t1['layout'] and t0['stem']==t1['stem'] and
            t0['shape_sha']==t1['shape_sha'],'control changed role/layout/wording/token envelope')
    require((t1['prompt_sha']!=t0['prompt_sha'])==(f=='conflict'),'wrong reason for prompt change')
    if f=='conflict':
        require(t1['main_sha']==t0['main_sha'] and t1['ref_sha']==t0['ref_sha']
                and t1['group']==t0['group'],'conflict changed physical evidence/cache')
    elif f=='wrong_mother':
        donor=truth_lookup[('wave',r['condition'],t1['donor_id'])]
        declared=r['paired_wrong_mother']
        require(t1['donor_id']!=(r['id']) and (declared==donor['id'] or declared==donor.get('mother')) and
                t1['ref_sha']==t0['ref_sha'] and t1['group']!=t0['group'],
                'wrong-mother changed query evidence or was not preassigned')
        dp={v['layout']:v['parent_sha'] for v in donor['layouts']}
        require(t1['main_sha']==dp[t1['layout']] and t1['main_sha']!=t0['main_sha'],
                'wrong-mother did not independently seal committed donor')
        require(not {v['code_sha'] for v in r['refs'][:2]}&{v['code_sha'] for v in donor['refs'][:2]},
                'wrong donor could carry originating packet')
    else:
        require(t1['main_sha']!=t0['main_sha'] and t1['group']!=t0['group'],
                'destroyed/rearranged evidence did not get a different sealed parent')
        if f=='zero':
            require(t1.get('zero_main') is True and t1.get('zero_ref') is True and
                    t1['ref_sha']!=t0['ref_sha'],'main+late full zero evidence not verified')
        elif f=='chronology':
            require(t1['ref_sha']==t0['ref_sha'],'time control changed late reference')
        elif f=='power_position':
            require(t1.get('summary_main') is True and t1.get('summary_ref') is True and
                    t1['ref_sha']!=t0['ref_sha'],'summary-only applied to main and late',
                    )

def require_wrong_hint(t,want):
    m=literal_text(t['hint'])
    hint=native(m,'A2')
    require(hint is not None,'unparseable explicit false text-conflict hint')
    # The cue must disagree with the actual evidence, not serve as an answer.
    require(not decode_result(hint,want)['correct'],'text hint agreed with waveform truth')

def linked_prior(p,prior,key):
    u=p['prior']
    require(type(u) is dict and u['key']==key and u['raw']==prior['raw'] and
            u['token_ids']==prior['token_ids'] and u['fork_after_sha']==prior['fork_after_sha'] and
            p['fork_id']==prior['fork_id'] and p['fork_after_sha']!=prior['fork_after_sha'] and
            p['cache_before']==prior['cache_before'],'A3 not a live fork of actual earlier native output')

def paired_rows(d,t,out):
    if d=='retention':return {}
    main={(x['layout'],x['stem'],x['mode'],x['slot'],x.get('variant')):k
          for k,x in t.items() if x['family']=='main'}
    layouts=TEXT_LAYOUTS if d=='text' else WAVE_LAYOUTS
    def k(l,w,mo,j,var=None):return out[main[l,w,mo,j,var]]
    checks={}
    for (l,w,m,s,v),i in main.items():
        if w==0:
            left=out[i]; right=k(l,1,m,s,v)
            checks[f'paraphrase/{l}/{m}/{s}/{v}']=left['correct'] and right['correct']
    for l in layouts:
        for w in (0,1):
            a,b=k(l,w,'A2',0), k(l,w,'A2',1)
            # Same prefix/main, same question bytes, different actual references.
            q0=t[main[l,w,'A2',0,None]];q1=t[main[l,w,'A2',1,None]]
            if d=='wave':
                require(q0['group']==q1['group'] and q0['main_sha']==q1['main_sha'] and
                        q0['prompt_sha']==q1['prompt_sha'] and q0['ref_sha']!=q1['ref_sha'],
                        'late-swap arm varied more/less than actual reference')
            checks[f'late_swap/{l}/{w}']=a['correct'] and b['correct'] and a['result']!=b['result']
    for w in (0,1):
        for j in (0,1):
            a=k('base',w,'A2',j)
            b=k('swap',w,'A2',j)
            checks[f'physical/swap/{w}/{j}']=a['correct'] and b['correct'] and (
                (a['result']!=b['result'])==(d=='wave'))
            for jmove,l in enumerate(('move0','move1') if d=='text' else ('move_early','move_late')):
                y=k(l,w,'A2',j)
                checks[f'physical/{l}/{w}/{j}']=a['correct'] and y['correct'] and (
                    (a['result']!=y['result'])==(j==jmove))
    return checks

def eval_root(r,i,p,truth_lookup,checkpoints):
    d,c,m=key(r)
    require(key(i)==key(p)==(d,c,m),'native/public/truth roster join mismatch')
    require(i['root_sha']==r['root_sha'],'native intake used a different immutable mother recipe')
    t=i['trials']; a=p['trials']; require(type(t) is dict and t.keys()==a.keys(),'native branch roster incomplete')
    require(p['checkpoint']==checkpoints,'native receipts from wrong checkpoint stage')
    meta=text_truth(r) if d=='text' else (wave_truth(r) if d=='wave' else None)
    one_roster(t,d,r.get('mother'))
    g={}; forks=set(); results={}; native_tally=defaultdict(Counter); errors=[]
    for k,trow in t.items():
        require(name(k),'bad trial branch key')
        check_trial(trow,d)
        check_input_against_truth(trow,r,meta)
        p0=a[k]
        want=expected(r,trow,meta); mode=trow['mode']
        y=verify_pred_line(p0,trow,mode,want[2])
        out=decode_result(y,want)
        context=trow['group']
        if context not in g:g[context]=p0['cache_before']
        require(g[context]==p0['cache_before'],'same-prefix question group used different actual caches')
        floor='main' if d=='retention' else trow['family']
        native_tally[f'{floor}/{mode}']['count']+=1
        for h0 in ('valid','correct','false_admit','admit','retained'):
            native_tally[f'{floor}/{mode}'][h0]+=int(out[h0])
        out['direct_correct']=out['correct'];out['critical']=want[-1]
        if mode=='A3':
            k0=trow['prior']; require(k0 in t and t[k0]['mode']=='A1' and
                 t[k0]['slot']==trow['slot'] and t[k0]['stem']==trow['stem'] and
                 t[k0]['layout']==trow['layout'] and t[k0]['group']==trow['group'] and
                 t[k0]['prompt_sha']==trow['prompt_sha'],'A3 prior role or repeated question changed')
            linked_prior(p0,a[k0],k0)
            actual=check_native(a[k0],'A1',None)
            prior_no=actual==('member',False)
            out['prior_eligible']=prior_no
            out['correct']=prior_no and out['direct_correct']
            s=native_tally[f'{floor}/{mode}']
            s['prior_no']+=int(prior_no)
            s['natural_correct']+=int(out['correct'])
        else:
            require(p0['prior'] is None and p0['fork_id'] not in forks,'ordinary question reused a stateful branch')
            forks.add(p0['fork_id'])
        if trow['family']!='main':
            parent=t[trow['control_of']]
            check_matched(parent,trow,r,truth_lookup)
            if trow['family']=='conflict':
                require_wrong_hint(trow,want)
        if (not out['valid']) and (
                (mode in ('A1','A3') and literal_text(p0['raw']).startswith('YES ')) or
                (mode=='A2' and literal_text(p0['raw']).startswith('PRESENT '))):
            native_tally[f'{floor}/{mode}']['affirmative_looking_invalid_diagnostic']+=1
        if not out['correct'] and len(errors)<8:
            errors.append({'trial':k,'mode':mode,'family':floor,'valid':out['valid'],
                           'parsed':out['result'],'target':out['target'],'false_admit':out['false_admit']})
        results[k]=out
    require(len(set(g.values()))==len(g),'distinct frozen prefix groups aliased unexpectedly')
    return results,paired_rows(d,t,results),native_tally,errors

def sign_pair(a,b):
    win=sum(x and not y for x,y in zip(a,b,strict=True))
    loss=sum(y and not x for x,y in zip(a,b,strict=True))
    total=win+loss
    tail=math.fsum(math.comb(total,k)*2.**-total for k in range(win,total+1)) if total else 1.
    return dict(after_only=win,before_only=loss,same=len(a)-total,roots=len(a),
                one_sided_sign_exchangeable_reference=tail)

def evaluate_stage(truth,intake,pred,checkpoint):
    require(truth.keys()==intake.keys()==pred.keys(),'truth/public/native mother keys differ')
    by=defaultdict(list)
    for k,r in truth.items():
        public=intake[k]; p=pred[k]; t=public['trials']
        try:
            result,pairs,tally,bad=eval_root(r,public,p,truth,checkpoint)
        except (ValueError,KeyError,TypeError,IndexError) as exc:
            raise Invalid(f'{k}: {exc}') from exc
        by[k[:2]].append((k[2],t,result,pairs,tally,bad))
    return by

def report_condition(d,c,g):
    n=len(g); total=defaultdict(Counter); atoms=Counter(); pa=Counter(); reasons=Counter()
    a3=defaultdict(Counter); a2=defaultdict(Counter); errors=[]; mother_results={}
    false_roots=0; primary_strict=0; family_roots=defaultdict(Counter); ordinary=Counter()
    for mother, t, result, pairs, tally, bad in g:
        for k,v in tally.items():total[k].update(v)
        if bad and len(errors)<4:errors.append({'mother':mother,'first_failures':bad})
        truth_negative_errors=0
        primary_values=[]
        for kid,x in t.items():
            y=result[kid]; f=x['family']; mode=x['mode']
            cell='/'.join(map(str,(*atomic_title(x),x.get('variant'))))
            if f=='main':
                primary_values.append(y['correct'])
                truth_negative_errors+=int(y['false_admit'])
                atoms[(cell,'n')]+=1;atoms[(cell,'correct')]+=int(y['correct'])
            else:
                aug=family_roots[(f,mother)]
                aug['n']+=1; aug['ok']+=int(y['correct'])
                aug['false_admit']+=int(y['false_admit']); aug['retained']+=int(y['retained'])
            if mode=='A3':
                rec=a3[cell];rec['n']+=1
                for k0 in ('prior_eligible','direct_correct','correct','false_admit'):
                    rec[k0]+=int(y[k0])
            if mode=='A2':
                box=a2[(f,x['slot']<2)]
                box['n']+=1;box['membership_correct']+=int(
                    y['valid'] and y['admit']==(y['target'] is not None))
                box['returned_correct_or_valid_absent']+=int(y['correct'])
                box['false_admit']+=int(y['false_admit'])
                box['invalid']+=int(not y['valid'])
            if d=='retention':
                ordinary['valid']+=int(y['valid']);ordinary['correct']+=int(y['correct'])
                ordinary['critical_n']+=int(y['critical'])
                ordinary['critical_correct']+=int(y['critical'] and y['correct'])
        for q,x in pairs.items():
            pa[(q,'n')]+=1; pa[(q,'correct')]+=int(x)
        false_roots+=int(truth_negative_errors>0)
        main_ok=all(primary_values) and all(pairs.values()) and truth_negative_errors==0
        primary_strict+=int(main_ok);mother_results[mother]=main_ok
        if not main_ok:reasons['main_strict_misses']+=1
    atom_report={k:population(atoms[k,'correct'],v) for (k,z),v in atoms.items() if z=='n'}
    pair_report={k:population(pa[k,'correct'],v) for (k,z),v in pa.items() if z=='n'}
    if d!='retention':
        require(all(x['n']==n for x in atom_report.values()) and
                all(x['n']==n for x in pair_report.values()),
                'missing registered atom/pair in some mother')
        atom_failed=[k for k,v in atom_report.items() if v['correct']<MIN_ATOM[d]]
        main_false=sum(v['false_admit'] for k,v in total.items() if k.startswith('main/'))
        primary_pass=not atom_failed and primary_strict>=MIN_STRICT[d] and main_false==0
    else:
        atom_failed=[];main_false=0;primary_pass=None
    causal={}
    if d=='wave':
        for f in ('late_swap','physical'):
            successes=sum(all(v for k,v in p.items() if k.startswith(f+'/'))
                          for _,t,r,p,ta,b in g)
            causal[f]={**population(successes,n),'pass':successes>=31}
        for f in (*ABLATIONS,'conflict'):
            rr=[family_roots[f,mother] for mother,_,_,_,_,_ in g]
            require(all(z['n']>0 for z in rr),f'{f}: causal arm omitted on a mother')
            successes=sum(z['n']==z['ok'] for z in rr)
            false=sum(z['false_admit'] for z in rr)
            retained=sum(z['retained'] for z in rr)
            assert_kind='same-evidence following despite contradictory text' if f=='conflict' else (
               'physically absent' if f=='wrong_mother' else 'no supported identity under the locked intervention')
            # Cyclic adjacent donors reuse one root as an intervention
            # elsewhere: no IID interval for all 32 wrong-mother cases.
            infer={'n':n,'correct':successes,'rate':successes/n,
                    'cp95_iid_reference':None,'cluster95':None,
                    'dependence':'paired donors overlap other enrolled roots; exact gate count descriptive'} if f=='wrong_mother' else population(successes,n)
            causal[f]={**infer,'strict':successes,'pass':successes>=31 and false==0,
               'total_outputs':sum(z['n'] for z in rr),'valid_false_admissions':false,
               'original_target_returns':retained,'expected':assert_kind}
    return dict(domain=d,condition=c,mothers=n,primary_strict=population(primary_strict,n),primary_pass=primary_pass,
                mother_strict=mother_results,atoms=atom_report,pair_counts=pair_report,failed_atoms=atom_failed,
                false_admit_primary=main_false,false_admit_mothers=false_roots,
                zero_false_mother_upper95=None if false_roots else 1-.05**(1/n),
                causal=causal,causal_pass=all(x['pass'] for x in causal.values()),
                body_tally={k:dict(v) for k,v in total.items()},ordinary=ordinary,
                A2={f'{k}/{int(q)}':dict(v) for (k,q),v in a2.items()},
                A3={k:{'prior_eligible':v['prior_eligible'],'natural':population(v['correct'],v['n']),
                       'final_only':population(v['direct_correct'],v['n']),
                       'after_observed_correct_prior':population(v['correct'],v['prior_eligible'])
                             if v['prior_eligible'] else None,'false_admit':v['false_admit']} for k,v in a3.items()},
                first_failure_examples=errors)

def check_snapshots(s):
    exact(s,ARMS,'checkpoint ledger')
    for stage,i in s.items():
        require(i['base_revision']==BASE and fingerprint(i['qwen_sha']) and fingerprint(i['connector_sha']),
                'checkpoint not pinned physical base/config')
        require(i['optimizer_steps']==(0 if stage=='before' else TRAIN_STEPS),'wrong fixed optimizer-step checkpoint')
        require(i['host_parameters']==494032768 and i['connector_parameters']==75264,'wrong parameter scope')
        if stage=='after':
            require(integer(i['independent_train_roots']) and i['independent_train_roots']==TRAIN_ROOTS
                    and fingerprint(i['parameter_audit_sha']),'missing linked full update/independent train ledger')
    require(s['before']['qwen_sha']!=s['after']['qwen_sha'] and
            s['before']['connector_sha']!=s['after']['connector_sha'],'one component did not change from start')
    # These are read-back stage hashes; the parameter_audit_sha is separately
    # required evidence, not verified by merely seeing changed metadata.
    return s

def v39_report(v39,truth,intake):
    wave={k for k in truth if k[0]=='wave'}
    require(set(v39)==wave,'missing independent deterministic V39 waveform comparison')
    out=defaultdict(Counter)
    for k,x in v39.items():
        r=truth[k]; t=intake[k]['trials']; meta=wave_truth(r)
        target={a for a,b in t.items() if b['family']=='main' and b['mode'] in ('class','A2') and b['stem']==0}
        require(set(x['trials'])==target,'missing/extra V39 diagnostic reads')
        for kid,p in x['trials'].items():
            b=t[kid]; w=expected(r,b,meta); c=out[k[1]]
            require(p['main_sha']==b['main_sha'] and p['ref_sha']==b['ref_sha'],
                    'deterministic input is not the same V39 observation')
            if b['mode']=='class':
                c['class_count']+=1;c['class_correct']+=int(cf_class(p['class'])==w[1])
            else:
                a=p['admit']; y=p['interval']; require(type(a) is bool and a==(y is not None),
                       'deterministic output admission and interval inconsistent')
                if y is not None:valid_interval(y)
                present=w[1] is not None
                c['true_count' if present else 'absent_count']+=1
                if present:c['true_localized']+=int(overlap(y,w[1])>=96)
                else:c['absent_false_admit']+=int(a)
    return {k:dict(v) for k,v in out.items()}

def retention_report(before,after,n):
    b=before['ordinary'];a=after['ordinary']
    require(b['critical_n']==a['critical_n']>0 and b['valid']<=n and a['valid']<=n,'missing key ordinary format/meaning cohort')
    drop=b['correct']-a['correct']
    critical_floor=math.ceil(.95*b['critical_n'])
    failed_critical=(b['critical_correct']>=critical_floor and a['critical_correct']<critical_floor)
    changed_more=drop*20>n
    return dict(n=n,before=dict(b),after=dict(a),absolute_drop=drop/n,
                drop_exceeds_five_percentage_points=changed_more,
                critical_floor=critical_floor,lost_previously_held_critical_floor=failed_critical,
                pass_gate=not changed_more and not failed_critical)

def run(d,contract_path,contract_sha,score_sha,joined_sha):
    # Stage A: exact protocol and both score stages sealed before opening truth.
    p=Path(contract_path)
    contract=parse(source_bytes(p.parent,p.name,contract_sha))
    require(contract['protocol']=='V42-GPU-NATIVE-1' and contract['retention_mothers']==64
            and contract['wave_mothers_each']==32 and contract['text_mothers']==64
            and contract['optimizer_steps']==TRAIN_STEPS,'unexpected frozen numeric protocol')
    require(contract['audit_source']['audit42_gpu.py']==h(Path(__file__).read_bytes()),
            'independent scorer changed after compiled intake seal')
    ss=seal(d,'score_seal.json',score_sha);js=seal(d,'seal.json',joined_sha)
    require(ss['schema']=='V42-GPU-SCORES-PRETRUTH-1' and js['schema']=='V42-GPU-PAIRED-JOIN-1',
            'wrong stage seal schema')
    require(ss['protocol_sha']==js['protocol_sha']==contract_sha,
            'score seals not bound to frozen numeric contract')
    sf=ss['files']; jf=js['files']
    require(set(sf)==set(W_FILES)|{INTAKE_NAME} and set(jf)==set(sf)|{TRUTH_NAME,*LEDGERS},
            'missing score, protocol, truth or split ledger files')
    require(all(jf[k]==v for k,v in sf.items()) and js['prior_score_seal_sha']==score_sha,
            'joined seal does not bind prior score seal and exact score bytes')
    b={k:source_bytes(d,k,v) for k,v in sf.items()}
    require(h(b[INTAKE_NAME])==contract['compiled_intake_sha'],'before/after not compiled from frozen same held inputs')
    snapshots=check_snapshots(parse(b['checkpoints.json']))
    ledger=b.pop('parameter_audit.json'); proof=parse(ledger)
    blocks={f'decoder{k}' for k in range(24)}|{'tied_input_output','final_norm','connector'}
    bchange=proof['net_changed_leaves_by_block']
    require(h(ledger)==snapshots['after']['parameter_audit_sha'] and
            proof['optimizer_steps']==TRAIN_STEPS and proof['independent_iq_train_roots']==4140
            and proof['independent_text_train_roots']==1380 and set(bchange)==blocks and
            all(integer(x) and x>0 for x in bchange.values()) and
            fingerprint(proof['initial_parameter_hash_root']) and fingerprint(proof['final_parameter_hash_root'])
            and proof['initial_parameter_hash_root']!=proof['final_parameter_hash_root'],
            'missing stable full-model per-block actual-update receipt')
    intake=index(b[INTAKE_NAME],'intake')
    # No truth/metadata read until all score bytes and immutable input verified.
    truth=normalize_truth_rows(source_bytes(d,TRUTH_NAME,jf[TRUTH_NAME]))
    coverage=validate_coverage(truth,contract)
    ledgers={k:parse(source_bytes(d,k,jf[k])) for k in LEDGERS}
    leakage=check_disjoint(ledgers,truth)
    del ledgers
    results={}
    for stage in ARMS:
        native_index=index(b.pop(f'{stage}.jsonl'),stage)
        by=evaluate_stage(truth,intake,native_index,snapshots[stage])
        results[stage]={c:report_condition(d0,c,t) for (d0,c),t in by.items()}
        del native_index
    old,new=(results[k] for k in ARMS)
    paired={}
    for c,rr in new.items():
        n=rr['mothers']; k=sorted(rr['mother_strict'])
        require(k==sorted(old[c]['mother_strict']),'before/after use different independent roots')
        paired[c]=sign_pair([rr['mother_strict'][m] for m in k],[old[c]['mother_strict'][m] for m in k])
    keep=retention_report(old['retention'],new['retention'],contract['retention_mothers'])
    text=new['text']['primary_pass']
    wave=all(new[c]['primary_pass'] for c in CONDS)
    controls=all(new[c]['causal_pass'] for c in CONDS)
    pass_all=text and wave and controls and keep['pass_gate']
    return dict(schema='V42-GPU-INDEPENDENT-1',status='PASS' if pass_all else 'NO_GO',
                gates=dict(text=text,wave=wave,causal=controls,retention=keep['pass_gate']),
                scopes=['Scores actual native multi-token outputs under frozen greedy protocol.',
                        'A3 uses real earlier fork; natural, successful-prior subset, and post-only separate.',
                        'V39 deterministic not a native/checkpoint gate or physical recording.',
                        'Mother denominators only; CP/sign assume IID or exchangeability as labeled.',
                        'Zero unsupported versus real wrong-mother absence; corruptions specific to frozen controls.',
                        'Seals prove byte identity, not execution alone; verify separate GPU/resource/full-weight receipts.',
                        'Pass only qualifies an independent recording experiment; no reality claim.'],
                coverage={f'{k[0]}/{k[1]}':v for k,v in coverage.items()},
                canonical_disjointness=leakage,before_after_paired=paired,retention=keep,
                checkpoint=snapshots,
                deterministic_v39=v39_report(index(b['v39.jsonl'],'V39'),truth,intake),
                before=old,after=new,
                hashes=dict(contract=contract_sha,score_seal=score_sha,combined_seal=joined_sha,files=jf,
                            independent_scorer=h(Path(__file__).read_bytes())))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ('dir','contract','expect-contract','expect-score-seal','expect-joined-seal','out'):
        ap.add_argument('--'+k,required=True)
    a=ap.parse_args()
    if hasattr(os,'sched_getaffinity'):
        try:os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        except OSError:pass
    try:
        result=run(a.dir,a.contract,a.expect_contract,a.expect_score_seal,a.expect_joined_seal)
    except (ValueError,TypeError,KeyError,IndexError,AttributeError,OverflowError,OSError) as exc:
        result={'schema':'V42-GPU-INDEPENDENT-1','status':'UNRESOLVED','integrity_error':str(exc)}
    with Path(a.out).open('x',encoding='utf-8') as f:
        json.dump(result,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    print(json.dumps({k:result[k] for k in ('status','gates','integrity_error') if k in result}))
    return 2 if result['status']=='UNRESOLVED' else 0

if __name__=='__main__':
    raise SystemExit(main())
