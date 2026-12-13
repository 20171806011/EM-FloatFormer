"""Build, challenge and discard an ephemeral, synthetic EBQ run."""
from copy import deepcopy
import json
from pathlib import Path
from secrets import SystemRandom
import sys
from types import ModuleType

sys.path.insert(0,str(Path(__file__).resolve().parent))
from producer import (Block, Fork, Monitor, Runner, admit, grouping, hx, need, pack,
                      project, reply, token)


def get_join(folder):
    d = Path(folder).resolve(strict=True)
    data = (d/'audit.py').read_bytes()
    need(hx((d/'SHA256SUMS').read_bytes())==
         '14da73c50235c276a8610977c0e04be1547565c9bf98d049a0d84fff44d634b7','WRONG_RELEASE')
    need(hx(data)=='2f92fd605e0b6c6a4da4fe41f3adc80e9780383b39f97b0f3235f3a897d47c7f',
         'WRONG_SCORER')
    mod = ModuleType('sealed_join')
    mod.__file__ = str(d/'audit.py')
    exec(compile(data,mod.__file__,'exec'),mod.__dict__)
    return mod


def fixture():
    plan = dict(questions=[token() for _ in range(3)],excluded_questions=[token()],
                excluded_parents=[token()],groups=[])
    roster, data = {}, {}
    for x, ref in (((-4,3,-1),'010'),((4,3,1),'111')):
        rec = [token() for _ in range(4)]
        inv = ['1' if b=='0' else '0' for b in ref]
        p = token()
        plan['groups'].append(dict(parent=p,records=rec,
                     labels=[list(ref),inv,list(ref),['UNIDENTIFIABLE']*3]))
        roster[p] = ['SIM',[[],[],[],[]]]
        for r,mult in zip(rec,(1,-1,2,0)):
            data[r] = bytes(128+v*mult for v in x).hex()
    return plan,roster,data


def new_run(f):
    run = Runner(*f)
    for record in f[2]:
        run.encode(record)
    return run


def produce(f):
    r = new_run(f)
    batches = []
    for rec in f[2]:
        # There is no order selection or release before all encoder calls return.
        order = [0,1,2]
        SystemRandom().shuffle(order)
        for j in order:
            branch = r.issue(rec)
            r.read(rec,branch,j)
            batches.append(branch)
    tape,anchor = r.finish()
    need(len({id(b.snapshot) for b in batches})==24,'SHARED_BRANCH')
    need(len({v.state for v in r.roots.values()})==5,'NORMALIZATION')
    return r.monitor,anchor,tape


def reassign(plan, files, j):
    trace = json.loads(files[1])
    bases = [g['records'][0] for g in plan['groups']]
    seals = {e['seal'] for e in trace if e['op']=='seal' and e['record'] in bases}
    x,y = [e for e in trace if e['op']=='ask' and e['seal'] in seals
           and e['question']==plan['questions'][j]]
    x['example_id'],y['example_id'] = y['example_id'],x['example_id']
    return files[0],pack(trace),files[2]


def check(join):
    negatives = {}
    def block(name, code, call):
        try:
            call()
        except (Block,join.Reject) as error:
            need(str(error)==code,'UNEXPECTED_BLOCK')
            negatives[name]=code
        else:
            raise AssertionError(name+' not blocked')

    context = fixture()
    plan,roster,data = context
    m,anchor,log = produce(context)
    files = project(m,anchor,log,*context)
    score = admit(join,m,anchor,log,*context,files)
    need((score['rows'],score['roots'],score['all_roles_all_questions'])==(24,8,2),'BASELINE')
    need(score['control_counts']==dict(donor_flips=6,nuisance_stable=6,true_rejections=6,
                false_rejections=0,unsupported_claims=0),'CONTROLS')
    need(not any(grouping(roster,[]).values()),'NOT_A_FIELD_RUN')
    key = lambda triple: dict(zip(('plan','events','emit'),map(hx,triple)))
    self_supplied = {}
    for j,case in [(1,'equal_value'),(0,'opposite_value')]:
        forged = reassign(plan,files,j)
        need(forged[1]!=files[1] and forged[2]==files[2],'WRONG_SWAP')
        after = join.joint(*forged,key(forged))
        need(after['role_hits']['base']['all_three']==(2 if j==1 else 0),'BINDING')
        need((after==score)==(j==1),'EQUAL_VALUE_TEST')
        self_supplied[case]=after['role_hits']['base']['all_three']
        block('original_external_'+case,'UNBOUND_FILE',
              lambda:join.joint(*forged,key(files)))
        block('observed_'+case,'POST_HOC_ASSIGNMENT',
              lambda:admit(join,m,anchor,log,*context,forged))
    # A dishonest replacement collector could even re-bind the same-value
    # rows before certifying. Do not infer their true origins from its own tag.
    swapped = reassign(plan,files,1)
    altered = deepcopy(log)
    ids = {g['records'][0] for g in plan['groups']}
    seals = {row[2] for row in altered[1:17:2] if row[1] in ids}
    l,r = [row for row in altered[17:-1:2] if row[1] in seals and row[3]==plan['questions'][1]]
    l[4],r[4] = r[4],l[4]
    fake = Monitor(altered[0])
    for row in altered[1:-1]:
        fake.append(row)
    _,forged_anchor = fake.finish()
    need(admit(join,fake,forged_anchor,altered,*context,swapped)==score,'UNTRUSTED_REBIND')
    block('reissued_equal_rebind','UNREGISTERED_ATTESTER',
          lambda:admit(join,fake,anchor,altered,*context,swapped))
    edited = deepcopy(log)
    edited[17][4],edited[19][4] = edited[19][4],edited[17][4]
    block('trace_rebind','EDITED_TAPE',lambda:admit(join,m,anchor,edited,*context,files))
    block('last_return_dropped','EDITED_TAPE',lambda:m.authenticate(log[:-2],anchor))
    alt = Monitor(log[0])
    for row in log[1:-1]:
        alt.append(row)
    _,alt_anchor = alt.finish()
    # Original failed check retained: an independently re-attested transcript
    # validates if the entire trust reference can be substituted as well.
    need(admit(join,alt,alt_anchor,log,*context,files)==score,'CONTROL_REATTEST')
    block('different_attester','UNREGISTERED_ATTESTER',
          lambda:admit(join,alt,anchor,log,*context,files))

    # Use two actual reads with byte-identical payloads: response cannot be replayed.
    seen = {}
    for i in range(17,65,2):
        n,raw = log[i][5:]
        wire = bytes.fromhex(log[i+1][2])
        if raw in seen:
            stale = seen[raw]
            need(stale[32:]==wire[32:] and stale[:32]!=wire[:32],'STALE_TEST')
            block('stale_reply_same_payload','WRONG_CALL',
                  lambda:reply(n,bytes.fromhex(raw),stale))
            break
        seen[raw] = wire
    else:
        raise AssertionError('expected repeated state and question')

    base,_,gain,_ = plan['groups'][0]['records']
    bad = Runner(*context)
    block('early_query','EARLY_QUESTION',lambda:bad.issue(base))
    # Each fault trial is independent. Never resume an aborted experiment.
    for trial,reason in [('spent','REUSED_BRANCH'),('impostor','UNISSUED_BRANCH'),
                         ('equal_other_root','NOT_THIS_ROOT')]:
        bad = new_run(context)
        first=bad.issue(base)
        bad.read(base,first,0)
        live=bad.issue(gain if trial=='equal_other_root' else base)
        need(live.snapshot==first.snapshot,'FAULT_NOT_EQUAL')
        candidate = {'spent':first,'impostor':Fork(first.parent,live.ticket,first.snapshot),
                     'equal_other_root':live}[trial]
        block(trial,reason,lambda:bad.read(base,candidate,1))
        need(len(bad.nonces)==9,'REJECTED_BRANCH_REACHED_WORKER')
        block('resume_'+trial,'ABORTED',bad.finish)
    fake = deepcopy(roster)
    fake[plan['groups'][0]['parent']] = ['MOCK_REC',[['fake'] for _ in range(4)]]
    block('relabel_as_measured','HEADER',lambda:admit(join,m,anchor,log,plan,fake,data,files))
    block('supply_as_measured','SIM_ONLY',lambda:Runner(plan,fake,data))
    corrupt = dict(data)
    corrupt[base] = data[gain]  # equal normalized contents, different actual input
    block('input_swap','HEADER',lambda:admit(join,m,anchor,log,plan,roster,corrupt,files))
    # Separate abstract ancestry fixture; no recordings, no physical validation.
    def src(base,donor=None,kind='MOCK_REC'):
        family=[[base] for _ in range(4)]
        if donor:
            family[1].append(donor)
        return [kind,family]
    inventory = {'a':src('A','D'),'a_repeat':src('A'),'b':src('B','D'),
                 'c':src('C'),'inj':src('E',kind='MOCK_INJ'),
                 'sim':['SIM',[[],[],[],[]]]}
    counts = grouping(inventory,{'dev'})
    need(counts==dict(nominal=4,distinct=3,components=2),'GROUP_TEST')
    block('donor_intersects_dev','CROSS_SPLIT',lambda:grouping(inventory,{'D'}))
    omitted = deepcopy(inventory)
    omitted['c'][1][2]=[]
    block('dropped_gain_parent','MISSING_ANCESTRY',lambda:grouping(omitted,[]))
    return dict(scope='SIMULATION_ONLY',real_acquisitions=0,
                accepting_replacement_attester_with_own_anchor=True,
                accepting_equal_rebind_with_replaced_trust_reference=True,
                successful_run=dict(sealed_roots=score['roots'],contents=5,
                    fresh_branch_processes=score['rows'],worker_calls=(len(log)-2)//2,
                    whole_panels=score['all_roles_all_questions'],
                    controls=score['control_counts']),
                hypothetical_groups=counts,rejection_count=len(negatives),blocked=negatives,
                self_supplied_replacements_base_triples=self_supplied)


if __name__=='__main__':
    print(json.dumps(check(get_join(sys.argv[1])),sort_keys=True,indent=2))
