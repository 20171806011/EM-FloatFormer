#!/usr/bin/env python3
"""Exact synthetic tests; no producer, weights or production imports."""
from collections import Counter, defaultdict
from copy import deepcopy
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HOME = Path(__file__).resolve().parent
sys.path.insert(0, str(HOME))
import audit as a


def check(cond, msg='test failure'):
    if not cond:
        raise AssertionError(msg)


def encode(s):
    return (json.dumps(s, sort_keys=True, separators=(',',':')) + '\n').encode()


def token(*args):
    # Deterministic stand-in only: production IDs must come from a blinded monitor.
    return a.digest(encode(['DEMO_ONLY',*args]))[:32]


def build(odd):
    """One public byte stream with two possible *different* monitor histories."""
    qs = [token('q',j) for j in range(3)]
    p = dict(questions=qs, groups=[], excluded_questions=[token('old')],
             excluded_parents=[token('dev')])
    emit = []
    events = []
    anchor = {}
    full = []
    for h in range(4):
        a0, a1 = h >> 1, h & 1
        rec = [token('r',h,i) for i in range(4)]
        lab = ['0','1','0']
        labels = [lab[:],['1','0','1'],lab[:],['UNIDENTIFIABLE']*3]
        p['groups'].append(dict(parent=token('p',h), records=rec, labels=labels))
        table = []
        for r, record in enumerate(rec):
            seal = token('s',h,r)
            errors = (a0,a1,a0^a1^odd)
            answers = ['ABSTAIN' if r==3 else str(int(labels[r][j]) ^ errors[j])
                       for j in range(3)]
            # Existential transducer: state can contain this whole answer tuple;
            # a question selects one coordinate without mutating that state.
            state = a.digest(encode(['toy-table',record,answers]))
            events.append(dict(op='seal',record=record,seal=seal,state=state))
            for j, q in enumerate(qs):
                owner = (h ^ 2) if odd and j==2 else h
                k = token('row',owner,r,j)
                events.append(dict(op='ask',seal=seal,question=q,example_id=k,
                                   before=state,after=state))
                emit.append(dict(example_id=k, raw_output=answers[j]))
                anchor[k] = (r,q,labels[r][j])
                table.append((answers[j],labels[r][j]))
        full.append(table)
    emit.sort(key=lambda e: e['example_id'])
    return (p,events,emit), anchor, full


def pack(t):
    p, e, w = t
    return (encode(p), encode(e), b''.join(map(encode,w)))


def expected(args):
    return {k:a.digest(x) for k,x in zip(('plan','events','emit'),args)}


def cli(args, lock, rc):
    with TemporaryDirectory() as td:
        paths = [Path(td)/k for k in ('plan','events','emit','extern')]
        for f,x in zip(paths,(*args,encode(lock))):
            f.write_bytes(x)
        ret = subprocess.run([sys.executable,'-I','-B', str(HOME/'audit.py'),
                              '--join', *map(str,paths)], capture_output=True, check=False)
        check(ret.returncode == rc and not ret.stderr, 'CLI failure')
        return a.load(ret.stdout)


def minimal():
    # Multisets of three-bit correctness rows; both-success + marginals determine
    # each binary pair table at fixed n. Histories and roles are not enumerated here.
    result = {}
    for n in range(1,5):
        entries = defaultdict(set)
        total = 0
        for obs in combinations_with_replacement(range(8),n):
            total += 1
            k = tuple(sum((x & m)==m for x in obs) for m in (1,2,4,3,5,6))
            entries[k].add(obs.count(7))
        diff = {k:v for k,v in entries.items() if len(v)>1}
        check(diff == ({} if n<4 else {(2,2,2,1,1,1):{0,1}}))
        result[n] = dict(multisets=total, ambiguous_signatures=len(diff))
    return result


def examine():
    left, truth, tbl = build(0)
    right, truth2, tbl2 = build(1)
    x, y = pack(left), pack(right)
    check(truth == truth2 and len(truth)==48)
    check(x[0] == y[0] and x[1]!=y[1] and x[2] == y[2])
    # All twelve positions, not just pairs *within* a role.
    for n in [1,2]:
        for cols in combinations(range(12),n):
            def marginal(z):
                return Counter(tuple(row[i] for i in cols) for row in z)
            check(marginal(tbl) == marginal(tbl2))
    scores = []
    for i,data in enumerate((x,y)):
        s = a.joint(*data,expected(data))
        check(cli(data,expected(data),0) == s)
        check(s['parents']==4 and s['roots']==16 and s['rows']==48)
        for role in a.ROLES[:3]:
            check(s['role_hits'][role] == dict(single=[2]*3, both=[1]*3,
                                               all_three=1-i,no_correct=i))
        check(s['role_hits']['masked']==dict(single=[4]*3,both=[4]*3,all_three=4,no_correct=0))
        check(s['control_counts']==dict(donor_flips=12,nuisance_stable=12,
                                        true_rejections=12,false_rejections=0,
                                        unsupported_claims=0))
        check(s['all_roles_all_questions']==1-i)
        scores.append(s)
    check(cli(y,expected(x),2)=={'error':'UNBOUND_FILE','score':None})
    failures = {}
    def reject(name,args,code,lock=None):
        try:
            a.joint(*args,expected(args) if lock is None else lock)
        except a.Reject as exc:
            check(str(exc)==code, name+': '+str(exc))
            failures[name] = code
        else:
            raise AssertionError(name+' was accepted')

    def mutation(name, code, op):
        obj = deepcopy(left)
        op(*obj)
        reject(name,pack(obj),code)

    # Structural mutations are re-hashed on purpose, to isolate schema gates.
    mutation('omit_emit','MISSING_OR_REUSED_EMIT',lambda p,e,t:t.pop())
    mutation('orphan','INCOMPLETE_JOIN',lambda p,e,t:t.append(
             dict(example_id=token('extra'),raw_output='0')))
    mutation('duplicate_id','DUPLICATE_ROW_ID',lambda p,e,t:t.append(t[0]))
    mutation('leak_issue','FIELD_SET',lambda p,e,t:t[0].update(issue='TIMING'))
    mutation('leak_truth','FIELD_SET',lambda p,e,t:t[0].update(target='0'))
    mutation('leak_q_id','ALIASED_NAMESPACE',lambda p,e,t:t[0].update(example_id=p['questions'][0]))
    mutation('leak_parent','ALIASED_NAMESPACE',lambda p,e,t:e[0].update(seal=p['groups'][0]['parent']))
    mutation('parent_absent','FIELD_SET',lambda p,e,t:p['groups'][0].pop('parent'))
    mutation('dev_parent','PARENT_OVERLAP',lambda p,e,t:p['excluded_parents'].append(
             p['groups'][0]['parent']))
    mutation('dev_question','INELIGIBLE_QUESTION',lambda p,e,t:p['excluded_questions'].append(
             p['questions'][0]))
    mutation('same_physical_key','RECORD_ROSTER',lambda p,e,t:p['groups'][1].update(
             records=p['groups'][0]['records']))
    mutation('duplicate_group','PARENT_OVERLAP',lambda p,e,t:p['groups'].append(p['groups'][0]))
    mutation('missing_masked_truth','INCOMPLETE_REFERENCE',
             lambda p,e,t:p['groups'][0]['labels'].pop())
    mutation('wrong_nuisance_truth','UNSUPPORTED_REFERENCE',
             lambda p,e,t:p['groups'][0]['labels'][2].__setitem__(0,'1'))
    mutation('question_before_seal','NO_EARLIER_SEAL',lambda p,e,t:e.insert(0,e.pop(1)))
    mutation('second_prefill','RESEAL_OR_FOREIGN',
             lambda p,e,t:e.insert(3,dict(e[0],seal=token('new'))))
    mutation('different_before','STATE_DRIFT',lambda p,e,t:e[1].update(before='0'*64))
    mutation('different_after','STATE_DRIFT',lambda p,e,t:e[3].update(after='1'*64))
    mutation('q3_repeat','FOREIGN_OR_REPEATED_QUESTION',
             lambda p,e,t:e[3].update(question=e[2]['question']))
    mutation('q3_text','FOREIGN_OR_REPEATED_QUESTION',
             lambda p,e,t:e[3].update(question=token('bare-text')))
    mutation('same_output_twice','MISSING_OR_REUSED_EMIT',
             lambda p,e,t:e[3].update(example_id=e[2]['example_id']))
    mutation('missing_question','INCOMPLETE_JOIN',lambda p,e,t:e.pop())
    mutation('malformed_answer','MALFORMED_PREDICTION',lambda p,e,t:t[0].update(raw_output=''))
    reject('duplicate_json_field',(x[0],x[1],b'{"raw_output":"0",'+x[2][1:]),'DUPLICATE_KEY')
    reject('nonfinite',(x[0],b'[NaN]',x[2]),'NONFINITE_NUMBER')
    reject('truncated',(x[0],x[1],x[2][:-1]),'MISSING_OR_TRUNCATED')
    reject('uncommitted_trace',y,'UNBOUND_FILE',expected(x))
    reject('uncommitted_plan',(x[0]+b' ',x[1],x[2]),'UNBOUND_FILE',expected(x))
    reject('uncommitted_emit',(x[0],x[1],x[2]+b' '),'UNBOUND_FILE',expected(x))
    # Resign both malformed streams, and exercise the actual CLI, not just joint().
    first, rest = x[2].split(b'\n',1)
    prefix = first.split(b'"raw_output":')[0]
    huge = prefix + b'"raw_output":1e9999999999999999999}\n' + rest
    bare = first + b'\r' + rest
    for name,raw,code in [('huge_exponent',huge,'INVALID_DECIMAL'),
                          ('isolated_cr',bare,'BARE_CR')]:
        z = x[0],x[1],raw
        reject(name,z,code)
        check(cli(z,expected(z),2)==dict(error=code,score=None), name)
    crlf = x[0],x[1],x[2].replace(b'\n',b'\r\n')
    check(cli(crlf,expected(crlf),0)==scores[0], 'valid CRLF must remain valid')
    good = deepcopy(left)
    for row in good[2]:
        if row['example_id']==token('row',0,0,0):
            row['raw_output']='ABSTAIN'
        if row['example_id']==token('row',0,3,0):
            row['raw_output']='1'
    test = pack(good)
    c = a.joint(*test,expected(test))['control_counts']
    check(c==dict(false_rejections=1,unsupported_claims=1,true_rejections=11,
                  donor_flips=11,nuisance_stable=11))
    return dict(public_emit_sha256=a.digest(x[2]), plan_sha256=a.digest(x[0]),
                event_sha256=[a.digest(x[1]),a.digest(y[1])], same_emits=True,
                same_role_question_truth_by_row=True,
                identical_single_answer_truth_tables=12,
                identical_paired_answer_truth_tables=66,
                minimal_binary_check= minimal(), bad_binding_cli_exit=2,
                malformed_cli_exit={'huge_exponent':2,'isolated_cr':2},
                crlf_equal_to_lf=True,
                structural_rejections=failures, separately_counted_errors=c,
                even=scores[0], odd=scores[1])


if __name__=='__main__':
    print(json.dumps(examine(),sort_keys=True,indent=2))
