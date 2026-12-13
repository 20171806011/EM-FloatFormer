#!/usr/bin/env python3
"""Read-only, fail-closed audit. This module does not import the production code."""
from collections import Counter
from decimal import Decimal, DecimalException
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import sys

HEAD = '5ea5e506a50150384ed3d11753586011fe3397c3'
S = 'research/stage10/'
V = 'research/stage14_open_signal/'
ARM = ('S0 S2 S3 A3 A5_erased A5_erased_keep_flags A5_swapped '
       'S3_static_prefix_only S3_no_dynamic_read S3_fixed_qt S3_alpha_only '
       'S3_beta_only S3_both_gates_off').split()
PRED = {a: S + 'qwen/gate1_emit/' + a + '.jsonl' for a in ARM}
MAN = S + 'qwen/gate1_emit_manifest.json'
OLD = S + 'verdict/qwen_gate1_adjudication.json'
STAT = V + 'v2j_a_guarded_archive/stats/frozen.json'
HOST = V + 'v2j_c_cpu_cache_fork/host/cpu.json'
TOY = V + 'v2j_c_cache_evidence/receipt/sample_result.json'
FILES = {MAN, OLD, STAT, HOST, TOY} | set(PRED.values())
ROLES = ('base', 'donor', 'nuisance', 'masked')
HERE = Path(__file__).resolve().parent


class Reject(ValueError):
    pass


def need(cond, code):
    if not cond:
        raise Reject(code)


def unique(items):
    m = dict(items)
    need(len(m) == len(items), 'DUPLICATE_KEY')
    return m


def invalid(_):
    raise Reject('NONFINITE_NUMBER')


def load(raw):
    try:
        return json.loads(raw.decode('utf-8'), object_pairs_hook=unique,
                          parse_float=Decimal, parse_constant=invalid)
    except DecimalException as exc:
        # Decimal rejects sufficiently large exponents before field validation.
        raise Reject('INVALID_DECIMAL') from exc


def exact(obj, names):
    need(type(obj) is dict and set(obj) == set(names.split()), 'FIELD_SET')


def rows(raw):
    need(raw and raw.endswith(b'\n'), 'MISSING_OR_TRUNCATED')
    result = {}
    # A bare CR is neither a record boundary nor JSON whitespace here.
    # Keep the bytes opaque until each physical LF/CRLF line is delimited.
    for line in raw.split(b'\n')[:-1]:
        if line.endswith(b'\r'):
            line = line[:-1]
        need(b'\r' not in line, 'BARE_CR')
        need(line.strip(), 'EMPTY_ROW')
        r = load(line)
        exact(r, 'example_id raw_output')
        k = r['example_id']
        need(type(k) is str and k and type(r['raw_output']) is str, 'BAD_EMIT')
        need(k not in result, 'DUPLICATE_ROW_ID')
        result[k] = r['raw_output']
    return result


def digest(raw):
    return sha256(raw).hexdigest()


def read_snapshot(directory):
    """Only explicitly enumerated regular files. No globbing or production imports."""
    base = Path(directory).resolve(strict=True)
    lock = load((HERE/'sources.json').read_bytes())
    need(lock['revision'] == HEAD and set(lock['files']) == FILES, 'PIN_LIST')
    payload = {}
    for path in sorted(FILES):
        f = base/path
        need(f.resolve(strict=True) == f and f.is_file() and f.stat().st_size < 400000,
             'BAD_SOURCE_PATH')
        data = f.read_bytes()
        oid = sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        need(oid == lock['files'][path], 'GIT_BLOB_MISMATCH')
        payload[path] = data
    return payload


def inventory(directory):
    raw = read_snapshot(directory)
    need(len(set(map(digest,raw.values()))) == 17 and
         raw[PRED['A5_erased']] == raw[PRED['S3_both_gates_off']], 'BLOB_MULTIPLICITY')
    decl = load(raw[MAN])
    named = [r for r in decl['artifacts'] if r['role'].startswith('gate1_blind_pred_')]
    need(len(named) == 13 and {r['arm'] for r in named} == set(ARM), 'ARMS')
    by_id = {}
    for f in named:
        name = f['arm']
        need(PRED[name] == f['path'], 'ARM_PATH')
        data = raw[PRED[name]]
        need(len(data) == f['bytes'] and digest(data) == f['sha256'], 'ARM_COMMIT')
        by_id[name] = set(rows(data))
    shared = set.intersection(*by_id.values())
    universe = set.union(*by_id.values())
    prior = load(raw[OLD])['gate1_blind_adjudication']
    need(len(shared) == len(universe) == prior['n'] == 256, 'ID_PANEL')
    stat = load(raw[STAT])
    host = load(raw[HOST])
    profiles = host['measurements']['profiles']
    per = [dict(pages=x['pages'], one_encode=x['encode_once'],
                prefills=x['ebq']['root_prefill_count'],
                path_keys=sorted(x['ebq']['paths']), order=x['ebq']['order'],
                text_interposed=x['ebq']['interleaved_plain']) for x in profiles]
    toy = load(raw[TOY])
    # Schema-specific negative finding: no independent enrollment+seal join is in
    # these fixed documents. Do not reuse this conclusion for an unknown revision.
    return dict(revision=HEAD, checked_blobs=len(raw),
                sha256={k:digest(v) for k,v in raw.items()},
                stage10=dict(arm_counts={k:len(v) for k,v in by_id.items()},
                            rows=sum(map(len,by_id.values())), common_example_ids=len(shared),
                            prediction_fields=['example_id','raw_output'],
                            swapped_dual_scoring=sorted(prior['a5_swapped_dual_scoring']),
                            old_decision=prior['verdict']),
                v2j_a=dict(unit=stat['unit'], new_fits=stat['new_fit_count'],
                           new_fit_status=stat['new_fit_status'],
                           ordered_slice_digests=len(stat['ordered_slice_identity']),
                           independent_parent_confirmation=stat['independent_parent_confirmation'],
                           old_decision=stat['decision'], classification=stat['classification']),
                v2j_c=dict(real_4b=host['real_4b'], profiles=per,
                           separate_receipt=dict(scope=toy['scope'],
                             schedule_roots=toy['independent_schedule_roots'],
                             reference_rebuilds=toy['fresh_reference_roots'],
                             measurement_positions=toy['primary_positions'],
                             question_keys=sorted({x['question'] for x in toy['primary']}))),
                historical_status='NOT_IDENTIFIABLE_FROM_AUDITED_FILES',
                historical_joint_score=None, historical_eligible_roots=None)


def opaque(x):
    need(type(x) is str and re.fullmatch('[0-9a-f]{32}', x), 'BAD_KEY')
    return x


def hash64(x):
    need(type(x) is str and re.fullmatch('[0-9a-f]{64}', x), 'BAD_DIGEST')
    return x


def distinct(values):
    need(type(values) is list and len(set(map(opaque, values))) == len(values),
         'DUPLICATE_OR_MISSING_KEY')
    return set(values)


def joint(plan_bytes, event_bytes, emit_bytes, external):
    """Small binary synthetic contract. The three digests come from the auditor.
    Authenticity and completeness of enrollment/trace are external assumptions."""
    exact(external, 'plan events emit')
    for key, data in zip(('plan','events','emit'), (plan_bytes,event_bytes,emit_bytes)):
        need(hash64(external[key]) == digest(data), 'UNBOUND_FILE')
    plan = load(plan_bytes)
    exact(plan, 'questions groups excluded_questions excluded_parents')
    q = plan['questions']
    Q = distinct(q)
    eq = distinct(plan['excluded_questions'])
    ep = distinct(plan['excluded_parents'])
    need(eq and ep and len(Q) == 3 and not Q & eq, 'INELIGIBLE_QUESTION')
    groups = plan['groups']
    need(type(groups) is list and groups, 'MISSING_GROUPS')
    parents, records = set(), set()
    target = {}
    for g in groups:
        exact(g,'parent records labels')
        p = opaque(g['parent'])
        need(p not in ep | parents, 'PARENT_OVERLAP')
        parents.add(p)
        roots = distinct(g['records'])
        need(len(roots) == 4 and not roots & records, 'RECORD_ROSTER')
        records.update(roots)
        labels = g['labels']
        need(type(labels) is list and len(labels) == 4 and
             all(type(a) is list and len(a) == 3 for a in labels), 'INCOMPLETE_REFERENCE')
        b, d, n, u = labels
        need(all(x in ('0','1') for x in b) and n == b and
             d == [('0' if x == '1' else '1') for x in b] and u == ['UNIDENTIFIABLE']*3,
             'UNSUPPORTED_REFERENCE')
        for record, lab in zip(g['records'], labels):
            for j, value in zip(q, lab):
                target[record,j] = 'ABSTAIN' if value == 'UNIDENTIFIABLE' else value

    pred = rows(emit_bytes)
    # Do not allow a row/seal to be literally a question, parent or record ID.
    # Token syntax and noncollision are not proof of blindness.
    namespaces = (Q,eq,ep,parents,records,set(pred))
    reserved = set().union(*namespaces)
    need(len(reserved) == sum(map(len,namespaces)), 'ALIASED_NAMESPACE')
    for x,y in pred.items():
        opaque(x)
        need(y in ('0','1','ABSTAIN'), 'MALFORMED_PREDICTION')

    trace = load(event_bytes)
    need(type(trace) is list, 'MISSING_TRACE')
    seen, used, seals, result = set(), set(), {}, {}
    for event in trace:
        need(type(event) is dict and 'op' in event, 'BAD_EVENT')
        if event['op'] == 'seal':
            exact(event,'op record seal state')
            record, s = opaque(event['record']), opaque(event['seal'])
            need(record in records and record not in seen and s not in seals, 'RESEAL_OR_FOREIGN')
            need(s not in reserved, 'ALIASED_NAMESPACE')
            seen.add(record)
            seals[s] = record, hash64(event['state'])
        else:
            exact(event,'op seal question example_id before after')
            s, j, x = map(opaque,(event['seal'],event['question'],event['example_id']))
            need(event['op'] == 'ask' and s in seals, 'NO_EARLIER_SEAL')
            record, state = seals[s]
            need(event['before'] == state == event['after'], 'STATE_DRIFT')
            need(j in Q and (record,j) not in result, 'FOREIGN_OR_REPEATED_QUESTION')
            need(x in pred and x not in used, 'MISSING_OR_REUSED_EMIT')
            used.add(x)
            result[record,j] = pred[x]
    need(seen == records and set(result) == set(target) and used == set(pred), 'INCOMPLETE_JOIN')

    scores = {}
    for k, role in enumerate(ROLES):
        hits = Counter()
        for g in groups:
            r = g['records'][k]
            hits[''.join('1' if result[r,j]==target[r,j] else '0' for j in q)] += 1
        def count(bits):
            return sum(n for mask,n in hits.items() if all(mask[i]=='1' for i in bits))
        scores[role] = dict(single=[count([i]) for i in range(3)],
                            both=[count(ij) for ij in ((0,1),(0,2),(1,2))],
                            all_three=hits['111'], no_correct=hits['000'])
    control = Counter(dict(donor_flips=0,nuisance_stable=0,true_rejections=0,
                           false_rejections=0,unsupported_claims=0))
    for g in groups:
        for j in q:
            b,d,n,u = (result[r,j] for r in g['records'])
            control['donor_flips'] += {b,d} == {'0','1'}
            control['nuisance_stable'] += b == n and b != 'ABSTAIN'
            control['true_rejections'] += u == 'ABSTAIN'
            control['unsupported_claims'] += u != 'ABSTAIN'
            control['false_rejections'] += (b,d,n).count('ABSTAIN')
    complete = sum(all(result[r,j] == target[r,j] for r in g['records'] for j in q)
                   for g in groups)
    return dict(scope='SYNTHETIC_JOIN_ONLY', parents=len(groups), roots=len(seals),
                all_roles_all_questions=complete,
                rows=len(pred), role_hits=scores, control_counts=dict(control))


def cli(args):
    if len(args) == 2 and args[0] == '--snapshot':
        return inventory(args[1])
    if len(args) == 5 and args[0] == '--join':
        plan,events,emits,anchors = [Path(x).read_bytes() for x in args[1:]]
        return joint(plan,events,emits,load(anchors))
    raise Reject('USAGE')


if __name__ == '__main__':
    try:
        print(json.dumps(cli(sys.argv[1:]),sort_keys=True,indent=2))
    except (ValueError,KeyError,IndexError,TypeError,OSError,RecursionError) as exc:
        print(json.dumps(dict(error=str(exc) if isinstance(exc,Reject) else 'INVALID_OR_MISSING',
                              score=None),sort_keys=True))
        sys.exit(2)
