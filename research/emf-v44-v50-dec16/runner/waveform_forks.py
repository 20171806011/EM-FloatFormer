"""Evidence serialization and independent native forks, V45–V48.

These functions consume caller-owned FP32 tensors. A label or a roster identity
is not an argument to any host invocation. Non-native symbol or table inputs
remain explicit and are not valid native waveform outcomes.
"""
from __future__ import annotations
import re
try:
    from .native_cpu import WIDTH, expect
except ImportError:
    from native_cpu import WIDTH, expect

START = '<|im_start|>'
END = '<|im_end|>'
ANSWER_SUFFIX = END+'\n'+START+'assistant\nAnswer:'
LATE = '\nLate query signal evidence:\n'
V46_SYSTEM = (
    'Read the old recording evidence and the late query signal. A matching signal must be in the old recording, not just in the query. '
    'A similar but different signal is absent. The two recording event slots are named in chronological order before the recording evidence. '
    'If exactly one slot matches the query, answer that slot name. If neither slot matches, answer ABSENT. '
    'Output only P, Q, or ABSENT.')
V46_QUERY = '\nWhich recording slot matches the late query signal exactly?'+ANSWER_SUFFIX
V46_ADDRESS_SYSTEM = (
    'Read the old recording evidence and report the physical region of the specified slot, without choosing any other slot. '
    'R00 through R63 are consecutive 128-sample recording regions, in order from the start. '
    'P and Q are the two slot names in the order stated before the old recording. '
    'If a complete candidate address table is supplied, it lists the physical regions of both slots. '
    'If the specified slot is ABSENT, answer NONE. '
    'Output only a region code R00 through R63, or NONE.')
V47_ADDRESS_SYSTEM = (
    'Read the old recording and use the complete address and short-code tables. '
    'R00 through R63 are the physical recording regions in order from the beginning. '
    'P and Q are the two event slots. The address table gives the physical region of both slots. '
    'The short-code table gives the one-letter code for each physical region. '
    'For a specified slot, use that slot without choosing a different one. '
    'For a late query signal, locate the slot that matches it exactly, then give its address in the requested format. '
    'A similar but different signal is absent. If no slot matches, answer NONE in either format. '
    'Do not give both answer formats.')
V47_FINAL = {
    'short': '\nOutput only the short code, not the full address.'+ANSWER_SUFFIX,
    'full': '\nOutput only the full address, not the short code.'+ANSWER_SUFFIX,
}
V48_SYSTEM = (
    'The stored waveform has two physical candidate slots. P is the earlier slot and Q is the later slot. '
    'A late reference is supplied after the complete stored waveform.')
V48_QUERY = (
    'Does the late reference match candidate {slot} in the stored waveform? '
    'A match only in the other candidate counts as NO. Answer YES or NO.')
MODES = {'F':('H','U'), 'N':('U','H'), 'C':('U','U')}

def history_text(system, order=('P','Q')):
    expect(tuple(order) in (('P','Q'),('Q','P')), 'slot names must define chronology')
    return START+'system\n'+system+END+'\n'+START+'user\n'+f'Chronological slot names: {order[0]}, {order[1]}.\nOld recording evidence:\n'

def exact_bits(t,a,b):
    return (a.shape==b.shape and a.dtype==b.dtype==t.float32 and
            t.equal(a.contiguous().view(t.int32),b.contiguous().view(t.int32)))

def no_historical_cue(t, U, G):
    expect(U.shape==(24,WIDTH) and G.shape==(64,WIDTH)
           and U.dtype==G.dtype==t.float32 and not bool(U.contiguous().view(t.int32).any())
           and not bool(G.contiguous().view(t.int32).any()),'U and G must be fixed dense zero rows')

def v45_parent(host,H):
    expect(H.shape==(24,WIDTH),'full old recording required')
    return host.seal(host.join(host.text(V45['main_static']),H))

def v45_fork_pair(host,parent,R):
    expect(R.shape==(12,WIDTH),'full late reference required')
    fork=host.append(parent,host.join(host.text(V45['ref_static']),R))
    a=host.ids(V45['bind'])
    expect(host.ids(V45['bind']+' YES')==a+[14080] and host.ids(V45['bind']+' NO')==a+[5664],
           'contextual diagnostic continuations have changed')
    return {
        'membership':host.unmasked(fork,host.text(V45['bind']),'binary',
                                    fixed_candidates={'YES':14080,'NO':5664}),
        'localization':host.unmasked(fork,host.text(V45['localize']),'localization'),
    }

def locality_context(host,H,R,U,G,mode):
    no_historical_cue(host.t,U,G)
    expect(H.shape==(24,WIDTH) and R.shape==(12,WIDTH),'full H/R inputs required')
    d={'H':H,'U':U}
    first,last=MODES[mode]
    x=host.join(host.text(history_text(V46_SYSTEM)),d[first],G,d[last])
    y=host.join(host.text(LATE),R,host.text(V46_QUERY))
    return x,y

def v46_locality(host,H,R,U,G,mode):
    x,y=locality_context(host,H,R,U,G,mode)
    return host.unmasked(host.seal(x),y,'binding')

def v46_c_groups(host, contexts):
    """All-or-nothing six-class C reuse, based solely on entire as-fed FP32 bytes."""
    reps=[]; keys=[]
    for x,y in contexts:
        combined=host.join(x,y)
        j=next((i for i,a in enumerate(reps) if exact_bits(host.t,combined,a)),None)
        if j is None:
            j=len(reps);reps.append(combined)
        keys.append(j)
    if len(keys)==36 and len(reps)==6 and all(keys.count(j)==6 for j in range(6)):
        return keys
    return list(range(len(keys)))

def _region(x):
    return bool(re.fullmatch(r'R(?:[0-5][0-9]|6[0-3])',x))

def v46_forced_address(host,H,order,slot,complete_table=None):
    expect(H.shape==(24,WIDTH) and slot in ('P','Q','ABSENT'),'wrong physical input or forced slot')
    given=''
    if complete_table is not None:
        expect(set(complete_table)=={'P','Q'} and len(set(complete_table.values()))==2 and
               all(_region(v) for v in complete_table.values()),'both candidates required')
        given=f'\nComplete candidate address table: P = {complete_table["P"]}; Q = {complete_table["Q"]}.'
    ask=given+'\nSpecified slot: '+slot+'.\nWhat is the physical region of the specified slot?'+ANSWER_SUFFIX
    prefix=host.seal(host.join(host.text(history_text(V46_ADDRESS_SYSTEM,order)),H))
    return host.unmasked(prefix,host.text(ask),'address')

def v47_symbolic_oracle(host,previous_parts,ordered_main,ordered_ref,token_words):
    """Privileged, non-native substitution; does not expose or infer labels.

    previous_parts is the original V46 N dict with projected H/R and all fixed
    tensor segments. This replaces exactly the physical 24+12 rows.
    """
    expect(len(token_words)==4 and len(ordered_main)==24 and len(ordered_ref)==12,
           'need a predeclared four-way alphabet and complete physical symbol order')
    ids=[host.ids(s) for s in token_words]
    expect(all(len(x)==1 for x in ids) and len({x[0] for x in ids})==4
           and all(0<=i<4 for i in (*ordered_main,*ordered_ref)), 'not an injective one-token alphabet')
    e_main=host.embedding([ids[i][0] for i in ordered_main])
    e_ref=host.embedding([ids[i][0] for i in ordered_ref])
    required={'prefix','U','G','H','ref_marker','R','query'}
    expect(set(previous_parts)==required and e_main.shape==previous_parts['H'].shape
           and e_ref.shape==previous_parts['R'].shape,'previous N tensor layout unavailable')
    p=host.join(previous_parts['prefix'],previous_parts['U'],previous_parts['G'],e_main)
    q=host.join(previous_parts['ref_marker'],e_ref,previous_parts['query'])
    return host.unmasked(host.seal(p),q,'binding')

def _address_common(mapping,slot):
    expect(set(mapping)=={'P','Q','U','V'} and set((mapping['P'],mapping['Q']))==set((mapping['U'],mapping['V']))
           and mapping['P']!=mapping['Q'] and all(_region(v) for v in mapping.values()), 'complete candidate maps required')
    expect(slot in (None,'P','Q'),'bad intervention')
    return (f'\nComplete slot-to-address table: P = {mapping["P"]}; Q = {mapping["Q"]}.'
            f'\nComplete short-code table: U = {mapping["U"]}; V = {mapping["V"]}.'
            + ('\nSpecified slot: '+slot+'. What is its physical location?' if slot else
               '\nDoes the late query signal exactly match a recorded event? Give the location or NONE.'))

def _paired_address_ids(host, common):
    full={m:host.ids(common+V47_FINAL[m]) for m in V47_FINAL}
    c=host.ids(common)
    split=0
    while split<len(c) and full['short'][split]==full['full'][split]==c[split]:split+=1
    expect(len(c)-split in (0,1) and len(full['short'])==len(full['full']) and
           all(len(ids)-split==19 for ids in full.values()),'actual paired tokenizer boundary differs')
    if split!=len(c):
        expect(full['short'][split]==full['full'][split],
               'the punctuation/newline boundary must be shared before the format change')
    short={547:'U',647:'V',42869:'NONE'}
    for k,v in short.items():
        for m,ids in full.items():
            expect(host.ids(common+V47_FINAL[m]+' '+v)==ids+[k],'wrong contextual short action token')
    return full,short

def v47_address_pair(host,H,U,G,map_both,slot=None,R=None):
    no_historical_cue(host.t,U,G)
    expect(H.shape==(24,WIDTH) and ((slot is None)==(R is not None)) and
           (R is None or R.shape==(12,WIDTH)),'forced address must not consume late reference')
    common=_address_common(map_both,slot)
    pair,short=_paired_address_ids(host,common)
    order=sorted(('P','Q'),key=map_both.get)
    same=host.seal(host.join(host.text(history_text(V47_ADDRESS_SYSTEM,order)),U,G,H))
    optional=() if R is None else (host.text(LATE),R)
    return {kind:host.unmasked(same,host.join(*optional,host.embedding(ids)),
                               'short-address' if kind=='short' else 'address',
                               short_symbols=short if kind=='short' else None)
            for kind,ids in pair.items()}

def v48_binary_pair(host,H,R,U,G):
    no_historical_cue(host.t,U,G)
    expect(H.shape==(24,WIDTH) and R.shape==(12,WIDTH),'both candidates and late reference required')
    old=host.seal(host.join(host.text(history_text(V48_SYSTEM)),U,G,H))
    late=host.append(old,host.join(host.text(LATE),R))
    ids={s:host.ids('\n'+V48_QUERY.format(slot=s)+ANSWER_SUFFIX) for s in ('P','Q')}
    delta=[(i,a,b) for i,(a,b) in enumerate(zip(ids['P'],ids['Q'])) if a!=b]
    expect(len(ids['P'])==len(ids['Q'])==36 and delta==[(7,393,1207)],
           'binary pair must differ only in candidate name token')
    return {s:host.unmasked(late,host.embedding(q),'binary') for s,q in ids.items()}

def v48_unique_slot(host_answers, independent_passed_gate=False):
    """A mechanical slot tag, not an address lookup or authorization."""
    if not independent_passed_gate: raise ValueError('joint follow-up is not released')
    return {('YES','NO'):'P', ('NO','YES'):'Q', ('NO','NO'):'NONE'}.get(
        (host_answers['P'],host_answers['Q']), 'UNRESOLVED')


# Original frozen V45 text only; no protocol data or provenance identifiers.
V45 = {'main_static': '<|im_start|>system\nRead the recording evidence and query evidence. A matching signal must be present in the recording, not just in the query. A similar but different signal is absent. A new recording segment adds evidence and does not erase the earlier recording. For membership reply YES or NO. For membership and region reply PRESENT plus a region code if supported, otherwise ABSENT NONE. For modulation reply BPSK or QPSK. A region code R00 through R63 denotes a 128-sample recording interval in order from the beginning. Output only the requested answer.<|im_end|>\n<|im_start|>user\nRecording evidence:\n', 'ref_static': '\nQuery signal evidence:\n', 'bind': '\nMembership: is the query signal present in the recording?<|im_end|>\n<|im_start|>assistant\nAnswer:', 'localize': '\nReport membership, adding its evidence region only for a match.<|im_end|>\n<|im_start|>assistant\nAnswer:'}
