"""Historical V46–V48 route primitives, decoupled from storage/checkpoint access."""
from types import SimpleNamespace
import numpy as np
import torch as t

def check(ok, msg):
    if not ok: raise ValueError(msg)
def encode(tok,s):return tok.encode(s,add_special_tokens=False)
WIDTH=896
EOS=(151643,151645)
START='<|im_start|>'
END='<|im_end|>'
ASSIST=END+'\n'+START+'assistant\nAnswer:'
old=SimpleNamespace(ASSIST=ASSIST, EOS=EOS)
FNC={"F":("H","G","U"),"N":("U","G","H"),"C":("U","G","U")}
ORDER=("S","B0","G","B1","D","R","Q")
ALPHABET=((' red',2518),(' blue',6303),(' green',6176),(' gold',6623))
SHORT={'U':(' U',547),'V':(' V',647),'NONE':(' NONE',42869)}
FINAL={
 'short':'\nOutput only the short code, not the full address.'+old.ASSIST,
 'full':'\nOutput only the full address, not the short code.'+old.ASSIST,
}
COMPACT_SPANS={'prefix':[0,103],'old_a':[103,127],'gap':[127,191],'old_b':[191,215],
               'ref_marker':[215,221],'late_ref':[221,233],'query':[233,251]}
QUESTION='Does the late reference match candidate {slot} in the stored waveform? A match only in the other candidate counts as NO. Answer YES or NO.'
SLOTS=('P','Q')

def need(q,why):
    if not q:raise ValueError(why)

def layout_one(h,u,g,r,e,mode):
    # No UID. No selectors. No candidate/address/answer/label. Only three
    # literal arrangements of the same, *entire* H and a single irrelevant U.
    blocks={"H":h,"U":u,"G":g}
    l,z,k=(blocks[v] for v in FNC[mode])
    arrays=(e["S"],l,z,k,e["D"],r,e["Q"])
    spans={};start=0
    for name,v in zip(ORDER,arrays,strict=True):
        end=start+len(v)
        spans[name]=[start,end]
        start=end
    need(start<=512,"host cap")
    y=t.cat(arrays,dim=0)
    attention=t.ones((1,start),dtype=t.long)
    positions=t.arange(start,dtype=t.long)[None,:]
    return y,attention,positions,spans

def exact_bits(t,a,b):
    return (a.shape==b.shape and a.dtype==b.dtype==t.float32 and
            t.equal(a.contiguous().view(t.int32),b.contiguous().view(t.int32)))

def portable_spans(parts,start=0):
    out={}
    for k,v in parts:
        out[k]=[start,start+v.shape[0]]
        start+=v.shape[0]
    return out

def stack(t,parts):
    a=t.cat([v for _,v in parts],dim=0)
    check(a.ndim==2 and a.shape[1]==WIDTH and a.dtype==t.float32 and bool(t.isfinite(a).all()),'as-fed values unsuitable')
    return a

def old_prefix_parts(static,h,u,g,mode):
    d={'F':(h,u),'N':(u,h),'C':(u,u)}
    a,b=d[mode]
    return [('prefix',static),('old_a',a),('gap',g),('old_b',b)]

def pair_suffix(tok,common):
    e={m:encode(tok,common+FINAL[m]) for m in FINAL}
    # Exact Qwen whole-prompt tokenization folds a final body punctuation and
    # the instruction's first newline into one identical token in both arms.
    # Put this identical interface token on the final span, not a fake retokenized split.
    wanted_common=encode(tok,common)
    cut=0
    while cut<len(wanted_common) and e['short'][cut]==e['full'][cut]==wanted_common[cut]:cut+=1
    check(len(wanted_common)-cut in (0,1),'more than one shared boundary token changed')
    common_ids=e['short'][:cut]
    fids={m:e[m][cut:] for m in FINAL}
    check(len(fids['short'])==len(fids['full'])==19 and len(e['short'])==len(e['full']) and
          all(e[m]==common_ids+fids[m] for m in FINAL) and
          (cut==len(wanted_common) or fids['short'][0]==fids['full'][0]),
          'fixed text invariant or paired final instruction token length failed')
    check(fids['short']!=fids['full'],'output intervention must differ')
    for k,(piece,tokenid) in SHORT.items():
        for mode in FINAL:
            check(encode(tok,common+FINAL[mode]+piece)==e[mode]+[tokenid] and
                  encode(tok,piece)==[tokenid] and
                  tok.decode([tokenid],skip_special_tokens=False,clean_up_tokenization_spaces=False)==piece,
                  'short lexeme is not one canonical token after actual complete query: '+k)
    return common_ids,e,fids

def address_common(m,forced):
    return ('\nComplete slot-to-address table: P = '+m['P']+'; Q = '+m['Q']+'.'
            '\nComplete short-code table: U = '+m['U']+'; V = '+m['V']+'.'
            + ('\nSpecified slot: '+forced+'. What is its physical location?' if forced else
               '\nDoes the late query signal exactly match a recorded event? Give the location or NONE.'))

def short_action(z):
    ids=z['token_ids']
    agree={p[1]:k for k,p in SHORT.items()}
    if len(ids)!=2 or ids[0] not in agree or ids[1] not in old.EOS or z['stop']!='native_eos':
        return 'UNRESOLVED'
    got=agree[ids[0]]
    check(z['raw']==SHORT[got][0],'raw/single-token mismatch')
    return got

def cache_clone_snapshot(c,m):
    return m.clone(),[(ell.keys.clone(),ell.values.clone()) for ell in c.layers]

def parent_equal(t,c,m,snap):
    mask,kv=snap
    check(t.equal(mask,m) and len(kv)==len(c.layers) and
          all(exact_bits(t,x,lay.keys) and exact_bits(t,y,lay.values) for (x,y),lay in zip(kv,c.layers,strict=True)),
          'one branch mutated the shared physical post-reference parent')
    return True

def clean_oracle_ids(main_symbols, ref_symbols):
    """V47 privileged substitution of old/reference rows only; not I/Q inference."""
    x=np.asarray(main_symbols)
    y=np.asarray(ref_symbols)
    check(x.dtype==y.dtype==np.uint8 and x.ndim==3 and y.ndim==3 and
          x.shape[1:]==(2,12) and y.shape[1:]==(1,12) and x.shape[0]==y.shape[0] and
          (x<4).all() and (y<4).all(),'expected chronological four-valued waveform symbols')
    table=np.asarray([entry[1] for entry in ALPHABET],dtype=np.int64)
    return table[x.reshape(x.shape[0],24)],table[y.reshape(y.shape[0],12)]

def bind_branch_questions(tok):
    """Exact V48 carrier and single-token fork invariant on the original tokenizer."""
    ss={s:'\n'+QUESTION.format(slot=s)+ASSIST for s in SLOTS}
    ids={s:encode(tok,v) for s,v in ss.items()}
    delta=[(i,a,b) for i,(a,b) in enumerate(zip(ids['P'],ids['Q'])) if a!=b]
    check(len(ids['P'])==len(ids['Q'])==36 and delta==[(7,393,1207)],
          'only an exact one-token candidate name may differ')
    return ss,ids

def resolve_pair(answer_P,answer_Q):
    """Stage-1 decoder output only, never a physical address lookup."""
    pair=(answer_P,answer_Q)
    if pair==('YES','NO'): return 'P'
    if pair==('NO','YES'): return 'Q'
    if pair==('NO','NO'): return 'ABSENT'
    raise ValueError('invalid or ambiguous native continuation')

def address_stage2_eligible(cells_correct, paired_correct, truth_passes_both_swaps):
    """Independently audited strict V48 gate; no address work if false."""
    return cells_correct==12 and paired_correct==6 and truth_passes_both_swaps
