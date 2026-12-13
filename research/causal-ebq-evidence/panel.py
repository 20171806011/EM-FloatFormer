"""Finite EBQ evidence panel. Standard library; no host, files or data imported."""
from hashlib import sha256
from itertools import product
from pathlib import Path
from secrets import SystemRandom
from struct import pack, unpack
from types import ModuleType

PARENTS = tuple(product(range(4), (1,-1), (1,-1)))
ROLES = ('B','I','Q','IQ','NI','NQ','G','M')
AXES = ('++','--','+-','-+','??')
TASKS = ('I','Q','LAB')
UNIT = (1,1j,-1,-1j)
DESC = dict(I='Re Z', Q='Im Z', LAB='c * Im Z')
PROMPT = {(c,t):(
    'Use the unique window maximizing |Im Z|, Z=conj(L)*R. '
    'The two reports for the external axis sign c are '+c+'. '
    'If given, at least one report is correct, but you do not know which. '
    'Without reports (??), either sign is possible. Give the sign of '+DESC[t]+'. '
    'Return just Wk:+ or Wk:-, or Wk:NO_AXIS if not identifiable. k=0,1,2,3.'
) for c,t in product(AXES,TASKS)}
LOOKUP = {text:key for key,text in PROMPT.items()}
SIGNS = ('+','-','NO_AXIS')
WORDS = {f'W{w}:{s}'.encode():(w,s) for w,s in product(range(4),SIGNS)}


def check(ok, name):
    if not ok:
        raise AssertionError(name)


def witness(folder):
    # Reuse the prior typed roots/forks, random issuance and wire check.
    d = Path(folder).resolve(strict=True)
    for f,expected in {
        'SHA256SUMS':'3c467c315940356fa712bb2388400e916c3c845eeeeba0203d61fbdc391ab5a6',
        'producer.py':'aaeab256f76f4bc0736bf9a77048e79cb5141413b670b4985d0f98ac7a63c3b7',
        'worker.py':'2ac3f63730f3402f8398cd84561c35d6ddd1efd02dce9acf8ddafbe601ca67a6',
    }.items():
        raw=(d/f).read_bytes()
        check(sha256(raw).hexdigest()==expected, 'wrong witness: '+f)
        if f=='producer.py':
            source=raw
    m=ModuleType('pinned_witness')
    m.__file__=str(d/'producer.py')
    exec(compile(source,m.__file__,'exec'),m.__dict__)
    return m


def make(parent,role):
    u,a,b = parent
    h=UNIT[2*(a<0)+(b<0)]
    z=[3*a+4j*b,4+3j,-4+3j,-4-3j]
    if role in ('I','IQ'):
        z[0]=-z[0].conjugate()
    if role in ('Q','IQ'):
        z[0]=z[0].conjugate()
    if role=='NI':
        z[1]=z[1].conjugate()
    if role=='NQ':
        z[1]=-z[1].conjugate()
    if role=='G':
        h *= 1j
    if role=='M':
        z[0],z[1]=z[1],z[0]
    return tuple((h,h*z[(j-u)%4]) for j in range(4))


def oracle(parent,role,c,t):
    # Interventional labels from the script, not by calling the analytical reader.
    u,a,b=parent
    u=(u+(role=='M'))%4
    if role in ('I','IQ'):
        a=-a
    if role in ('Q','IQ'):
        b=-b
    if t=='LAB':
        if c not in ('++','--'):
            return u,'NO_AXIS'
        b *= (1 if c=='++' else -1)
    return u,('+' if (a if t=='I' else b)>0 else '-')


def validate_design():
    check(len(LOOKUP)==15,'ambiguous prompts')
    all_inputs=[]
    for parent in PARENTS:
        base=make(parent,'B')
        members=set()
        for role in ROLES:
            z=make(parent,role)
            members.add(z)
            all_inputs.append(z)
            check(all(abs(l)==1 and abs(r)==5 for l,r in z),'power leak')
            distance=sum(abs(a-l)**2+abs(b-r)**2 for (a,b),(l,r) in zip(base,z))
            if role in ('I','Q','NI','NQ'):
                check(distance==(36 if role.endswith('I') else 64),'unmatched perturbation')
                check(sum(x!=y for x,y in zip(base,z))==1,'nonlocal perturbation')
            for c in AXES[2:]:
                # Both eligible laboratory worlds supply exactly the same input and text.
                views=[(z,PROMPT[c,'LAB']) for sign in (-1,1) if c=='??' or
                       ('+' if sign==1 else '-') in c]
                sign_q=oracle(parent,role,c,'Q')[1]
                hidden={sign*(1 if sign_q=='+' else -1) for sign in (-1,1)}
                check(len(views)==2 and views[0]==views[1] and hidden=={-1,1},'chart pair')
        check(len(members)==8,'within-parent duplicate')
        cross=[oracle(parent,r,'++',t) for r in ROLES[:4] for t in ('I','Q')]
        check(len(set(zip(cross[::2],cross[1::2])))==4,'marker confound')
    return len(set(all_inputs))


class Control:
    """No record ID / donor role / truth argument. A 10-byte surrogate state."""
    def __init__(self,mode):
        self.mode=mode

    def prefill(self,windows):
        ref=windows[0][0]
        z=[ref]+[left.conjugate()*right for left,right in windows]
        return pack('10b',*(int(x) for v in z for x in (v.real,v.imag)))

    def read(self,state,prompt):
        c,t=LOOKUP[prompt]
        words=unpack('10b',state)
        z=list(zip(words[2::2],words[3::2]))
        w=max(range(4),key=lambda i:abs(z[i][1]))
        if self.mode=='first':
            w=0
        x,y=z[w]
        if self.mode in ('marker','frozen_lab'):
            m=UNIT.index(complex(*words[:2]))
            x,y=(1-2*(m>>1)), (1-2*(m&1))
        if self.mode=='wrong_window':
            w=(w+1)%4
        if self.mode=='malformed':
            return b'W0:+\nextra'
        v=x if t=='I' else y
        if t=='LAB' and self.mode!='frozen_lab':
            if c=='??' or (c[0]!=c[1] and self.mode!='presence'):
                v=0
            elif c[0]=='-':
                v=-v
        if self.mode=='overrefuse' and c=='??':
            v=0
        letter='+' if v>0 else '-' if v<0 else 'NO_AXIS'
        return f'W{w}:{letter}'.encode()


def raw_call(state,text):
    # Fixed-size input to the old challenge, even when the prompt is long.
    return sha256(sha256(state).digest()+text.encode('utf-8')).digest()


def capture(host,w):
    """Trusted in-memory scheduler. No externally submitted logs or authentication."""
    rng=SystemRandom()
    catalog=list(product(PARENTS,ROLES))
    rng.shuffle(catalog)
    roots={}
    for pid,r in catalog:
        state=host.prefill(make(pid,r))
        w.need(type(state) is bytes and len(state)>1,'STATE')
        roots[pid,r]=w.Root(w.token(),state)
    # All seals exist before any prompt is dispatched. A change of role selects
    # another complete eligible root. Questions alone never trigger prefill.
    order=list(product(PARENTS,ROLES,AXES,TASKS))
    rng.shuffle(order)
    ledger={}
    returned=[]
    for key in order:
        pid,r,c,t=key
        parent=roots[pid,r]
        branch=w.Fork(parent,w.token(),bytes(bytearray(parent.state)))
        w.need(branch.snapshot is not parent.state,'ALIAS')
        ledger[key]=(parent,branch)
        prompt=PROMPT[c,t]
        out=host.read(branch.snapshot,prompt)
        w.need(type(out) is bytes,'MISSING_REPLY')
        frame=bytes.fromhex(branch.ticket)+raw_call(branch.snapshot,prompt)
        tag=sha256(b'W1'+bytes([len(frame)])+frame+out).digest()
        returned.append((key,branch,tag+out))
    return roots,ledger,returned


def linked(w,roots,ledger,returned):
    keys=set(product(PARENTS,ROLES,AXES,TASKS))
    w.need(set(ledger)==keys and set(roots)==set(product(PARENTS,ROLES)),'ROSTER')
    w.need(len({id(root) for root in roots.values()})==len(roots) and
           len({r.seal for r in roots.values()})==len(roots),'SEAL_ALIAS')
    out={}
    seen=set()
    for key,fork,wire in returned:
        w.need(key in keys and key not in out,'DUPLICATE_OR_UNKNOWN')
        pid,r,c,t=key
        root,issued=ledger[key]
        w.need(roots[pid,r] is root and fork.parent is root,'WRONG_ROOT')
        w.need(issued is fork and fork.ticket not in seen,'BAD_BRANCH')
        w.need(fork.snapshot==root.state and fork.snapshot is not root.state,'CACHE')
        seen.add(fork.ticket)
        token=w.reply(fork.ticket,raw_call(root.state,PROMPT[c,t]),wire)
        out[key]=WORDS.get(token,(None,None))  # invalid text is not removed
    w.need(set(out)==keys,'INCOMPLETE')
    return out
