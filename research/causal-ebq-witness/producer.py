"""Three sealed branches in a controlled simulation; implements no model gate."""
from dataclasses import dataclass
from hashlib import sha256
import hmac
import json
from pathlib import Path
import secrets
import subprocess
import sys
from tempfile import TemporaryDirectory

PROGRAM = Path(__file__).with_name('worker.py').read_bytes()
PIN = '2ac3f63730f3402f8398cd84561c35d6ddd1efd02dce9acf8ddafbe601ca67a6'


class Block(ValueError):
    pass


def need(ok, code):
    if not ok:
        raise Block(code)


def hx(data):
    return sha256(data).hexdigest()


def pack(obj):
    return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode('ascii')


def token():
    return secrets.token_hex(16)


def grouping(roster, dev):
    """A fixed toy provenance rule. Mock labels are not real field evidence."""
    names = set()
    measured = 0
    blocks = []
    for kind, family in roster.values():
        need(len(family)==4 and kind in {'SIM','MOCK_REC','MOCK_INJ'}, 'BAD_ORIGIN')
        base, donate, gain, blank = map(set,family)
        need(all(base <= child for child in (donate,gain,blank)), 'MISSING_ANCESTRY')
        support = base | donate | gain | blank
        need(not support & set(dev),'CROSS_SPLIT')
        if kind=='SIM':
            need(not support,'BAD_ORIGIN')
            continue
        need(len(base)==1,'BAD_ORIGIN')
        if kind=='MOCK_REC':
            measured += 1
            names |= base
        # Include inherited dependencies of injections, but no natural credit.
        merged = []
        for old in blocks:
            if support & old:
                support |= old
            else:
                merged.append(old)
        blocks = merged + [support]
    return dict(nominal=measured, distinct=len(names),
                components=sum(bool(b & names) for b in blocks))


def heading(plan, sources, values):
    return ['header',PIN,hx(pack(plan)),hx(pack(sources)),hx(pack(values))]


def extend(key, tip, row):
    return hmac.digest(key,b'E1'+tip+pack(row),'sha256')


class Monitor:
    """Run-local stand-in for an independent trusted collector, not a file signer."""
    def __init__(self, header):
        self.key = secrets.token_bytes(32)
        self.tip = bytes(32)
        self.log = []
        self.closed = False
        self.append(header)

    def append(self, row):
        need(not self.closed,'FINISHED')
        self.tip = extend(self.key,self.tip,row)
        self.log.append(row)

    def finish(self):
        self.append(['end',len(self.log)])
        self.closed = True
        return self.log,self.tip

    def authenticate(self, tape, anchor):
        need(self.closed,'INCOMPLETE')
        need(hmac.compare_digest(self.tip,anchor),'UNREGISTERED_ATTESTER')
        tip = bytes(32)
        for row in tape:
            tip = extend(self.key,tip,row)
        need(hmac.compare_digest(tip,anchor),'EDITED_TAPE')


def reply(nonce, raw, wire):
    frame = bytes.fromhex(nonce)+raw
    tag, out = wire[:32], wire[32:]
    need(tag==sha256(b'W1'+bytes([len(frame)])+frame+out).digest(),'WRONG_CALL')
    return out


@dataclass(frozen=True,eq=False)
class Root:
    seal: str
    state: bytes


@dataclass(frozen=True,eq=False)
class Fork:
    parent: Root
    ticket: str
    snapshot: bytes


def operation(f):
    def guarded(self,*args):
        need(not self.poisoned,'ABORTED')
        self.poisoned = True
        out = f(self,*args)
        self.poisoned = False
        return out
    return guarded


class Runner:
    def __init__(self, plan, sources, values):
        need(hx(PROGRAM)==PIN,'PROGRAM')
        self.plan, self.sources, self.values = plan,sources,values
        enrolled = [r for g in plan['groups'] for r in g['records']]
        need(len(enrolled)==len(set(enrolled))==8 and set(enrolled)==set(values),'ENROLL')
        need(set(sources)=={g['parent'] for g in plan['groups']} and
             all(k=='SIM' for k,_ in sources.values()),'SIM_ONLY')
        grouping(sources,[])
        self.monitor = Monitor(heading(plan,sources,values))
        self.roots, self.used, self.asked, self.nonces = {}, {}, set(), set()
        self.live = None
        self.poisoned = False

    def _call(self, parent, handle, question, example, raw):
        n = token()
        need(n not in self.nonces,'NONCE_REPEAT')
        self.nonces.add(n)
        self.monitor.append(['dispatch',parent,handle,question,example,n,raw.hex()])
        # Child has no inherited application handles. This is a fixed honest
        # program in a fresh process, not a sandbox for arbitrary submitted code.
        with TemporaryDirectory() as wd:
            p = subprocess.run([sys.executable,'-I','-S','-B','-c',PROGRAM.decode('ascii')],
                               cwd=wd, env={}, close_fds=True, timeout=10, capture_output=True,
                               input=bytes.fromhex(n)+raw,check=False)
        need(p.returncode==0 and not p.stderr,'WORKER')
        out = reply(n,raw,p.stdout)
        self.monitor.append(['return',n,p.stdout.hex()])
        return out

    @operation
    def encode(self, record):
        need(record in self.values and record not in self.roots,'SECOND_ENCODE')
        seal = token()
        raw = bytes.fromhex(self.values[record])
        need(len(raw)==3,'BAD_INPUT')
        state = self._call(record,seal,None,None,raw)
        need(len(state)==3,'BAD_ROOT')
        self.roots[record] = Root(seal,state)

    @operation
    def issue(self, record):
        need(len(self.roots)==len(self.values),'EARLY_QUESTION')
        need(self.live is None,'BRANCH_STILL_OPEN')
        r = self.roots[record]
        self.live = Fork(r,token(),bytes(bytearray(r.state)))
        need(self.live.snapshot is not r.state,'ALIAS')
        return self.live

    @operation
    def read(self, record, fork, j):
        r = self.roots[record]
        need(fork.ticket not in self.used,'REUSED_BRANCH')
        need(fork is self.live,'UNISSUED_BRANCH')
        need(fork.parent is r and fork.snapshot==r.state,'NOT_THIS_ROOT')
        need(type(j) is int and 0<=j<3 and (record,j) not in self.asked,'QUESTION')
        self.used[fork.ticket] = fork
        self.live = None
        self.asked.add((record,j))
        q = self.plan['questions'][j]
        out = self._call(r.seal,fork.ticket,q,token(),fork.snapshot+bytes([j]))
        need(out in (b'0',b'1',b'ABSTAIN') and r.state==fork.snapshot,'BAD_RETURN')
        return out

    @operation
    def finish(self):
        need(self.live is None and len(self.asked)==3*len(self.values),'INCOMPLETE')
        return self.monitor.finish()


def project(monitor,anchor,tape,plan,sources,values):
    """Rebuild the *original* join bytes directly; no submitted associations."""
    monitor.authenticate(tape,anchor)
    need(tape[0]==heading(plan,sources,values),'HEADER')
    need(tape[-1]==['end',len(tape)-1] and len(tape)==66,'LENGTH')
    records, roots, tickets, nonces = set(), {}, set(), set()
    events, emit = [], []
    for i in range(1,len(tape)-1,2):
        op,parent,handle,q,e,n,request = tape[i]
        tag,returned,wire = tape[i+1]
        need(op=='dispatch' and tag=='return' and n==returned and n not in nonces,'CALL')
        nonces.add(n)
        raw = bytes.fromhex(request)
        out = reply(n,raw,bytes.fromhex(wire))
        if q is None:
            need(i<=15 and parent not in records and e is None and handle not in roots,'ENCODE')
            need(request==values[parent] and len(out)==3,'NOT_ENROLLED_INPUT')
            records.add(parent)
            roots[handle] = out
            events.append(dict(op='seal',record=parent,seal=handle,state=hx(out)))
        else:
            need(records==set(values) and parent in roots and handle not in tickets,'LINEAGE')
            tickets.add(handle)
            state = roots[parent]
            need(q in plan['questions'] and raw==state+bytes([plan['questions'].index(q)]),
                 'QUESTION_OR_CLONE')
            events.append(dict(op='ask',seal=parent,question=q,example_id=e,
                               before=hx(state),after=hx(state)))
            emit.append(dict(example_id=e,raw_output=out.decode('ascii')))
    emit.sort(key=lambda r:r['example_id'])
    return pack(plan),pack(events),b''.join(map(pack,emit))


def admit(scorer, monitor, anchor, tape, plan, sources, values, submitted):
    bound = project(monitor,anchor,tape,plan,sources,values)
    need(bound==submitted,'POST_HOC_ASSIGNMENT')
    pins = dict(zip(('plan','events','emit'),map(hx,bound)))
    return scorer.joint(*bound,pins)
