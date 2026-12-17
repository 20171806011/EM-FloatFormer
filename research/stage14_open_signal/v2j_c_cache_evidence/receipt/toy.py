"""Emit one deterministic, non-model, synthetic protocol example on stdout."""
import hashlib, itertools, math, struct, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_v1 import HEADER, PAGES, ARMS, ASK, FIELDS, canonical, fingerprint


def vector(p, q, step, split):
    vals = [-3., -2., -1., 0., .5, 1., 1.9375, 2.]
    if q == "A" and step == "decode": vals[6] = 2.  # zero-gap tie
    if q == "B" and step == "ask" and split: vals[2] -= .0625
    shift = (PAGES.index(p) + ("ABT".index(q) * 2) + int(step=="decode")) % 8
    vals = vals[shift:] + vals[:shift]
    return "".join(struct.pack(">f", x)[:2].hex() for x in vals), vals.index(max(vals))


def raw_state(p, q, phase, key, end, split):
    n = end if key.startswith("3.") else 2
    seed = int(fingerprint([p,q,phase,key])[:8], 16)
    vals = [((seed+i) % 17 + 1)/8 for i in range(n)]
    if split and key=="2.recurrent" and q=="B": vals[0] += 1/1024
    raw = struct.pack("<" + str(n) + "f", *vals)
    return hashlib.sha256(raw).hexdigest(), vals


def snapshot(p, q, phase, end):
    rows, link = {}, {}
    for k in sorted(FIELDS):
        inc, y = raw_state(p,q,phase,k,end,True)
        link[k] = [end,len(y),inc]
        if not q:
            rows[k] = link[k]
        else:
            fresh, _ = raw_state(p,q,phase,k,end,True)
            whole, x = raw_state(p,q,phase,k,end,False)
            delta = [abs(a-b) for a,b in zip(x,y,strict=True)]
            moments = [math.fsum(v*v for v in z) for z in (x,y,delta)] + [max(delta)]
            rows[k] = link[k]+[fresh,whole,moments]
    return rows, fingerprint(link)


def fixture():
    ids = itertools.count(1)
    profiles = []
    for pages in PAGES:
        n = 116*pages
        prefix = fingerprint(["toy-prefix", pages])
        profile = dict(pages=pages, prefix_sha256=prefix, text_only=vector(pages,"T","text",False)[0],
                       arms={})
        profiles.append(profile)
        for arm,order in ARMS.items():
            root, seal = snapshot(pages,"","",n)
            events = []
            profile["arms"][arm] = dict(root_id=next(ids),prefix_sha256=prefix,root=root,events=events)
            retained = {"root":seal}
            for q in order:
                if q=="T":
                    events.append(dict(q=q, phase="text", tokens=list(ASK[q]), before=dict(retained),
                                       after=dict(retained), parent=None, cursor=len(ASK[q]),
                                       text_logits=vector(pages,q,"text",False)[0]))
                    continue
                parent, cursor, tokens = seal, n, list(ASK[q])
                for phase in ("ask","decode"):
                    cursor += len(tokens)
                    states, current = snapshot(pages,q,phase,cursor)
                    inc, token = vector(pages,q,phase,True)
                    logits = dict(inc=inc, fresh=vector(pages,q,phase,True)[0],
                                  whole=vector(pages,q,phase,False)[0],
                                  cacheless=vector(pages,q,phase,False)[0])
                    events.append(dict(q=q,phase=phase,tokens=tokens,before=dict(retained),
                                       after=dict(retained),parent=parent,cursor=cursor,
                                       fresh_root_id=next(ids),fresh_root=seal,
                                       isolation=dict(checked=8,shared_storage=0,shared_objects=0),
                                       states=states,logits=logits))
                    parent, tokens = current, [token]
                retained[q] = parent
    return dict(header=dict(HEADER),profiles=profiles)


if __name__=="__main__":
    sys.stdout.buffer.write(canonical(fixture()) + b"\n")
