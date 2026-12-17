"""Trusted-side controlled civil input generator. Never import in decoder."""
import hashlib
import struct

PILOT=lambda k: (1 if hashlib.sha256(b"EMFF-CIVIL-SEALED-PILOT-v1:"+str(k).encode("ascii")).digest()[0]&1 else -1)
PROFILES=((1408,3968,6528),(896,3712,6912),(1536,4480,7040))
GAINS=((8,16),(-4,2))
ROLES=((1,1,-1),(-1,1,1))
WINDOWS=((0,2048),(4096,6144),(6144,8192),(1408,1536),(1408,1535))
REFS=((0,1048576),(0,1048833),(256,1048832))
TOTAL_CASES=len(PROFILES)*len(GAINS)*len(ROLES)+2
RAW_B=8192*8

def frame(starts,gain,signs,*,scale_first=1.0):
    out=bytearray(RAW_B)
    for i,(n,z) in enumerate(zip(starts,signs,strict=True)):
        a,b=gain; s=scale_first if i==0 else 1.0
        for k in range(128):
            t=PILOT(k)*z
            struct.pack_into("<ff",out,(n+k)*8,s*a*t,s*b*t)
    return bytes(out)

def generate():
    for a,starts in enumerate(PROFILES):
        for b,g in enumerate(GAINS):
            for c,sign in enumerate(ROLES):
                yield f"p{a+1}g{b+1}s{c}", frame(starts,g,sign)
    yield "gain_perturb", frame(PROFILES[0],GAINS[0],ROLES[0],scale_first=65/64)
    yield "shift_perturb", frame(tuple(n+1 for n in PROFILES[0]),GAINS[0],ROLES[0])

def queries():
    q=[{"ask":"order"}]
    for m in ("support","relative","contains","clock"):
        extra = ([("window",list(w)) for w in WINDOWS] if m=="contains" else
                 [("ref",list(x)) for x in REFS] if m=="clock" else [None])
        for p in ("same","inverted"):
            for e in extra:
                q.append(dict(ask=m,polarity=p) | (dict([e]) if e else {}))
    return q
