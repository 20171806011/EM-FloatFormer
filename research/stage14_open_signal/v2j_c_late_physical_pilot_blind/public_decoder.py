"""A strict, untrained, public-ABI readout from sealed full116 final BF16."""
import base64
import binascii
from collections import Counter
import json
import math
import struct
import sys

ROWS=116
WIDTH=2560
RAW=64
BLOCK=128
ROW_B=WIDTH*2
PACKET_B=ROWS*ROW_B
REF_N=769
REF_B=REF_N*8
B64_B=(REF_B+2)//3*4


class Reject(ValueError):
    pass


def need(ok,msg):
    if not ok: raise Reject(msg)


def strict(raw):
    def pairs(ls):
        d={}
        for k,v in ls:
            need(k not in d,"DUPLICATE_FIELD")
            d[k]=v
        return d
    def bad(_): raise Reject("NONFINITE_JSON")
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=bad)


def unpack_bf16(row):
    u=struct.unpack("<2560H",row)
    return struct.unpack("<2560f",struct.pack("<2560I",*(k<<16 for k in u)))


def d2(a,b):
    den=.5*(math.fsum(x*x for x in a)+math.fsum(y*y for y in b))
    need(den>0 and math.isfinite(den),"RAW_EMBEDDING_NORM")
    return math.fsum((x-y)**2 for x,y in zip(a,b,strict=True))/den


def scene(raw):
    need(len(raw)==PACKET_B,"PACKET_LENGTH")
    need(all((w & 0x7f80)!=0x7f80 for (w,) in struct.iter_unpack("<H",raw)),"NONFINITE_BF16")
    rows=[raw[i*ROW_B:(i+1)*ROW_B] for i in range(RAW)]
    quiet,num=max(Counter(rows).items(),key=lambda p:p[1])
    if num<=32:
        return (), "NO_STRICT_QUIET_MAJORITY"
    occupied=[i for i,row in enumerate(rows) if row!=quiet]
    groups=[]
    for i in occupied:
        if not groups or groups[-1][-1]!=i-1:
            groups.append([i])
        else:
            groups[-1].append(i)
    if len(groups)!=2 or any(len(run)<5 for run in groups):
        return (), "NOT_TWO_SEPARATED_LONG_RUNS"
    out=[]
    for run in groups:
        interior=[unpack_bf16(rows[i]) for i in run[1:-1]]
        dist=sorted(d2(x,y) for x,y in zip(interior,interior[1:]))
        n=len(dist)
        sig=dist[n//2] if n%2 else .5*(dist[n//2-1]+dist[n//2])
        i,j=run[0],run[-1]
        out.append(((128*i,128*(j+1)),(128*i+64,128*j+64),sig))
    return tuple(out),None


def read_ref(obj):
    need(type(obj) is dict and set(obj)=={"ref"} and type(obj["ref"]) is str,"REF_SCHEMA")
    s=obj["ref"]
    need(len(s)==B64_B and s.isascii(),"REF_BASE64_LENGTH")
    try:
        raw=base64.b64decode(s,validate=True)
    except binascii.Error:
        raise Reject("BAD_BASE64")
    need(len(raw)==REF_B and base64.b64encode(raw).decode()==s,"NONCANONICAL_REF")
    iq=list(struct.iter_unpack("<ff",raw))
    need(len(iq)==REF_N and all(math.isfinite(x) and math.isfinite(y) for x,y in iq),"REF_C64LE")
    a,b=iq[:-128],iq[128:]
    dot=math.fsum(x*u+y*v for (x,y),(u,v) in zip(a,b,strict=True))
    e0=math.fsum(x*x+y*y for x,y in a)
    e1=math.fsum(x*x+y*y for x,y in b)
    if not e0 or not e1:
        return None
    rho=dot/math.sqrt(e0*e1)
    need(math.isfinite(rho) and abs(rho)<=1+1e-14,"REF_COHERENCE")
    return max(-1.0,min(1.0,rho))


def answer(sealed,reason,ref):
    rho=read_ref(ref)
    def unknown(why): return dict(status="UNKNOWN",reason=why)
    if reason:
        return unknown(reason)
    if rho is None or abs(rho)<.90:
        return unknown("REF_INSUFFICIENT_LAG_COHERENCE")
    t=.80*(1-rho)
    a,b=sealed
    if abs(a[-1]-b[-1])<.75:
        return unknown("INSUFFICIENT_CANDIDATE_SIGNATURE_SEPARATION")
    e0,e1=abs(a[-1]-t),abs(b[-1]-t)
    best,second=(a,b) if e0<e1 else (b,a)
    win,runner=min(e0,e1),max(e0,e1)
    if win>.20 or runner-win<.50:
        return unknown("INSUFFICIENT_REFERENCE_MATCH_MARGIN")
    return dict(status="ANSWERED",grid=list(best[0]),sample=list(best[1]),
                rho=rho,d2=best[-1],gap=runner-win)


def audit(e,_):
    if e=="open" or e.startswith(("socket.","subprocess.","os.exec","os.posix_spawn",
                                  "os.fork","os.system","shutil.","ctypes.","import")):
        raise Reject("PUBLIC_DECODER_IO_PROHIBITED")


def main():
    sys.addaudithook(audit)
    try:
        sealed,why=scene(sys.stdin.buffer.read(PACKET_B))
        print("READY",flush=True)
        seen=0
        while True:
            ln=sys.stdin.buffer.readline(16385)
            if not ln: return 0
            need(ln.endswith(b"\n") and len(ln)<=16384 and seen<12,"LATE_REF_LINE_LIMIT")
            a=answer(sealed,why,strict(ln))
            print(json.dumps(a,sort_keys=True,separators=(",",":"),allow_nan=False),flush=True)
            seen+=1
    except (ValueError,TypeError,OverflowError,UnicodeError,RecursionError) as ex:
        print(json.dumps(dict(status="REJECTED",reason=str(ex) if type(ex) is Reject else "BAD_JSON_LE"),
                         sort_keys=True),flush=True)
        return 2


if __name__=="__main__":
    raise SystemExit(main())
