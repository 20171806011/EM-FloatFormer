"""Pure public-ABI decoder; stdin receives bytes, then later only queries.

No generator, Tensor library, private calibration, episode metadata or file I/O.
The inference is deliberately conditional on an aligned three-pilot family.
"""
from collections import Counter
import json
import struct
import sys

SAMPLES=8192
ROWS=116
WIDTH=2560
RAW=64
BLOCK=128
ROW_B=WIDTH*2
PACKET_B=ROWS*ROW_B
MAX_QUERY_B=32768


class Reject(ValueError):
    pass


def need(ok,reason):
    if not ok:
        raise Reject(reason)


def to_obj(raw):
    def pairs(ls):
        d={}
        for k,v in ls:
            need(k not in d,"duplicate field")
            d[k]=v
        return d
    def bad(_): raise Reject("nonfinite JSON")
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=bad)


def from_packet(raw):
    need(len(raw)==PACKET_B,"wrong packet length")
    need(all((n & 0x7f80)!=0x7f80 for (n,) in struct.iter_unpack("<H",raw)), "nonfinite BF16")
    rows=[raw[i*ROW_B:(i+1)*ROW_B] for i in range(RAW)]
    quiet,count=max(Counter(rows).items(),key=lambda item:item[1])
    if count!=61:
        return None, "NOT_61_EQUAL_BACKGROUND_ROWS"
    i,j,k=(n for n,row in enumerate(rows) if row!=quiet)
    m=(rows[i]==rows[j],rows[k]==rows[j])
    if m[0]==m[1]:
        return None, "NOT_EXACTLY_ONE_CANDIDATE_EQUAL_TO_ANCHOR"
    return dict(anchor=j*BLOCK,same=(i if m[0] else k)*BLOCK,
                inverted=(k if m[0] else i)*BLOCK), None


def ensure_query(q):
    need(type(q) is dict and type(q.get("ask")) is str,"query object")
    method=q["ask"]
    if method=="order":
        need(set(q)=={"ask"},"order schema")
        return
    need(method in ("support","relative","contains","clock") and
         q.get("polarity") in ("same","inverted"),"query/polarity")
    ks={"ask","polarity"}
    if method in ("contains","clock"):
        extra="window" if method=="contains" else "ref"
        ks.add(extra)
        z=q.get(extra)
        need(type(z) is list and len(z)==2 and all(type(v) is int for v in z),"integer pair")
        if method=="contains":
            need(0<=z[0]<z[1]<=SAMPLES,"half-open local window")
        else:
            need(0<=z[0]<SAMPLES and -(1<<50)<=z[1]<(1<<50),"external time reference")
    need(set(q)==ks,"unexpected query fields")


def answer(state, reason, obj):
    need(type(obj) is dict and set(obj)=={"queries"} and type(obj["queries"]) is list
         and 1<=len(obj["queries"])<=128,"query request")
    qs=obj["queries"]
    for q in qs:
        ensure_query(q)
    if state is None:
        return dict(status="UNKNOWN",reason=reason,answers=None)
    out=[]
    for q in qs:
        m=q["ask"]
        if m=="order":
            val="same_first" if state["same"] < state["inverted"] else "inverted_first"
        else:
            n=state[q["polarity"]]
            if m=="support": val=[n,n+BLOCK]
            elif m=="relative": val=n-state["anchor"]
            elif m=="contains":
                a,b=q["window"]
                val=a<=n and n+BLOCK<=b
            else:
                local,absolute=q["ref"]
                val=[absolute+n-local,absolute+n-local+BLOCK]
        out.append(val)
    return dict(status="ANSWERED",answers=out)


def restricted(event,_):
    # Defence in depth for this audited Python source, not a native sandbox.
    if (event=="open" or event.startswith(("socket.","subprocess.","os.exec","os.posix_spawn",
                                           "os.fork","os.system","shutil.","ctypes.","import"))):
        raise Reject("decoder I/O prohibited")


def main():
    sys.addaudithook(restricted)
    try:
        state,reason=from_packet(sys.stdin.buffer.read(PACKET_B))
        print("READY",flush=True)
        raw=sys.stdin.buffer.readline(MAX_QUERY_B+1)
        need(raw.endswith(b"\n") and len(raw)<=MAX_QUERY_B and not sys.stdin.buffer.read(1),"single bounded query frame")
        r=answer(state,reason,to_obj(raw))
        print(json.dumps(r,sort_keys=True,separators=(",",":"),allow_nan=False))
        return 0
    except (ValueError,TypeError,OverflowError,UnicodeError,RecursionError) as ex:
        fail=str(ex) if type(ex) is Reject else "invalid encoding"
        print(json.dumps(dict(status="REJECTED",reason=fail),sort_keys=True))
        return 2


if __name__=="__main__":
    sys.exit(main())
