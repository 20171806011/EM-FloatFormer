"""Synthetic exact witness for the archived scalar-reference ABI, not a raw-visibility test."""
import base64
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
import sys

PIN="6b9b7e4c262aa7b8d5f91e2a4d16df14c29fae256c23ac9ad3056da8b4758252"
N=769
K=128
WIDTH=2560
ROW=WIDTH*2

def frozen(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=PIN:
        raise ValueError("wrong archived decoder")
    spec=importlib.util.spec_from_file_location("archived_public_decoder",path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def wave(mode):
    return [(1,0) if mode==0 else (0,2) if mode==1 else ((-1)**k,0)
            for k in range(N)]

def request(q):
    payload=b"".join(struct.pack("<ff",u,v) for u,v in q)
    return json.dumps({"ref":base64.b64encode(payload).decode()},
                      separators=(",", ":"),sort_keys=True).encode()+b"\n"

def exact(q):
    lag=sum(a*c+b*d for (a,b),(c,d) in zip(q[:-K],q[K:],strict=True))
    e0=sum(a*a+b*b for a,b in q[:-K]); e1=sum(a*a+b*b for a,b in q[K:])
    assert lag>0 and lag*lag==e0*e1
    return lag,e0,e1

def frame():
    def row(*val):
        return b"".join(struct.pack("<f",x)[2:] for x in val)+bytes(ROW-2*len(val))
    rows=[bytes(ROW)]*116
    for j in range(3,10):
        rows[j]=row(1.0,j/256)
    for j in range(38,45):
        rows[j]=row(.75,(-1)**j*.625)
    return b"".join(rows)

def run(path,inputs):
    with subprocess.Popen([sys.executable,"-I","-B","-S",str(path)],stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE,stderr=subprocess.PIPE) as p:
        assert p.stdin and p.stdout and p.stderr
        p.stdin.write(frame())
        p.stdin.flush()
        assert p.stdout.readline()==b"READY\n"
        replies=[]
        for q in inputs:
            p.stdin.write(q);p.stdin.flush()
            replies.append(p.stdout.readline())
        p.stdin.close()
        assert p.wait(timeout=5)==0 and not p.stderr.read()
        p.stdout.close();p.stderr.close()
    return replies

def main():
    path=Path(sys.argv[1]).resolve(); decoder=frozen(path)
    a,ap,b=map(wave,range(3))
    assert len(set(a))==1 and len(set(b))==2
    assert all(y==(-2*v,2*u) for (u,v),y in zip(a,ap,strict=True))
    assert all(u*u+v*v==x*x+y*y for (u,v),(x,y) in zip(a,b,strict=True))
    ee=[exact(x) for x in (a,ap,b)]
    requests=[request(x) for x in (a,ap,b)]
    assert len(set(requests))==3 and all(len(x)==8215 for x in requests)
    rho=[decoder.read_ref(json.loads(q)) for q in requests]
    assert all(struct.pack(">d",v)==bytes.fromhex("3ff0000000000000") for v in rho)
    replies=run(path,requests)+run(path,list(reversed(requests)))
    assert len(replies)==6 and len(set(replies))==1 and json.loads(replies[0])["status"]=="ANSWERED"
    out=dict(archived_decoder_sha256=PIN,source_fixture="SYNTHETIC_BF16_ONLY",
       exact_inner_and_energies=ee,reference_count=3,nonproportional_true_physical_vectors=True,
       gauge_exact=True,reference_A_B_point_power_equal=True,
       equal_runtime_rho_hex="3ff0000000000000",positive_rho=1,
       two_order_replies=6,all_replies_equal_bytes=True,
       complete_raw_truth_measured=False,full_encoding_loss_certified=False)
    print(json.dumps(out,sort_keys=True,indent=2)+"\n",end="")

if __name__=="__main__":
    main()
