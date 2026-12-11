"""Python 3.10+, standard library. Default: verify and score receipt without a network."""
import argparse, concurrent.futures, hashlib, json, math, pathlib, struct, time, urllib.request
from collections import defaultdict

ROOT=pathlib.Path(__file__).resolve().parent
BASE="https://darus.uni-stuttgart.de/api/access/datafile/"
# Four public files, Darus 3236 v1.0; (numeric file ID, file length, published row count).
FILES={"d011":(166008,452720228,1174),"d012":(166009,446164654,1157),
       "d013":(166010,490511184,1272),"d014":(166011,380994536,988)}
TRAIN=("d011","d012"); TEST=("d013","d014")
A=(4,13,39,14,2,35,10,11,42,33,30,18,7,20,3,21)
C=(24,5,26,22,15,45,29,6,46,9,41,27,34,37,31,38)

def rows():
    for file,(_,size,n) in FILES.items():
        assert size%n==0
        for j in range(8):
            i=(2*j+1)*n//16
            yield file,i,size//n

def sha(b): return hashlib.sha256(b).hexdigest()
def checksum_table():
    out=[]
    for b in range(256):
        c=b
        for _ in range(8): c=(c>>1)^((0x82f63b78) if (c&1) else 0)
        out.append(c)
    return out
TABLE=checksum_table()
def crc32c(b):
    c=0xffffffff
    for z in b: c=(c>>8)^TABLE[(c^z)&255]
    return c^0xffffffff
def masked(b):
    c=crc32c(b)
    return (((c>>15)|(c<<17))+0xa282ead8)&0xffffffff
assert crc32c(b"123456789")==0xe3069283
def var(b,i):
    n=0
    for shift in range(0,70,7):
        z=b[i]; i+=1; n|=(z&127)<<shift
        if not z&128: return n,i
    raise ValueError("invalid varint")
def fields(b):
    t=defaultdict(list); i=0
    while i<len(b):
        key,i=var(b,i); kind=key&7
        if kind==0: val,i=var(b,i)
        elif kind in (1,5,2):
            if kind==2: n,i=var(b,i)
            else: n=8 if kind==1 else 4
            if i+n>len(b): raise ValueError("truncated protobuf")
            val=b[i:i+n]; i+=n
        else: raise ValueError("unsupported wire type")
        t[key>>3].append(val)
    return t
def one(t,k):
    x,=t[k];return x
def feature_map(payload):
    out={}
    for entry in fields(one(fields(payload),1))[1]:
        d=fields(entry); key=one(d,1).decode()
        assert key not in out
        out[key]=fields(one(d,2))
    return out

def read_row(b,file,i):
    size=FILES[file][1]//FILES[file][2]; assert len(b)==size
    n,h=struct.unpack_from("<QI",b); payload=b[12:-4]
    assert n==len(payload) and h==masked(b[:8]) and struct.unpack_from("<I",b,len(b)-4)[0]==masked(payload)
    m=feature_map(payload)
    tp=fields(one(fields(one(m["csi"],1)),1))
    assert one(tp,1)==1 and [one(fields(v),1) for v in fields(one(tp,2))[2]]==[47,1024,2]
    samples=one(tp,4); assert len(samples)==47*1024*8
    def power(rows):
        # Whole frequency grid as stored; sum |H|^2, not |mean H|^2, and no phase alignment.
        vals=(z*z for k in rows for z in struct.unpack_from("<2048f",samples,k*8192))
        p=math.fsum(vals)/(len(rows)*1024); assert math.isfinite(p) and p>0
        return round(10*math.log10(p),9)
    sec=struct.unpack("<f",one(fields(one(m["time"],2)),1))[0]
    assert math.isfinite(sec)
    return {"file":file,"row":i,"time_s":sec,"record_sha256":sha(b),"A_dB":power(A),"C_dB":power(C)}

def get_row(args,cache):
    file,i,stride=args
    number,size,_=FILES[file]; lo=i*stride; hi=lo+stride-1; name="%s_%d.tfrec"%(file,i)
    dst=cache/name
    if not dst.exists():
        for attempt in range(3):
            try:
                # A distinct query per range also prevents partial-object cache collisions.
                url=BASE+str(number)+"?row_start="+str(lo)
                req=urllib.request.Request(url,headers={"Range":f"bytes={lo}-{hi}","Accept-Encoding":"identity"})
                with urllib.request.urlopen(req,timeout=35) as r:
                    if r.status!=206 or r.headers.get("Content-Range")!=f"bytes {lo}-{hi}/{size}":
                        raise RuntimeError("unexpected bounded range: "+str(r.headers.get("Content-Range")))
                    b=r.read(stride+1)
                read_row(b,file,i)
                dst.write_bytes(b);break
            except Exception as e:
                if attempt==2: raise
                time.sleep(1+attempt)
    return read_row(dst.read_bytes(),file,i)

def evaluate(ledger):
    assert [(r["file"],r["row"]) for r in ledger]==[(f,i) for f,i,_ in rows()]
    assert len({r["record_sha256"] for r in ledger})==len(ledger)
    train=[r for r in ledger if r["file"] in TRAIN]
    mx=math.fsum(r["A_dB"] for r in train)/len(train); my=math.fsum(r["C_dB"] for r in train)/len(train)
    denom=math.fsum((r["A_dB"]-mx)**2 for r in train);assert denom>0
    slope=math.fsum((r["A_dB"]-mx)*(r["C_dB"]-my) for r in train)/denom
    def score(subset):
        block=[r for r in ledger if r["file"] in subset]
        e=[abs(r["C_dB"]-my-slope*(r["A_dB"]-mx)) for r in block]
        q=[abs(r["C_dB"]-my) for r in block]
        return {"n":len(e),"mae_A_fit_dB":round(math.fsum(e)/len(e),6),
                "mae_train_mean_dB":round(math.fsum(q)/len(q),6),
                "A_fit_better_rows":sum(a<b for a,b in zip(e,q))}
    return {"train_files":list(TRAIN),"test_files":list(TEST),"slope":round(slope,9),"intercept_dB":round(my-slope*mx,9),"train_C_mean_dB":round(my,9),"test":{f:score([f]) for f in TEST},"pooled_test":score(TEST)}
def main():
    p=argparse.ArgumentParser();p.add_argument("--fetch",type=pathlib.Path,metavar="CACHE_DIR")
    p.add_argument("--make-receipt",type=pathlib.Path,metavar="NEW_PATH")
    a=p.parse_args()
    if a.fetch:
        a.fetch.mkdir(parents=True,exist_ok=True)
        with concurrent.futures.ThreadPoolExecutor(4) as ex: ledger=list(ex.map(lambda t:get_row(t,a.fetch),rows()))
        if a.make_receipt:
            with a.make_receipt.open('x') as out: out.write(json.dumps(ledger,indent=2)+"\n")
        else: assert ledger==json.loads((ROOT/"ledger.json").read_text())
    else:
        if a.make_receipt: p.error("--make-receipt needs --fetch")
        ledger=json.loads((ROOT/"ledger.json").read_text())
    print(json.dumps(evaluate(ledger),indent=2))
if __name__=="__main__":main()
