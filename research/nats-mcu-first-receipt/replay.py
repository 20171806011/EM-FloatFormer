"""Read two small, SHA-256-pinned portions of NATS-Bench-MCU v2; do not extract a tar wholesale."""
from __future__ import annotations
import argparse, csv, hashlib, io, itertools, json, pathlib, re, statistics, tarfile, urllib.request, tempfile
from decimal import Decimal as D, getcontext
import duckdb
getcontext().prec=50
BASE="https://zenodo.org/records/21644470/files/"
HEX=lambda b:hashlib.sha256(b).hexdigest()
FILES={"nats-range.bin":("artifacts_00000-00999.tar.gz",8388608,"4640332d88a058c06b7e433b701f2ae2775e476cfe118000b708fcfb95940d93"),"corrections.tar.gz":("corrections.tar.gz",2040590,"0278a99c0bcbe54bfe3dbb358c183e51230303aeadeea8d7aabf16093c829a7f")}
IDS=["00000","00002","00003","07650","07651"]
NEED={"meta.json","ppk2_summary.csv","ppk2_samples.parquet","results.json","uart.log"}
def materialize(directory,fetch):
    store={}
    for local,(remote,size,digest) in FILES.items():
        f=directory/local
        if not f.exists() and fetch:
            req=urllib.request.Request(BASE+remote+"?download=1",headers=({"Range":f"bytes=0-{size-1}"} if local.endswith(".bin") else {}))
            with urllib.request.urlopen(req,timeout=120) as r:
                if local.endswith(".bin") and (r.status!=206 or not r.headers["Content-Range"].startswith(f"bytes 0-{size-1}/")):raise ValueError("expected exact range")
                b=r.read(size+1)
            assert len(b)==size and HEX(b)==digest
            f.write_bytes(b)
        b=f.read_bytes();assert len(b)==size and HEX(b)==digest
        with tarfile.open(fileobj=io.BytesIO(b),mode="r|gz") as t:
            for member in t:
                if local.endswith(".bin") and member.name.split("/")[0]=="00004":break # before incomplete gzip suffix
                seg=member.name.rsplit("/",2)
                if member.isfile() and len(seg)>=2 and seg[-2] in IDS and seg[-1] in NEED:
                    dat=t.extractfile(member).read();assert len(dat)==member.size
                    k=(seg[-2],seg[-1]);assert k not in store;store[k]=dat
    return store

def span_joins(n, times, tolerance):
    # Sensitivity only: consider possible increasing matches, without assuming a common epoch.
    bests=[]
    for sel in itertools.combinations(range(len(times)),len(n)):
        worst=max(abs(D(k)/100 - D(times[j])) for k,j in zip(n,sel))
        bests.append((worst,sel[0]))
    ok=[j for err,j in bests if err<=tolerance]
    return dict(minimum_tolerance_ms=str(min(err for err,j in bests)),first_meter_to_first_uart_minimum_ms=str(min(err for err,j in bests if j==0)),n_joins_at_2ms=len(ok),possible_first_uart_indices_at_2ms=sorted(set(ok)))

def main():
    ap=argparse.ArgumentParser();ap.add_argument("--cache",type=pathlib.Path,default=pathlib.Path("cache"));ap.add_argument("--fetch",action="store_true");args=ap.parse_args();args.cache.mkdir(parents=True,exist_ok=True)
    s=materialize(args.cache,args.fetch);result={};st={}
    db=duckdb.connect();db.execute("set threads=1")
    with tempfile.TemporaryDirectory() as tmp:
        p=pathlib.Path(tmp)/"data.parquet"
        for i in IDS:
            parts={k:b for (a,k),b in s.items() if i==a}
            met=json.loads(parts["meta.json"]);summ=list(csv.DictReader(io.StringIO(parts["ppk2_summary.csv"].decode())))
            times=[int(x) for x in re.findall(rb"inference execution time: (\d+) ms",parts["uart.log"])]
            assert parts["uart.log"].count(b"inference completed successfully")==len(times)
            n=[int(r["n_samples"]) for r in summ];e=[D(r["energy_uJ"]) for r in summ];t=[D(r["duration_s"]) for r in summ]
            assert [int(r["segment_id"]) for r in summ]==list(range(len(n))) and all(D(a)/100000==b for a,b in zip(n,t))
            assert all(abs(D(r["avg_current_uA"])*D("3.3")*b-a)<D("1e-6") for r,a,b in zip(summ,e,t))
            assert len(n)>=2 and len(times)>=len(n)
            st[i]=(e,t)
            z={"board":met["board"],"request_id":met["request_id"],"n_uart_success":len(times),"uart_ms":times,"meter_segments":len(n),"source_100k_ticks":sum(n),"first_stored_energy_uJ":str(e[0]),"mean_later_stored_energy_uJ":str(sum(e[1:])/(len(e)-1)),"dt_first_stored_s":str(t[0]),"duration_alignment":span_joins(n,times,D(2))}
            z["source_member_sha256"]={k:HEX(b) for k,b in sorted(parts.items())}
            if "ppk2_samples.parquet" in parts:
                p.write_bytes(parts["ppk2_samples.parquet"])
                cols=[x[0] for x in db.execute("describe select * from read_parquet(?)",[str(p)]).fetchall()]
                assert cols==["segment_id","sample_index","time_ms","current_uA"]
                qs="""with diffs as (select *,sample_index-lag(sample_index) over(partition by segment_id order by sample_index) diff from read_parquet(?)) select segment_id,count(*),min(sample_index),max(sample_index),min(diff),max(diff),max(abs(time_ms-sample_index*0.01)),fsum(current_uA),arg_max(current_uA,sample_index),count(current_uA),count(distinct sample_index) from diffs group by segment_id order by segment_id"""
                dat=db.execute(qs,[str(p)]).fetchall()
                assert len(dat)==len(n)
                errors=[];rep=[]
                for (sg,count,lo,hi,dmin,dmax,time_err,tot,last,finite,unique),ticks,ej in zip(dat,n,e):
                    assert sg==len(rep) and finite==unique==count==(ticks+9)//10 and lo==0 and hi==(count-1)*10 and dmin==dmax==10 and time_err<1e-8
                    # Sensitivity of last-observation-carried-forward reconstruction of the missing nine currents, not measured joules for them.
                    drawn=3.3e-5*(10*tot-(10*count-ticks)*last)
                    errors.append(100*(drawn/float(ej)-1));rep.append(count)
                z.update(saved_samples=sum(rep),every_segment_starts_at_0=True,all_index_steps_ticks=10,saved_columns=cols,rect_hold_relative_error_percent_range=[round(min(errors),6),round(max(errors),6)])
            else:z.update(saved_samples=None,note="Authoritative correction overlay has summaries and receipts but no samples parquet for this record.")
            result[i]=z
    ea,ta=st["07650"];eb,tb=st["07651"];h=D(5);gap=(eb[0]-ea[0])/(tb[0]-ta[0])
    def mJ(x):return str(x/1000)
    pad=[{"common_mA":str(i),"A_mJ":mJ(ea[0]+3300*i*(h-ta[0])),"B_mJ":mJ(eb[0]+3300*i*(h-tb[0]))} for i in (D("0.5"),D("3.5"))]
    print(json.dumps({"sources":FILES,"observations":result,"fixed_5s_after_first_stored_start":{"crossing_common_mA":str(gap/3300),"hypothetical_completions_not_measurements":pad}},sort_keys=True,indent=2))
if __name__=="__main__":main()
