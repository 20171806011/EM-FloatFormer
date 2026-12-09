"""Read-only signed-zero/median audit of two byte-pinned public amplitude panels.

No models, lookup fitting, native imports, reconstructed raw dataset, or sealed data.
"""
import argparse
import hashlib
import json
import math
import struct
from collections import Counter
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path

PAIR_BLOB="9f2502631fd0583f0c7841b0f7191faad4a3d3e8"
REPORT_BLOB="f870f0a27bfa00cba7912e08b1d8bb2afc7dc527"
UNIT=2**32
HALF=F(1,2_000_000)

def measured(path,sha):
    raw=Path(path).read_bytes()
    actual=hashlib.sha1(f"blob {len(raw)}".encode()+bytes(1)+raw).hexdigest()
    assert actual==sha,(path,actual)
    return json.loads(raw,parse_float=Decimal),len(raw)

def check_semantics(cap):
    # Exhaust every possible integer difference tick under the observed bins,
    # using CPython's published default rounding convention.
    assert struct.pack("!f",0.002136-0.002136)==bytes(4)
    for i in range(-cap,cap+1):
        raw=i/UNIT
        assert struct.unpack("!f",struct.pack("!f",raw))[0]==raw
        assert (math.copysign(1,round(raw,6))<0)==(i<0)
    assert json.loads(json.dumps({"x":round(-1/UNIT,6)}),parse_float=Decimal)["x"].is_signed()
    return 2*cap+1

def exported(a,b,row):
    assert all(F(x)==F(struct.unpack("!f",struct.pack("!f",x))[0]) for x in (a,b))
    pol=row["pol_0"]
    prs=(1 if a>=0 else -1,1 if b>=0 else -1)
    oks=tuple(int(t==p) for t,p in zip((row["target_0"],row["target_1"]),prs))
    return {"raw_out_0":round(a,6),"raw_out_1":round(b,6),
            "margin_0":round(pol*a,6),"margin_1":round(-pol*b,6),
            "delta_logit":round(float(a-b),6),
            "straddle_zero":(a>=0)!=(b>=0),
            "pred_0":prs[0],"pred_1":prs[1],"ok_0":oks[0],"ok_1":oks[1],
            "both_correct":oks[0]*oks[1]}

def local_witness(row):
    tick=round(F(row["raw_out_0"])*UNIT)
    scores=((tick/UNIT,tick/UNIT),(tick/UNIT,(tick-1)/UNIT))
    for a,b in scores:
        result=exported(a,b,row)
        re=json.loads(json.dumps(result),parse_float=Decimal)
        assert re=={k:row[k] for k in result}
        assert not re["delta_logit"].is_signed()
    return row["pair_id"],tick

def audit(pairs,report):
    assert report["per_pair_records_file"]=="phase1_option_a_per_pair_records.json"
    assert report["probe_param_counts"]["amplitude_ordering"]["linear"]==48641
    assert report["fail_closed_checks"]["all_passed"] is False
    allscores=[]
    results=[]
    for panel in ("opt_a_eval","opt_a_heldout_tpl"):
        data=pairs["splits"][panel]["amplitude_ordering"]
        rows=data["calibrated_shallow_bf16"]
        summ=report["splits"][panel]["endpoints"]["amplitude_ordering"]
        stats=summ["delta_logit_stats"]["calibrated_shallow_bf16"]
        assert len(rows)==summ["num_pairs"]==512 and len({r["pair_id"] for r in rows})==512
        assert sum(r["both_correct"] for r in rows)==512*summ["calibrated_shallow_bf16"]==0
        assert summ["calibrated_shallow_fp32"]==0 and stats["same_sign_frac"]==1
        assert summ["raw_dsp_reference"]==summ["bf16_inverted_reference"]==1
        assert set(data)=={"calibrated_shallow_bf16","legacy_shallow_bf16",
                           "metadata_only_bf16","power_only_bf16","swap_bf16"}
        sets=Counter()
        neg=0
        proofrows=[]
        for row in rows:
            a,b,d=(row[k] for k in ("raw_out_0","raw_out_1","delta_logit"))
            assert {row["target_0"],row["target_1"]}=={1,-1}
            assert row["pred_0"]==row["pred_1"]==1 and not row["straddle_zero"]
            assert row["margin_0"]==row["pol_0"]*a and row["margin_1"]==-row["pol_0"]*b
            for val in (a,b):
                # Actual inferred FP32 values lie inside the six-decimal bin.
                assert F(1,512)<F(val)-HALF and F(val)+HALF<F(1,256)
                allscores.append(F(val))
            assert isinstance(d,Decimal)  # -0.0 is a meaningful wire token
            neg+=int(d.is_signed())
            if a!=b:
                assert d.is_signed()==(a<b)
            else:
                category="nonzero" if d!=0 else "-0" if d.is_signed() else "+0"
                sets[category]+=1
                if category=="nonzero" and not proofrows:
                    proofrows.append((row["pair_id"],a,d))
        same=sum(sets.values())
        med=F(float(stats["median"]))*UNIT
        cut1,cut2=255,256
        if panel=="opt_a_eval":
            assert (neg,med)==(255,0)
            assert cut1==neg and cut2==neg+1
            zero_lo,zero_hi=2,sets["+0"]
        else:
            assert (neg,med)==(254,16)
            assert cut1==neg+1 and cut2==neg+2
            zero_lo,zero_hi=0,2
        assert zero_lo<=zero_hi
        witness=local_witness(next(r for r in rows if r["raw_out_0"]==r["raw_out_1"]
                                  and r["delta_logit"]==0 and not r["delta_logit"].is_signed()))
        results.append((panel,neg,int(med),same,sets["nonzero"],sets["-0"],sets["+0"],
                        zero_lo,zero_hi,same-zero_hi,same-zero_lo,
                        int(512*summ["linear_probe_bf16"]),proofrows[0],witness))

    cap=math.ceil((max(allscores)-min(allscores)+2*HALF)*UNIT)
    return check_semantics(cap),results

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("pairs")
    p.add_argument("report")
    a=p.parse_args()
    pairs,n=measured(a.pairs,PAIR_BLOB)
    report,_=measured(a.report,REPORT_BLOB)
    assert n==report["per_pair_records_bytes"]
    tested,results=audit(pairs,report)
    print("Both complete public Git blobs verified; signed roundtrip on difference ticks:",tested)
    for (panel,neg,med,same,nz,mz,pz,lo,hi,alo,ahi,lin,w1,w2) in results:
        print(f"{panel}: pairs=512 negative_before_round={neg} median_binary32_ticks={med}")
        print(f"  same_export={same}; paired difference nonzero={nz}, -0.0={mz}, +0.0={pz}")
        print(f"  certified bounds: pre-export equal within-pair [{lo},{hi}], distinct among same-export [{alo},{ahi}]")
        print(f"  persisted archive: shallow 0/512 (both input formats), linear same-token+coord+mask {lin}/512, inverted DSP 512/512")
        print(f"  concrete export alias: {w1[0]} equal decimal {w1[1]} pair delta {w1[2]}")
        print(f"  row-local +0.0 both lifts: {w2[0]} using tick pairs ({w2[1]},{w2[1]}) and ({w2[1]},{w2[1]-1})")
