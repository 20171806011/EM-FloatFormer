"""Trusted orchestrator. Raw arrays and final byte packets stay in memory.

The scorer (B's pinned standalone code) can inspect raw. The decoder (separate
new isolated processes) cannot inspect that code or labels. No raw export.
"""
import argparse
from collections import Counter
import hashlib
import importlib.machinery
import importlib.util
import itertools
import json
import os
from pathlib import Path
import secrets
import select
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from cases import TOTAL_CASES, RAW_B, generate, queries
from sealed_decoder import BLOCK, RAW, ROW_B, PACKET_B
PREFREEZE="f4105fca7a1d8c961435b197f5bbf9cb47d92e2a6d38c97044cc8dee45f6839c"
PARENT="46d21a261cf10f2b3d80c20e078e7a027296a6f7"
TRUTH_SHA="fa4da0228b1da22faa4d14d3ee74b03b157861c5d272ca9be72cce2905aa7894"


def need(x,msg):
    if not x: raise ValueError(msg)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def canon(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":"),allow_nan=False).encode()


def decode_file(file,sha):
    orig=file.read_bytes()
    need(not file.is_symlink() and digest(orig)==sha==TRUTH_SHA,"wrong independent B truth source")
    class Loader(importlib.machinery.SourceFileLoader):
        def get_code(self, fullname):
            return self.source_to_code(orig,str(file))
    spec=importlib.util.spec_from_loader("g2_raw_only_truth",Loader("g2_raw_only_truth",str(file)))
    module=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=module
    spec.loader.exec_module(module)
    return module


def dims(raw):
    need(len(raw)==RAW_B,"raw spec")
    q=list(struct.iter_unpack("<ff",raw))
    scale=1 if all(x.is_integer() and y.is_integer() for x,y in q) else 64
    need(all((x*scale).is_integer() and (y*scale).is_integer() for x,y in q),"exact integer I/Q sidecar")
    return [(int(x*scale),int(y*scale)) for x,y in q]


def ground(truth,raw,qs):
    unpack=dims(raw)
    info=truth.derive(unpack,[True]*8192)
    a,b=info["reference"]
    ref_energy=sum(x*x+y*y for x,y in unpack[a:b])
    need(b-a==128 and ref_energy>0,"raw reference support")
    for v in info["bursts"].values():
        ene=sum(x*x+y*y for x,y in unpack[v.start:v.stop])
        need(v.stop-v.start==128 and v.dot_imag==0 and v.dot_real*v.dot_real==ene*ref_energy,
             "raw truth requires exact common coherent pulse up to gain/sign")
    out=[]
    for q in qs:
        m=q["ask"]
        s=q.get("polarity","same")
        ans=truth.answer(info,s,ref=q.get("ref"),window=q.get("window"))
        if m=="order":
            out.append("same_first" if ans["order"]=="EARLIER" else "inverted_first")
        elif m=="support":
            out.append(list(ans["window"]))
        elif m=="relative":
            out.append(ans["signed_offset"])
        elif m=="contains":
            out.append(ans["fully_inside"])
        else:
            n=ans["absolute_tick"]
            lo,hi=ans["window"]
            out.append([n,n+(hi-lo)])
    return out


def fresh_env(directory):
    root=Path(directory)
    for k in ("home","tmp","cache"):
        (root/k).mkdir(exist_ok=False,mode=0o700)
    # Narrow allowlist. No owner identifiers, local project variables or I/Q paths.
    return {"HOME":str(root/"home"),"TMPDIR":str(root/"tmp"),"HF_HOME":str(root/"cache"),
            "PATH":"/usr/bin:/bin","LANG":"C.UTF-8","LC_ALL":"C.UTF-8","OMP_NUM_THREADS":"1",
            "OPENBLAS_NUM_THREADS":"1","MKL_NUM_THREADS":"1","CUDA_VISIBLE_DEVICES":"",
            "HF_HUB_OFFLINE":"1","HF_HUB_DISABLE_IMPLICIT_TOKEN":"1","HF_HUB_DISABLE_TELEMETRY":"1"}


def run_encoder(a,raw):
    need(len(raw)==TOTAL_CASES*RAW_B,"fixed all-case input")
    with TemporaryDirectory(prefix="sealed-g2-encode-") as t:
        cmd=[str(a.python),"-I","-B",str(HERE/"encode.py")]
        for n in ("a_package","linux","project_src","prior","cache","parent_host","scipy_wheel"):
            cmd += ["--"+n.replace("_","-"),str(getattr(a,n))]
        r=subprocess.run(cmd,input=raw,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                         cwd=t,env=fresh_env(t),timeout=240,check=False,close_fds=True)
        need(r.returncode==0 and len(r.stdout)==TOTAL_CASES*PACKET_B,"literal full encoder batch failed")
        need(not r.stderr,"unexpected encoder stderr")
        return [r.stdout[j:j+PACKET_B] for j in range(0,len(r.stdout),PACKET_B)]


def run_decoder(packet, qs, *, malformed=False, short=False):
    with TemporaryDirectory(prefix="sealed-g2-decode-") as t:
        # Copy *only* reviewed decoder code into a new directory. It does not
        # need a file path to any of the encoder, scorer, weights or raw files.
        shim=Path(t)/"entry.py"
        shim.write_bytes((HERE/"sealed_decoder.py").read_bytes())
        argv=[sys.executable,"-I","-B","-S",str(shim)]
        env=fresh_env(t)
        if short:
            p=subprocess.run(argv,input=packet,cwd=t,env=env,capture_output=True,timeout=12,close_fds=True)
            need(p.returncode==2 and not p.stderr and p.stdout.startswith(b'{'),"length negative")
            return json.loads(p.stdout)
        with subprocess.Popen(argv,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                              cwd=t,env=env,close_fds=True) as p:
            try:
                # No sample, query, reference or case name has been sent in the
                # frame other than the raw final BF16 bytes themselves.
                need(len(packet)==PACKET_B,"fixed frame")
                p.stdin.write(packet)
                p.stdin.flush()
                opened,_,_=select.select([p.stdout],[],[],15)
                need(len(opened)==1,"decoder silence after frame")
                line=p.stdout.readline()
                if line!=b"READY\n":
                    rest,err=p.communicate(timeout=12)
                    need(malformed and p.returncode==2 and not err,"pre-query rejection")
                    return json.loads(line+rest)
                out,err=p.communicate(input=canon({"queries":qs})+b"\n",timeout=15)
                need(not err and p.returncode==(2 if malformed else 0),"late query subprocess")
                return json.loads(out)
            finally:
                if p.poll() is None:
                    p.kill()


def controls(sample,qs):
    def rows(p):
        return [p[i*ROW_B:(i+1)*ROW_B] for i in range(RAW)]
    t=rows(sample)
    quiet,n=Counter(t).most_common(1)[0]
    need(n==61,"control seed not in protocol")
    i,j,k=(n for n,x in enumerate(t) if x!=quiet)
    same = i if t[i]==t[j] else k
    other = k if same==i else i
    def altered(r,value):
        return sample[:r*ROW_B]+value+sample[(r+1)*ROW_B:]
    changed=bytearray(t[same]); changed[0]^=1
    quiet_case=altered(other,quiet)
    shared_case=altered(other,t[j])
    all_distinct=altered(same,bytes(changed))
    nan_case=b"\x80\x7f"+sample[2:]
    got={
        "missing_event":run_decoder(quiet_case,qs),
        "both_candidate_same":run_decoder(shared_case,qs),
        "one_bit_breaks_exact_row":run_decoder(all_distinct,qs),
        "bad_length":run_decoder(sample[:-1],qs,short=True),
        "nonfinite":run_decoder(nan_case,qs,malformed=True),
        "bad_query_with_locator":run_decoder(sample,[{"ask":"support","polarity":"same","onset":1408}],malformed=True),
    }
    for name,val in got.items():
        need(val["status"] == ("UNKNOWN" if name in ("missing_event","both_candidate_same","one_bit_breaks_exact_row")
             else "REJECTED"),"negative not caught "+name)
    return {k:v["reason"] for k,v in got.items()}


def result(a):
    need(digest((HERE/"PREFREEZE.md").read_bytes())==PREFREEZE,"prefreeze bytes")
    b=decode_file(a.truth,a.truth_sha256)
    samples=list(generate())
    need(len(samples)==TOTAL_CASES==14,"case count")
    qs=queries()
    expected={name:ground(b,raw,qs) for name,raw in samples}
    clean=[name for name,_ in samples[:12]]
    # Independent observable pointwise power and raw proof sanity checks.
    prefix=dict(samples)
    raw_pair_valid=0
    for x,y in zip(clean[::2],clean[1::2],strict=True):
        p,d=dims(prefix[x]),dims(prefix[y])
        need(p!=d and [i*i+j*j for i,j in p]==[i*i+j*j for i,j in d],"pointwise power mismatch")
        need(expected[x][0]!=expected[y][0] and expected[x][3]*expected[y][3]<0,"raw order/offset swap")
        raw_pair_valid+=1
    # Hide physical episode order from the encoder and decoder. All episodes
    # share one wire length and each adjudication uses one fresh process.
    shuffled=list(samples)
    secrets.SystemRandom().shuffle(shuffled)
    packets=run_encoder(a,b"".join(r for _,r in shuffled))
    by={name:p for (name,_),p in zip(shuffled,packets,strict=True)}
    if a.ephemeral_audit_dir:
        # Explicit same-computer independent reviewer handoff. Never publish
        # user/checkpoint-derived prefix bytes, and don't create a raw file.
        d=a.ephemeral_audit_dir
        need(d.parent==Path("/tmp") and d.is_dir() and not d.is_symlink() and
             d.stat().st_mode & 0o777 == 0o700 and not list(d.iterdir()),"private /tmp handoff directory")
        for n,name in enumerate(clean[:2],1):
            fd=os.open(d/f"packet-{n}.bin",os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
            with os.fdopen(fd,"wb") as f:
                f.write(by[name])
    obs={}
    for name,_ in shuffled:
        obs[name]=run_decoder(by[name],qs)
    score={m:{"correct":0,"wrong":0,"unknown":0} for m in
           ("order","support","relative","contains","clock")}
    contain=Counter()
    clock_checks=Counter()
    for name in clean:
        r=obs[name]
        want=expected[name]
        if r["status"]=="ANSWERED":
            got=r["answers"]
            need(type(got) is list and len(got)==len(want)==len(qs),"answer cardinality")
            for q,x,y in zip(qs,got,want,strict=True):
                ok=type(x) is type(y) and x==y
                score[q["ask"]]["correct" if ok else "wrong"]+=1
                if q["ask"]=="contains":
                    contain["true" if x else "false"]+=1
            for case in (15,18): # three adjacent clock refs per polarity (within same sealed frame)
                val=got[case:case+3]
                clock_checks["shift_257"]+=int(val[1]==[v+257 for v in val[0]])
                clock_checks["equivalent_reference"]+=int(val[2]==val[0])
        else:
            need(r["status"]=="UNKNOWN","unexpected official packet rejection")
            for q in qs: score[q["ask"]]["unknown"]+=1
    same,loss,distinct=0,0,0
    for x,y in itertools.combinations(clean,2):
        if by[x]==by[y]:
            same+=1
            loss+=int(any(v!=w for v,w in zip(expected[x],expected[y],strict=True)))
        else: distinct+=1
    within=[]
    for x,y in zip(clean[::2],clean[1::2],strict=True):
        within.append(dict(same_full=by[x]==by[y],
            same_legacy_metadata_rows=by[x][88*ROW_B:92*ROW_B]==by[y][88*ROW_B:92*ROW_B],
            differing_full_bytes=sum(i!=j for i,j in zip(by[x],by[y],strict=True))))
    stress={}
    for name in ("gain_perturb","shift_perturb"):
        r=obs[name]
        need(r["status"] in ("UNKNOWN","ANSWERED"),"stress transport")
        stress[name]=dict(status=r["status"],reason=r.get("reason"),
                          correct_if_answered=(r["answers"]==expected[name] if r["status"]=="ANSWERED" else None),
                          independent_raw_truth_valid=True)
    count_neg=controls(by[clean[0]],qs)
    return dict(status="SEALED_PUBLIC_ABI_OBSERVED",parent_ref=PARENT,prefreeze_sha256=PREFREEZE,
        independent_truth_sha256=a.truth_sha256,real_4b=False,gpu=False,stage_C="NOT_EVALUATED",
        claimer="SCOPED_COHERENT_3_PILOT_ONLY",raw_case_count=len(samples),clean_cases=len(clean),
        encoder_calls=len(by),primary_encodes_per_wave=1,isolated_clean_decoders=len(clean),
        total_primary_and_stress_decoders=len(obs),decoder_uses_private_projection=False,
        no_alternate_signal_representation=True,final_packet_B=PACKET_B,late_questions_per_case=len(qs),
        clean_answers=score,contains_observed=dict(contain),clock_relations=dict(clock_checks),
        paired_equal_power_raw=raw_pair_valid,paired_records=within,
        intra_clean_pairs=same+distinct,equal_full_packet_pairs=same,distinct_packet_pairs=distinct,
        same_packet_same_question_different_truth_pairs=loss,stress=stress,negative_controls=count_neg,
        public_raw_or_packet_exports=0,training_steps=0,CU=0)


if __name__=="__main__":
    p=argparse.ArgumentParser(allow_abbrev=False)
    for k in ("python","a-package","linux","project-src","prior","cache","parent-host","scipy-wheel","truth"):
        p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--truth-sha256",required=True)
    p.add_argument("--ephemeral-audit-dir",type=Path,help="optional pre-created mode-700 /tmp for same-computer review only")
    a=p.parse_args()
    need(all(v.is_absolute() for v in vars(a).values() if isinstance(v,Path)),"absolute authorized materials")
    print(json.dumps(result(a),indent=2,sort_keys=True,allow_nan=False))
