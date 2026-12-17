"""D3 public-only arithmetic cross-check. Argument: <pinned research/stage14_open_signal>.
No repository modules, private artifacts, model or optimizer imports. Never an execution permit.
"""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import sys,json

PIN="523eae920b8dc69e90185380dca08dee08d02ca5"
T,F,A,C="onset_and_offset","open_signed_frequency","amplitude_ordering","continuous_c5_phase"
P,I,H="phase2_promotion","in_dist_same_regime","phase2_heldout_tpl"
V,S,D="full116","first92","direct"
Q=("fp32","bf16")
SEEDS=tuple(range(2241900,2245901,1000))
ROW={T:(V,S,D), F:(V,S), A:(S,), C:(S,)}
SPLIT={T:(P,I,H), F:(P,I), A:(P,H), C:(P,H)}
MATRIX=[(e,v,s) for e in ROW for v in ROW[e] for s in SEEDS]
NAME=lambda e,v,s: f"{e}/{v}_qr_plus_v2f_ext_c_g025_s{s}"
N=512
STEP=40*(4096//128)
LIMIT=44800
CAP=35
def need(v):
    if not v: raise ValueError("frozen evidence mismatch")
def checked(p,h):
    b=p.read_bytes()
    need(sha256(b).hexdigest()==h)
    return b
def read(root):
    folder=root/"v2j_a4_linux_sentinel"
    m=checked(folder/"SHA256SUMS","2d82c79a374a46041c07a93e5c61623f98ba279a17e54dd43c9606c41186be6f")
    pack={k[2:]:checked(folder/k,h) for h,k in (s.split("  ") for s in m.decode().splitlines())}
    need(len(pack)==20)
    s,f,mock=[json.loads(pack[k]) for k in ("SENTINEL_SUMMARY.json","scoring/frozen_a4.json",
                                          "engine/synthetic_receipt.json")]
    a3=json.loads(checked(root/"v2j_a3_linux_reference/RUN_SUMMARY.json",
       "33ac45c8583c602527e24a1e8c2e32da9b3d14a16803b3a211eace326c4200f1"))
    legacy=root/"v2j_a_guarded_archive/linux_r5"
    r=json.loads(checked(legacy/"admission_negative.json",
       "9056c2df57fa31fcafd9ab837be8ae70b8ba53fcad442eb3292f1ba7c667f6e3"))
    prior=json.loads(checked(legacy/"offline_evidence.json",
       "9d2097795b962f248d2c4e4ab9606db82990825eec8bc9670ecc8f53f0e31d89"))
    need(r["decision"]==s["decision"]==f["decision"]=="NO_GO" and not r["fit_permit_present"]
         and r["historical_fits"]==r["historical_updates"]==0 and
         prior["synthetic"]["synthetic_updates"]==1 and prior["synthetic"]["historical_updates"]==0)
    need(a3["scope"]=="INPUT_REFERENCE_ONLY" and a3["policy"]["new_fits"]==
         a3["policy"]["optimizer_updates"]==0 and a3["members"]==25600 and
         a3["reference"]["linux_U"]==r["first_mismatch"]["actual"]!=r["first_mismatch"]["expected"])
    need({z["name"]:z["members"] for z in a3["slices"]}==
         {e+"/"+k:(4096 if k=="phase2_probe_train" else 1024)
          for e in ROW for k in ("phase2_probe_train",*SPLIT[e])})
    need(mock["reservation"]["input_manifest"]["exposure"]==
         dict(fits=0,updates=0,synthetic_updates=1))
    report=mock["worker"]["report"]
    need(report["scope"]=="SYNTHETIC_ONLY" and report["step_meter"]["completed"]==1 and
         report["historical_updates"]==report["historical_fits"]==0)
    need(s["status"]=="PARTIAL" and s["native_fits"]==1 and
         s["optimizer_steps"]==STEP==1280 and s["reused_fits"]==0)
    need(tuple(f["fit_seeds"])==SEEDS and f["native_fit_order"]==[NAME(*a) for a in MATRIX]
         and f["unavailable_old_slots"]==[NAME(e,V,z) for e in (A,C) for z in SEEDS])
    need(len(MATRIX)==len(set(MATRIX))==CAP and len(MATRIX)*STEP==LIMIT==f["updates_if_complete"])
    need(f["axes"]=={"/".join((e,v,k)):("PLAN" if v in ROW[e] else "NO_NATIVE_FULL116")
          for e in ROW for v in ((V,S,D) if e==T else (V,S)) for k in SPLIT[e]})
    need(f["compare116minus92"]=={e+"/"+k:("PAIRED" if e in (T,F) else "NO_NATIVE_FULL116")
          for e in ROW for k in SPLIT[e]})
    cuts=f["external_count_cutoffs_only"]
    need(set(cuts)=={"/".join((e,v,k,q)) for e in (T,F) for v in ((V,D) if e==T else (V,))
                     for k in (SPLIT[T] if e==T else (P,)) for q in Q} and
         all(len(r)==2 for r in cuts.values()))
    need(all(s[k] is None for k in ("selected_arm","Linux_116_minus_92","historical_count_screen_only",
         "matched_Windows_tests","role_full116_gate","mixed_RF","frequency_ID_historical_comparator",
         "host_gate")))
    return s,cuts

def aggregate_capacity(n):
    # Combinatorial availability ONLY if all n arms succeed; not authorization or old scorer output.
    complete=Counter((e,v) for e,v,s in MATRIX[:n])
    avail={(e,v,k) for (e,v),z in complete.items() if z==5 for k in SPLIT[e]}
    pairs={(e,k) for e,v,k in avail if v==V and (e,S,k) in avail}
    raw=sum(len(SPLIT[e])*2*(6 if e in (A,C) else 1) for e,v,s in MATRIX[:n])
    return dict(last_arm=n, complete_axes=len(avail),paired_116_92=len(pairs),vectors=raw,
                eligible_old_snapshot={1:"SENTINEL",35:"COMPLETE35"}.get(n))

def ledger(s,step_debit,fit_debit):
    free_steps=LIMIT-s["optimizer_steps"]-step_debit
    free_fits=CAP-s["native_fits"]-fit_debit
    usable=min(free_fits,free_steps//STEP)
    return dict(free_fit_slots=free_fits, free_steps=free_steps, usable_complete_fits=usable,
                residual_steps=free_steps-usable*STEP,
                **aggregate_capacity(s["native_fits"]+usable))

def next_allowed(prefix,idx,step_debit,fit_debit,spent=(),incomplete=False):
    # Synthetic necessary conditions, not a replacement for permit/marker/runtime/receipt checks.
    return (type(idx) is int and idx==len(prefix)+1 and 2<=idx<=CAP and
            prefix==MATRIX[:idx-1] and not incomplete and not any(j>=idx for j in spent)
            and idx+fit_debit<=CAP and idx*STEP+step_debit<=LIMIT)

def extremes(w,b,l):
    # Two-set witnesses, not claims about possible physical predictors.
    U=set(range(N))
    H0=set(range(w))
    common=set(range(b))
    damaged=set(range(b,b+l))
    pairs=[(H0,H0)]+[(common|damaged,common)]*4
    B=set.intersection(*(r for p,r in pairs))
    L=set.union(*(p-r for p,r in pairs))
    need(B.isdisjoint(L) and L<=U and (len(B),len(L))==(b,l))
    # Same visible W counts for seed 1, maximum versus zero directed mismatch.
    r0=set(range(N-w,N)); need(len(H0-r0)==min(w,N-w))
    return True

def main(root):
    s,cuts=read(root)
    budget={name:ledger(s,j,k) for name,j,k in
            (("historical_only",0,0),("include_A4_step",1,0),("include_A4_step_and_slot",1,1))}
    need(tuple(budget["historical_only"].values())==(34,43520,34,0,35,17,5,370,"COMPLETE35"))
    need(tuple(budget["include_A4_step"].values())==(34,43519,33,1279,34,15,5,346,None))
    need(budget["include_A4_step_and_slot"]["free_fit_slots"]==33)
    for i in range(2,36):
        p=MATRIX[:i-1]
        need(next_allowed(p,i,0,0))
        for f in (0,1):
            need(next_allowed(p,i,1,f)==(i<35))
        for c in (dict(incomplete=True),dict(spent=(i,)),dict(spent=(35,))):
            need(not next_allowed(p,i,0,0,**c))
        need(not next_allowed(p,i+1,0,0) and not next_allowed(p,i-1,0,0)
             and not next_allowed(p[:-1]+[MATRIX[i-1]],i,0,0))
    need(not next_allowed([],1,0,0))
    fails=failed_refs=0
    bounds={}
    for k,w in ((P,432),(I,512),(H,424)):
        name="/".join((T,V,k))
        d=s["WBL"][name]
        need(d==dict(W_by_precision={q:w for q in Q},B=None,L=None,worst_W=None))
        for q in Q:
            target=cuts[name+"/"+q]
            fails+=w<max(target.values())
            failed_refs+=sum(w<t for t in target.values())
        bounds[k]=dict(W1_each=w, external_floor=max(target.values()), B_ceiling=w,
                       first_seed_L_ceiling=min(w,N-w))
        for b in (0,w//2,w):
            for l in (0,N-b): extremes(w,b,l)
    need((fails,failed_refs)==(4,8))
    return dict(scope="PUBLIC_ARITHMETIC_ONLY_NO_RUN",source=PIN, R5_prior_synthetic_separate=1,
                A3_updates=0,A4_diagnostic_steps=1280,A4_synthetic_steps=1,
                budgets=budget, first_seed_aggregate_bounds=bounds,
                external_conjunct_logically_fails=dict(precision_cells=fails,per_reference=failed_refs,
                   individually_unobserved=14*2*5-12),
                first_prefixes={str(n):aggregate_capacity(n) for n in (1,5,10,15,20,25,30,34,35)},
                published_B_L=None, authorization=False, decision="NO_GO")

if __name__=="__main__":
    print(json.dumps(main(Path(sys.argv[1])),sort_keys=True,indent=2))
