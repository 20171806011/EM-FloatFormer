"""Read-only public Stage15 contrast audit; executes none of the producer code."""
import argparse
import ast
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
from urllib.request import urlopen

PIN = "51bf031b44ea2054afb2f67a49a4c967644511fc"
BASE = f"https://raw.githubusercontent.com/20171806011/EM-FloatFormer/{PIN}/research/stage14_open_signal"
SRC = {
    "b250.json": ("results_stage15/m3b_curve_arm_b_tok250000.json",
                  "64c4c6a8862ac830f9000759c6ddd67f3389759e"),
    "atomic_suite.py": ("atomic_suite.py","0b7c785cbce07a6b261b3beb0184c7b647514176"),
    "stage15_train.py": ("stage15_train.py","193a21cbb3f6ac333bc5c982d292c5f9e400018f"),
    "stage14b_align.py": ("stage14b_align.py","cfe3e9cf322679032a9367ea9a02bd5abbd4c7f8"),
    "config.json": ("configs/stage15_pilot_v2.json","21a617405b74e08472b1b7c48b0b7e30cf2a7c2b"),
    "closure.md": ("results_stage15/M3B_PHASE0_NEGATIVE_CLOSURE.md",
                   "e658268a8da41e78c3b817419e645a091dbf9c26"),
    "opened.json": ("results_stage15/pilot_v2_opened_panels.json",
                    "b6b23f354033a85f88d8b14a8ecddd1588c418a5"),
}
ROOT = Path(__file__).resolve().parent / "sources"
FAMILIES = ("amplitude_ordering","signed_frequency_offset","c5_relative_phase")


def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest()


def read_all(download):
    loaded = {}
    ROOT.mkdir(exist_ok=True) if download else None
    for name,(path,expected) in SRC.items():
        local = ROOT/name
        if download:
            with urlopen(f"{BASE}/{path}",timeout=60) as src:
                data = src.read()
            assert git_blob(data)==expected
            local.write_bytes(data)
        data = local.read_bytes()
        assert git_blob(data)==expected, name
        loaded[name] = data.decode("utf-8")
    return loaded


def source_function(module, name):
    return next(fn for fn in ast.parse(module).body if isinstance(fn,ast.FunctionDef)
                and fn.name==name)


def audit_producer(files):
    atomic=files["atomic_suite.py"]
    f = source_function(atomic,"_generate_primary_paired_suite")
    for m in (0,1):
        index=f"member_{m}"
        target=f"sw_m{m}"
        node=next(n for n in ast.walk(f) if isinstance(n,ast.Assign)
                  and any(isinstance(t,ast.Name) and t.id==target for t in n.targets))
        assert isinstance(node.value,ast.Call)
        kw={x.arg:ast.unparse(x.value) for x in node.value.keywords}
        assert kw["pages"]==f"donor.{index}.pages"
        assert kw["donor_targets"]==f"donor.{index}.targets"
        for field in ("metadata","prompt_text","required_slots","targets","gold_evidence",
                      "gold_json","window_total_samples","answerable","parent_group_id"):
            assert kw[field]==f"p_orig.{index}.{field}"
    tok = ast.get_source_segment(atomic, source_function(atomic,"generate_m3b_curve_panels"))
    assert 'split="curve"' in tok and 'int(seed) + idx * 100' in tok
    gen = ast.get_source_segment(atomic,f)
    for text in ("rng.shuffle(polarities)", "amp_templates[amp_tpl_assign[k]]",
                 "Compare RMS amplitude of burst A [", "rng.standard_normal(n)",
                 'pg_prefix}_{family}_pair_{pair_num:04d}'):
        assert text in gen
    tr=files["stage15_train.py"]
    rows=ast.get_source_segment(tr,source_function(tr,"evaluate_paired_suites_b1_rows"))
    assert rows.count("targets=mem.targets")==2
    assert rows.count('"raw_output": preds_')==2
    score=ast.get_source_segment(tr,source_function(tr,"strict_score_paired_suite"))
    assert 'targets=d_tgt' in score
    assert 'str(s_row["raw_output"]).strip() == str(d_row["raw_output"]).strip()' in score
    assert '"intact_pair_ok": intact_pair_ok' in score and '"swap_pair_ok": swap_pair_ok' in score
    writer=ast.get_source_segment(tr,source_function(tr,"run_m3b_eval_curve"))
    assert '"family_scores": fam_sc' in writer
    assert '"continuous_angle_diag": cont_diag' in writer
    decoder=ast.get_source_segment(files["stage14b_align.py"],
                                   source_function(files["stage14b_align.py"],
                                                   "greedy_decode_examples_batched"))
    assert 'examples[i].pages' in decoder and 'examples[i].metadata' in decoder
    assert 'ex.prompt_text' in decoder and 'torch.cat([pre_e, sig_e, post_e]' in decoder
    assert 'logits.argmax' in decoder and 'gold_json' not in decoder


def flag(row,key,n):
    vals=row[key]
    assert len(vals)==n and all(type(x) is int and x in (0,1) for x in vals)
    return vals


def table(pairs):
    c=Counter(pairs)
    return {f"{a},{b}":c[a,b] for a,b in ((0,0),(0,1),(1,0),(1,1))}


def rate_count(row,key,n):
    derived = F(str(row[key])) * n
    assert derived.denominator == 1
    return int(derived)


def audit_family(f,row,seed,n):
    a,s,frozen,frozen_b=(flag(row,k,n) for k in
                       ("intact_pair_ok","swap_pair_ok","frozen_14b_pair_ok",
                        "frozen_b_current_pair_ok"))
    ids=row["pair_ids"]
    assert len(ids)==n and len(set(ids))==n
    assert ids==[f"curve_pair_s{seed}_{f}_{p:04d}" for p in range(n)]
    strata=row["stratum_ids"]
    assert len(strata)==n
    assert set(Counter(strata).values())=={20} and len(set(strata))==10
    assert row["num_pairs"]==n and row["family"]==f
    assert (sum(a),sum(s),sum(frozen),sum(frozen_b))==(
        row["both_correct_count"],row["swap_both_correct_count"],
        row["frozen_14b_both_correct_count"],row["frozen_b_current_both_correct_count"])
    assert sum(a)-sum(s)==row["swap_lead_count"]
    c=table(zip(a,s))
    d_by_stratum=defaultdict(list)
    for st,i,j in zip(strata,a,s):
        d_by_stratum[st].append((i,j))
    donor_denom=2*n # full rows, complete within-panel permutation and decoded output keys in scorer
    raw_text_matches=rate_count(row,"donor_prediction_reproduction_rate",donor_denom)
    donor_truth_correct=rate_count(row,"swap_donor_correct_marginal_acc",donor_denom)
    return {
      "seed":seed,"num_pairs":n,"both_correct_intact":sum(a),"both_correct_swap_recipient_truth":sum(s),
      "net_intact_minus_swap":sum(a)-sum(s),
      "paired_flags_intact_swap":c,
      "paired_flags_intact_frozen_14b":table(zip(a,frozen)),
      "paired_flags_intact_frozen_same_frontend":table(zip(a,frozen_b)),
      "strata_intact_swap":{k:table(v) for k,v in sorted(d_by_stratum.items())},
      "decoded_members_per_arm":donor_denom,
      "raw_output_exact_donor_matches":raw_text_matches,
      "swap_members_correct_on_donor_truth":donor_truth_correct,
      "published_donor_truth_both_correct":rate_count(row,"swap_donor_correct_both_acc",n),
      "donor_matches_that_fail_donor_truth_lower_bound":
          max(0,raw_text_matches-donor_truth_correct),
    }


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument("--download",action="store_true")
    args=cli.parse_args()
    files=read_all(args.download)
    audit_producer(files)
    opened=json.loads(files["opened.json"])
    assert opened=={"schema":"stage15_m3b_opened_panels_v1",
                    "status":"V2_NEGATIVE_STOPPED_FOR_PHASE1",
                    "qual_opened":False,"qual_bridge_opened":False,"panels":{}}
    assert "Phase 1 512-pair P0/P1 table: " in files["closure.md"] and "PENDING_PHASE1" in files["closure.md"]
    report=json.loads(files["b250.json"])
    cfg=json.loads(files["config.json"])
    edit=next(v for v in cfg.values() if isinstance(v,dict) and "curve_seed" in v)
    seed,n=edit["curve_seed"],edit["curve_pairs_per_family"]
    assert seed==152100 and n==200
    assert (report["arm"],report["dose_tokens"],report["schema"],report["eval_batch_size"])==(
        "arm_b",250000,"stage15_m3b_curve_dose_v1",8)
    assert report["curve_margin"]["passed"] is False and report["eval_equal_length_buckets"] is True
    assert set(report["family_scores"])==set(FAMILIES)
    diag={fam:audit_family(fam,report["family_scores"][fam],seed+100*i,n)
          for i,fam in enumerate(FAMILIES)}
    ids=[set(report["family_scores"][f]["pair_ids"]) for f in FAMILIES]
    assert len(set.union(*ids)) == sum(map(len,ids))
    assert diag["amplitude_ordering"]["paired_flags_intact_swap"]=={
        "0,0":146,"0,1":26,"1,0":26,"1,1":2}
    assert diag["amplitude_ordering"]["donor_matches_that_fail_donor_truth_lower_bound"]==192
    assert diag["c5_relative_phase"]["donor_matches_that_fail_donor_truth_lower_bound"]==400
    result = {
        "source_commit":PIN,
        "published_report_timestamp":report["generated_utc"],
        "checkpoint_sha256":report["checkpoint_sha256"],
        "chip":report["hardware"]["gpu_name"],
        "eval_batch_size":report["eval_batch_size"],
        "qual_opened":opened["qual_opened"],
        "qual_bridge_opened":opened["qual_bridge_opened"],
        "cross_family_common_pair_ids":len(set.intersection(*ids)),
        "family_generator":"separate synthetic curve draws per family; sampling seed +100 each",
        "source_check":"recipient metadata/prompt/windows/evidence/targets fixed; donor pages change",
        "families":diag,
        "host_invocations":0,
        "new_signal_acquisitions":0,
        "blob_sha1":{name:sha for name,(rel,sha) in SRC.items()},
    }
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
