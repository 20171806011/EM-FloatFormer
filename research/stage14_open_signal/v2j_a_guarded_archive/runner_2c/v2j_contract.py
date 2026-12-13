"""Versioned V2-J A protocol: strictly historical. No Torch at import or replay."""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from hashlib import sha1, sha256
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
BASE = "research/stage14_open_signal"
PIN = "1619bded35762e98aa66f8712908e0dc6be211cf"
PREREG = "8c9a9fb69bbfb8146989dcad45344232d9b016fd"
PROTO_BLOB = "73b0969a838438db4dfed45a1a0a062d06756787"
MANIFEST = "6b0fd9fbd9c9f811da12504a7cf83099583cad7f4462a54918adcbb8afb689fc"
HISTORY_HEAD = "752cc0fb4d07cda18037d384f1cf9a86aa44be0e"
JOB_ID = "V2J-1619bded-20261213"
TORCH = "2.12.1+cpu"
LIMIT = 2_999_984_128
MAPPING = 1024 * 116 * 2560 * 4
ENV = dict(OMP_NUM_THREADS="4", MKL_NUM_THREADS="4", OPENBLAS_NUM_THREADS="1",
           PYTHONDONTWRITEBYTECODE="1", PYTEST_DISABLE_PLUGIN_AUTOLOAD="1")
POLICY = dict(classification="DIAGNOSTIC_HISTORY_ONLY", selected_arm=None, phase3a_admitted=False,
              gpu_spend_usd=0.0, independent_parent_confirmation=False, decision="NO_GO")
CFG = dict(absorb=True, zero_bias=False, no_decay_1d=False, pool_factor=1.0, warmup=0)
C25 = "v2f_ext_c_g025"
T, F, A, P = ("onset_and_offset", "open_signed_frequency", "amplitude_ordering", "continuous_c5_phase")
TRAIN, PROMO, ID, HELD = ("phase2_probe_train", "phase2_promotion", "in_dist_same_regime",
                          "phase2_heldout_tpl")
SPLITS = {T:(PROMO,ID,HELD), F:(PROMO,ID), A:(PROMO,HELD), P:(PROMO,HELD)}
SEEDS = (2241900, 2242900, 2243900, 2244900, 2245900)
DATA = {TRAIN:2241000, PROMO:2341000, ID:2241500, HELD:2441000}
PREC = ("fp32", "bf16")
FULL, FIRST, DIRECT = "full116", "first92", "direct"
WIDTHS = {FULL:116, FIRST:92, DIRECT:24}
BITS = {FULL:508_166_144, FIRST:508_166_144 - 4096*24*192*4}
WEIGHTS = {
    "stage14b":"ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698",
    "qr_rho0":"a0b99e4efb9d831dc952c093763d6490266a0e638c4962883e9a7ff9fc394c38",
    "global_recon_only":"a203f56aa7b822976cc71f3b0c6013399ee47479cb7c03e71d6ec4f9a098053e",
    "const_nuisance":"5f4c6558df101abbd1655a557eeb49fd1439ebbc8f077840f377e8f48041431d",
}
U = "ab776b5f4bae0c3230434aeedca46ee0f85dbd1f7d01f9f5cac74fe5dda6a9ea"
BETA = 0.6570129990577698
SCREEN = "phase2_v2i_s3_s4_screen_cpu_audit.json"
CONFIRM = "phase2_v2i_5seed_confirm_cpu_audit.json"
PROGRAMS = ("v2j_a.py","v2j_contract.py","v2j_compute.py","v2j_validate.py","v2j_associations.py","source_sha256.json")
HEX = re.compile(r"[a-f0-9]{64}")


def must(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def canonical(obj):
    return json.dumps(obj, ensure_ascii=True, sort_keys=True, allow_nan=False,
                      separators=(",",":")).encode("ascii")


def fingerprint(obj):
    return sha256(canonical(obj)).hexdigest()


def parse(data):
    def obj(items):
        r = {}
        for k,v in items:
            must(k not in r, "duplicate JSON key")
            r[k] = v
        return r

    def num(x):
        y = float(x)
        must(math.isfinite(y), "nonfinite JSON number")
        return y
    return json.loads(data, object_pairs_hook=obj, parse_constant=num, parse_float=num)


def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def bound_sources():
    must(__debug__ and sys.dont_write_bytecode, "use python -B with assertions enabled")
    path = HERE / "source_sha256.json"
    must(digest(path) == MANIFEST, "source manifest changed")
    m = parse(path.read_bytes())
    must(m["head"] == PIN and len(m["sources"]) == 40 and len(m["history"]) == 6, "manifest mismatch")
    files = set()
    for file in SRC.rglob("*"):
        must(not file.is_symlink(), "symlink in detached sources")
        if file.is_file():
            files.add(file.relative_to(SRC).as_posix())
    must(files == set(m["sources"]), "extra/missing detached source or bytecode; preserve isolated copy")
    for name, rec in m["sources"].items():
        raw = (SRC/name).read_bytes()
        verify_bytes(name, rec, raw, strict=True)
    if str(SRC) not in sys.path:
        sys.path.insert(0, str(SRC))
    from research.stage14_open_signal import phase2_v2i_verify as verify
    must(verify.rt.ROOT == SRC / BASE, "conflicting source import")
    must(verify.rt.ENV == ENV and verify.rt.LIMIT == LIMIT and verify.rt.HEAD == HISTORY_HEAD,
         "unexpected baseline constants")
    must(verify.sc.SEEDS == SEEDS and verify.sc.C25 == C25 and verify.sc.DATA_SEEDS == DATA
         and verify.sc.SPLITS == SPLITS and verify.CFG == CFG, "unexpected protocol")
    return m, verify


def verify_bytes(name, rec, raw, strict):
    lf = raw.replace(b"\r\n", b"\n")
    must(git_blob(lf) == rec["git_blob"] and sha256(lf).hexdigest() == rec["sha256_lf"],
         "Git or normalized SHA mismatch: "+name)
    actual = sha256(raw).hexdigest()
    allowed = {rec["sha256"]} if strict else {rec["sha256"],rec["sha256_lf"]}
    must(actual in allowed, "unrecognized raw byte representation: "+name)
    if actual != rec["sha256"]:
        must(sha256(lf.replace(b"\n", b"\r\n")).hexdigest() == rec["sha256"],
             "historical CRLF reconstruction failed: "+name)
    return actual


def program_hashes():
    return {name:digest(HERE/name) for name in PROGRAMS}


def weight_paths(cache):
    return {key:cache/"checkpoints"/("stage14b/stage14b_full_final.pt" if key=="stage14b"
             else "phase2_ssl/phase2_"+key+"_s24101_exported.pt") for key in WEIGHTS}


def weights(cache):
    out = {}
    for key, p in weight_paths(cache).items():
        if not p.is_file():
            out[key] = "MISSING"
        elif not p.resolve().is_relative_to(cache.resolve()) or p.is_symlink():
            out[key] = "NOT_LOCAL_REGULAR_FILE"
        else:
            out[key] = digest(p)
    return out


def tag(view, seed):
    must(view in WIDTHS and seed in SEEDS, "illegal view or seed")
    return f"{view}_qr_plus_{C25}_s{seed}"


@dataclass(frozen=True)
class Fit:
    endpoint: str
    view: str
    seed: int

    @property
    def tag(self):
        return tag(self.view,self.seed)

    @property
    def design(self):
        return "LEGACY_DIRECT" if self.view == DIRECT else ("A" if self.endpoint in (A,P) else "B")


def fits():
    return tuple(Fit(ep,view,s) for ep in SPLITS for view in
                 ((FULL,FIRST,DIRECT) if ep==T else (FULL,FIRST) if ep==F else (FIRST,)) for s in SEEDS)


def protocol():
    plan = fits()
    counts = Counter(f.view for f in plan)
    must(counts == {FULL:10,FIRST:20,DIRECT:5} and len(set(plan)) == 35, "invalid matrix")
    return dict(new_fits=35,full116_fits=10,first92_fits=20,direct_fits=5,reused_full116=10,
                total_updates=44800, encoder_updates=0,task_heads=0,independent_seeds=0,seeds=DATA,
                fit_seed=SEEDS[0],fit_seeds=list(SEEDS),role_seed=SEEDS[0],train_pairs=2048,eval_pairs=512,
                batch_size=128,epochs=40,steps_per_fit=1280,optimizer="FP32 AdamW",lr=.001,
                eps=1e-8,weight_decay=.01,clip_grad_norm=1.,schedule="cosine to 0.00005",
                eval="materialized FP32 and BF16 RNE; frozen FP32 reader",full116_config=CFG,first92_config=CFG,
                compact_bytes_per_view=BITS,max_ambient_mapping_bytes=MAPPING,memory_limit_bytes=LIMIT,
                seed_scope="initialization and shuffle only; same exposed historical parents",
                direct_config="legacy_external_alpha",views=WIDTHS,selection="none",calibration="train only",
                new_fit_plan=[dict(endpoint=f.endpoint,view=f.view,seed=f.seed,design=f.design) for f in plan])


def equal_slices(old, new):
    for k,v in old.items():
        if k == "H_sha256":
            must(v[C25]==new[k][C25],"C25 sketch mismatch")
        elif k=="bf16_Ut_inverse":
            if C25 in v:
                must(v[C25]==new[k][C25],"C25 inverse mismatch")
        else:
            must(canonical(v)==canonical(new[k]), "slice mismatch: "+k)


def reuse(ep, confirm, sc):
    must(ep in (A,P), "only role runs reusable")
    src = confirm["endpoints"][ep]
    runs = {tag(FULL,s): src[FULL][tag(FULL,s)] for s in SEEDS}
    for s in SEEDS:
        r = runs[tag(FULL,s)]
        must((r["seed"],r["variant"],r["design"],r["fit"]["config"]) == (s,C25,"A","S_absorb"),
             "not a matched archived role fit")
        must(r["fit"]["role_sha256"] == src["slices"][TRAIN]["roles"]["digest"],"role mismatch")
    must(sc.summarize_seeds(runs,C25,SEEDS) == src["five_seed"][C25],"role summary mismatch")
    return runs


def safe_history(history):
    """All six, only six. Reject sidecars, case collisions, links, and any stale job."""
    must(history.is_dir() and not history.is_symlink(),"history directory missing or linked")
    records=parse((HERE/"source_sha256.json").read_bytes())["history"]
    files=list(history.iterdir())
    must(len(files)==6 and {p.name for p in files}==set(records),
         "history must contain only six pinned files; partial, temporary, or unknown entry")
    must(all(p.is_file() and not p.is_symlink() and p.resolve(strict=True)==p.absolute() for p in files),
         "linked or nonregular historical artifact")


def archives(history, verify, manifest):
    """Verify actual bytes, replay originals, discard large references before any fit."""
    safe_history(history)
    prior = {}
    raw, original = {}, {}
    for key, (name, oid) in verify.rt.ARCHIVES.items():
        rec = manifest["history"][name]
        must(rec["git_blob"] == oid, "Git archive pin mismatch")
        b = (history/name).read_bytes()
        raw[name] = verify_bytes(name,rec,b,False)
        original[name] = rec["sha256"]
        d = prior[key] = parse(b)
        e = d["execution_audit"]
        must(d["status"]=="COMPLETE" and d["torch_version"]==TORCH and d["device"]=="cpu"
             and d["threads"]==4 and e["exit_code"]==0 and e["attached_suspended"] is True
             and 0<e["PeakPagefileUsage"]<=e["process_and_job_commit_limit_bytes"]==LIMIT,
             "unsealed historical reference: "+key)
    h = prior["H"]
    must(h["checkpoint_sha256"] == prior["F"]["checkpoint_sha256"] == prior["E"]["checkpoint_sha256"]
         == WEIGHTS, "reference weight disagreement")
    host = prior["RF"]["host"]
    must(host["source_sha256"]==WEIGHTS["global_recon_only"] and host["stage14b_sha256"]==WEIGHTS["stage14b"]
         and host["U_sha256"]==h["U_sha256"]==prior["F"]["U_sha256"]==U, "host pin mismatch")
    both = []
    source_hashes = verify.rt.sources("screen")
    for name in (SCREEN,CONFIRM):
        b = (history/name).read_bytes()
        raw[name] = verify_bytes(name,manifest["history"][name],b,True)
        item = parse(b)
        verify.rt.policy_guard(item)
        e = item["execution_audit"]
        must(item["head"]==HISTORY_HEAD and item["status"]=="COMPLETE" and item["source_sha256"]==source_hashes
             and item["reference_sha256"]==original and item["checkpoint_sha256"]==WEIGHTS
             and item["device"]=="cpu" and item["torch_version"]==TORCH and item["threads"]==4
             and item["U_sha256"]==U and item["beta_r"]==BETA
             and e["attached_suspended"] is True and e["exit_code"]==0 and e["environment"]==ENV
             and 0<item["wall_time_s"]<=e["wall_time_s"] and e["PeakWorkingSetSize"]>0
             and 0<item["peak_private_memory_bytes"]<=e["PeakPagefileUsage"]<=LIMIT
             and 0<e["PeakJobMemoryUsed"]<=e["process_and_job_commit_limit_bytes"]==LIMIT,
             "V2-I source/provenance mismatch")
        both.append(item)
    sc, cf = both
    must(cf["screen_sha256"]==raw[SCREEN] and cf["factored_parity"]==sc["factored_parity"]
         and cf["W_ARM"]==sc["screen_winner"]=="v2i_s3" and sc["factored_parity"]["passed"] is True,
         "V2-I crosslink mismatch")
    must(verify.sc.screen_decision(sc)==sc["screen_decision"], "screen decision mismatch")
    verify._physical(sc,prior,Counter())
    verify._endpoints(sc,prior,Counter())
    verify._endpoints(cf,prior,Counter(),sc)
    original_summary = verify.confirm.v2i_go_nogo_summary(sc,cf,prior)
    must(cf["v2i_go_nogo_summary"]==original_summary and original_summary["decision"]=="NO_GO"
         and len(original_summary["failed_cells"])==11, "original V2-I replay disagreement")
    role = {}
    for ep in (A,P):
        for key in (TRAIN,*SPLITS[ep]):
            old = sc["endpoints"][ep]["slices"][key]
            new = cf["endpoints"][ep]["slices"][key]
            equal_slices(old,new)
        role[ep] = reuse(ep,cf,verify.sc)
    refs = {ep: dict(slices=(cf if ep in (A,P) else sc)["endpoints"][ep]["slices"])
            for ep in SPLITS}
    diagnostics = dict(sources_matched=len(source_hashes), raw_history_sha256=raw,
                       original_reference_sha256=original,
                       original_s3_failed_cells=len(original_summary["failed_cells"]),
                       role_record_sha256={ep:{k:fingerprint(r) for k,r in runs.items()}
                                           for ep,runs in role.items()})
    return dict(refs=refs,role=role,provenance=diagnostics,parity=sc["factored_parity"],
                factorial=h["endpoints"][T]["direct"][verify.S1]["factorial"])


def require_worker_env():
    must(os.name=="nt" and __debug__ and sys.dont_write_bytecode
         and all(os.environ.get(k)==v for k,v in ENV.items())
         and os.environ.get("V2J_JOB") and os.environ.get("V2J_RUN")==JOB_ID,
         "guarded Windows worker required")
