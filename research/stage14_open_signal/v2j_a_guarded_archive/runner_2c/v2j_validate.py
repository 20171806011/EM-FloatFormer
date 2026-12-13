"""Tensor-free, member-by-member validator. Parent calls this before sealing."""
from __future__ import annotations

from collections import Counter
import math
from v2j_contract import (
    A,P,T,F,TRAIN,SPLITS,SEEDS,DATA,C25,FULL,FIRST,DIRECT,WIDTHS,BITS,CFG,
    U,BETA,WEIGHTS,PIN,PREREG,POLICY,ENV,LIMIT,TORCH,JOB_ID,HEX,
    must,canonical,equal_slices,protocol,fits,tag,program_hashes,fingerprint,parse,digest,MANIFEST,MAPPING,
)


from v2j_associations import verify_associations,verify_body


def _positive_time(t):
    return type(t) in (int,float) and 0<t and (type(t) is int or math.isfinite(t))


def _digest(s):
    return type(s) is str and HEX.fullmatch(s) is not None


def receipt(e,worker_wall,peak):
    for k in ("exit_code","active_process_limit","worker_pid","wall_limit_s","PeakPagefileUsage",
              "PeakWorkingSetSize","PeakJobMemoryUsed","process_and_job_commit_limit_bytes"):
        must(type(e[k]) is int,"integer worker field: "+k)
    must(type(peak) is int and all(_positive_time(v) for v in
         (worker_wall,e["wall_time_s"],e["cpu_time_s"])),"timing or peak type")
    must(e["attached_suspended"] is True and e["active_process_limit"]==1
         and e["environment"]==ENV and e["exit_code"]==0 and e["worker_pid"]>0,
         "worker status or thread settings")
    must(0<worker_wall<=e["wall_time_s"]<=e["wall_limit_s"],"invalid timing")
    must(0<peak<=e["PeakPagefileUsage"]<=LIMIT and e["PeakWorkingSetSize"]>0
         and 0<e["PeakJobMemoryUsed"]<=e["process_and_job_commit_limit_bytes"]==LIMIT,
         "incomplete or over-budget commit receipt")


def verify_binding(data,proof_dir):
    """Bind the exact input report, independent reservation, audit and final JSON.

    This checks consistency and tamper evidence. A local hash is not a digital signature.
    """
    must(proof_dir is not None and proof_dir.is_dir(),"audit and reservation sidecars required")
    lock_path=proof_dir/"reservation.json"
    audit_path=proof_dir/"execution_audit.json"
    for path in (lock_path,audit_path):
        must(path.is_file() and not path.is_symlink() and path.resolve(strict=True)==path.absolute(),
             "missing or linked sidecar")
    lock=parse(lock_path.read_bytes())
    audit=parse(audit_path.read_bytes())
    must(canonical(audit)==canonical(data["execution_audit"]),"execution sidecar mismatch")
    must(_digest(audit["reservation_sha256"]) and audit["reservation_sha256"]==digest(lock_path),
         "reservation digest mismatch")
    required = {*POLICY,"schema","run_id","baseline_head","protocol_head","head","status",
                "input_fingerprint","permit_sha256","code_sha256","checkpoint_sha256",
                "provenance","input_manifest","wall_limit_s"}
    must(set(lock)==required and lock["status"]=="INCOMPLETE","wrong reservation inventory")
    must(all(canonical(data[k])==canonical(v) for k,v in lock.items() if k!="status"),
         "reservation and output disagree")
    bound=data["input_manifest"]
    must(_digest(data["input_fingerprint"]) and _digest(data["permit_sha256"]) and
         data["input_fingerprint"]==fingerprint(bound)==audit["input_fingerprint"]
         and data["permit_sha256"]==audit["permit_sha256"] and type(lock["wall_limit_s"]) is int
         and lock["wall_limit_s"]==audit["wall_limit_s"], "receipt fingerprint or deadline mismatch")
    platform=bound["environment"]
    image=platform["standalone_image_sha256"]
    must(_digest(image) and image==audit["standalone_image_sha256"] and
         all(platform[k] is True for k in ("windows","assertions","bytecode_disabled","file_digest",
                                           "win32job","win32process","win32event"))
         and type(platform["bits"]) is int and platform["bits"]==64 and platform["torch"]==TORCH,
         "runtime image or environment mismatch")
    expected = dict(run_id=JOB_ID,baseline_head=PIN,protocol_head=PREREG,manifest=MANIFEST,
                    repo=dict(head=data["head"],tree_pins=46+int(data["head"]==PREREG),
                              clean_tracked_tree=True),environment=platform,checkpoint_sha256=WEIGHTS,
                    code_sha256=data["code_sha256"],provenance=data["provenance"],
                    protocol_sha256=fingerprint(protocol()),
                    caps=dict(process_and_job_commit_limit_bytes=LIMIT,threads=4,active_process_limit=1,
                              maximum_new_fits=35,total_updates=44800,max_ambient_mapping_bytes=MAPPING))
    must(canonical(bound)==canonical(expected),"unrecognized or altered input report")


def check_parity(parity,archive):
    must(parity[FULL]==archive["parity"], "missing historical startup parity")
    a,b = parity[FULL],parity[FIRST]
    must(a["passed"] is True and b["passed"] is True and b["prefix_bitwise"] is True
         and b["tail_invariant"] is True and b["materialized_shape"]==[128,92,2560],
         "prefix evidence failed")
    for field in ("endpoint","seed","split","variant","batch_size","H128_sha256","sha256_x"):
        must(a[field]==b[field],"startup sample mismatch")
    for field in ("S_t_rel_diff","alpha_rel_diff","forward_max_abs","grad_rel_l2","tok_grad_rel_l2",
                  "absorb_coord_max_abs","absorb_logits_max_abs"):
        must(0<=b[field]<(1e-4 if "grad" in field else 1e-5),"numeric parity: "+field)


def validate_fit(f,record,row,archive,verify,counts):
    ep,v,s = f.endpoint,f.view,f.seed
    verify_associations(f,record,row)
    fit = record["fit"]
    must(all(type(value) is int for value in (record["seed"],record["input_rows"],fit["seed"],
          fit["n_params"],fit["total_steps"],record["peak_commit_so_far_bytes"],fit["calib"]["valid_token_count"])),
          "non-integer fit record")
    must(_positive_time(record["fit_wall_s"]) and type(fit["train_final_loss"]) in (int,float),
         "non-numeric fit measurements")
    must((record["seed"],record["variant"],record["design"],record["input_rows"])==
         (s,C25,f.design,WIDTHS[v]),"wrong fit identity")
    must(fit["seed"]==s and fit["endpoint"]==ep and fit["total_steps"]==1280
         and 0<=fit["train_final_loss"]<math.inf and 0<record["fit_wall_s"]<math.inf
         and 0<record["peak_commit_so_far_bytes"]<=LIMIT and HEX.fullmatch(record["reader_sha256"]),
         "bad fit completion")
    must(not any(record.get(k) or fit.get(k) for k in ("error","dropped","failed","failure")),
         "failed fit")
    cal = fit["calib"]
    must(cal["calib_split_id"]==TRAIN and cal["S_t"]>0 and cal["S_c"]>0 and cal["eps"]==1e-8
         and cal["raw_alpha"]==cal["S_t"]/max(cal["S_c"],cal["eps"])
         and cal["alpha"]==min(10.,max(1e-3,cal["raw_alpha"])),"calibration disagreement")
    tr = row["slices"][TRAIN]
    if v==DIRECT:
        must(ep==T and fit["config"]=="legacy_external_alpha" and fit["n_params"]==80706
             and math.isclose(fit["coord_scale"],cal["alpha"],rel_tol=1e-7)
             and record["train_tokens_sha256"]==tr["H_sha256"][C25]
             and fit["train_final_loss"]==fit["final_loss"] and cal["valid_token_count"]==4096*24,
             "wrong legacy diagnostic")
        must(("factorial" in record)==(s==SEEDS[0]),"unexpected factorial inventory")
        if s==SEEDS[0]:
            verify._factorial(record["factorial"],archive["factorial"])
            counts["factorials"]+=1
    else:
        must(fit["compact_bytes"]==BITS[v] and fit["train_projection"]=="associative_fp32"
             and fit["config"]=="S_absorb" and fit["cfg_flags"]==CFG and fit["use_coords"] is True
             and fit["n_params"]==(232193 if ep in (A,F) else 232322)
             and fit["out_dim"]==(1 if ep in (A,F) else 2) and fit["coord_scale"]==fit["effective_coord_scale"]==1.
             and cal["valid_token_count"]==tr["valid_rows"][v]
             and math.isclose(fit["absorbed_alpha"],cal["alpha"],rel_tol=1e-7), "incorrect reader")
        must([(p["epoch"],p["step"]) for p in fit["trajectory"]]==[(i,i*32) for i in (4,12,20,28,40)]
             and fit["trajectory"][-1]["last_batch_loss"]==fit["train_final_loss"],"trajectory mismatch")
        if ep in (A,P):
            must(fit["role_sha256"]==tr["roles"]["digest"],"role schedule not matched")
        else:
            must("role_sha256" not in fit, "spurious role labels")
    verify._scores(ep,row,record,counts)


def validate(data,archive,verify,proof_dir=None):
    must(data["schema"]=="phase2_v2j_a_v1" and data["status"]=="COMPLETE" and data["run_id"]==JOB_ID
         and data["head"] in (PIN,PREREG) and data["baseline_head"]==PIN and data["protocol_head"]==PREREG,
         "not a sealed V2-J A output")
    must(all(data[k]==v and type(data[k]) is type(v) for k,v in POLICY.items())
         and not any(data.get(k) for k in ("progress","errors","failed_fits","dropped_fits")),
         "policy or completion mismatch")
    must(canonical(data["protocol"])==canonical(protocol()) and data["torch_version"]==TORCH
         and type(data["threads"]) is int and data["device"]=="cpu"
         and data["threads"]==4 and data["checkpoint_sha256"]==WEIGHTS and data["U_sha256"]==U
         and data["beta_r"]==BETA and data["code_sha256"]==program_hashes()
         and data["reference_sha256"]==archive["provenance"]["raw_history_sha256"]
         and data["provenance"]==archive["provenance"] and HEX.fullmatch(data["permit_sha256"])
         and data["source_sha256"]==verify.rt.sources("screen"),"invalid provenance")
    must(set(data["orthogonality"])=={"global_recon_only","const_nuisance"} and
         all(r["passed"] and max(r["max_isometry_error"],r["max_cross_u_error"])<1e-4
             for r in data["orthogonality"].values()),"orthogonality")
    verify_body(data)
    receipt(data["execution_audit"],data["wall_time_s"],data["peak_private_memory_bytes"])
    verify_binding(data,proof_dir)
    pending=proof_dir/"phase2_v2j_a_cpu_audit.partial.json"
    final=proof_dir/"worker_complete.json"
    must(pending.exists()!=final.exists(),"ambiguous raw worker slot")
    worker=final if final.exists() else pending
    must(worker.is_file() and not worker.is_symlink() and worker.stat().st_nlink==1
         and worker.resolve(strict=True)==worker.absolute()
         and digest(worker)==data["execution_audit"]["worker_bytes_sha256"]
         and fingerprint(parse(worker.read_bytes()))==data["execution_audit"]["worker_body_sha256"],
         "worker sidecar mismatch")
    check_parity(data["factored_parity"],archive)
    counts = Counter()
    must(set(data["endpoints"])==set(SPLITS), "endpoint inventory")
    for ep,keys in SPLITS.items():
        row = data["endpoints"][ep]
        must(list(row["slices"])==[TRAIN,*keys], "unexpected split or order")
        for key,info in row["slices"].items():
            pin = archive["refs"][ep]["slices"][key]
            equal_slices(pin,info)
            must(all(type(z) is int for z in (info["seed"],info["pairs"],info["valid_rows"][FULL],
                 info["valid_rows"][FIRST])) and _digest(info["ordered_members_sha256"]),"slice counts")
            n = 4096 if key==TRAIN else 1024
            must(info["seed"]==DATA[key] and info["pairs"]==n//2 and set(info["H_sha256"])=={C25}
                 and info["signature_disjoint"] is True,"slice identity")
            for k in ("mask_sha256","coord92_sha256","mask92_sha256","member_order_sha256","targets_sha256"):
                must(HEX.fullmatch(info[k]), "missing hash: "+k)
            if key!=TRAIN:
                must(info["targets_sha256"]==fingerprint(info["targets"]) and
                     0<info["bf16_Ut_inverse"][C25]["relative_frobenius"]<.01,"inverse or labels")
            must(info["valid_rows"][FULL]-info["valid_rows"][FIRST]==24*n
                 and 0<info["valid_rows"][FIRST]<=92*n, "mask width mismatch")
            for v in (FULL,FIRST):
                for q in ("fp32","bf16"):
                    must(HEX.fullmatch(info["packet_sha256"][v][q]), "incomplete byte hashes")
        for v in WIDTHS:
            expected = {tag(v,s) for s in SEEDS} if v!=DIRECT or ep==T else set()
            must(set(row[v])==expected, "missing or extra fit")
        if ep in (A,P):
            must(row["reused_confirm5"]==[tag(FULL,s) for s in SEEDS]
                 and canonical(row[FULL])==canonical(archive["role"][ep]),"role reuse mismatch")
            for run in row[FULL].values():
                verify._fit(ep,run,row)
                verify._scores(ep,row,run,counts)
                counts["reused"]+=1
        for f in (f for f in fits() if f.endpoint==ep):
            validate_fit(f,row[f.view][f.tag],row,archive,verify,counts)
            counts["new_fits"]+=1
    must(counts == Counter(new_fits=35,reused=10,paired_vectors=610,orientation_records=240,
                            odd_records=80,factorials=1), "replay inventory mismatch")
    return dict(counts)
