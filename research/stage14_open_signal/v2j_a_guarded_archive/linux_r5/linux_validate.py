"""Tensor-free, member-by-member validator. Parent calls this before sealing."""
from __future__ import annotations

from collections import Counter
import math
from v2j_contract import (
    A,P,T,F,TRAIN,SPLITS,SEEDS,DATA,C25,FULL,FIRST,DIRECT,WIDTHS,BITS,CFG,
    U,BETA,WEIGHTS,PIN,PREREG,POLICY,ENV,LIMIT,TORCH,JOB_ID,HEX,
    must,canonical,equal_slices,protocol,fits,tag,fingerprint,parse,digest,MANIFEST,MAPPING,
)


def _positive_time(t):
    return type(t) in (int,float) and 0<t and (type(t) is int or math.isfinite(t))


def _digest(s):
    return type(s) is str and HEX.fullmatch(s) is not None


from v2j_associations import verify_associations,verify_body,worker_body
from linux_distribution import (regular,code_hashes,SCHEMA,CAPS,BACKEND,WHEEL_SHA,WHEEL)
import linux_control as ctl
import linux_guard as g
import errno

PROOF_FIELDS=("worker_pid","controller_pid","seccomp_filter","seccomp_arch","seccomp_api",
              "seccomp_bpf_sha256","threads_only","clone_flags_exact","clone3_errno",
              "fork_exec_errno","tsync","preimport_guard","rlimit_as_soft_bytes",
              "rlimit_as_hard_bytes","filter_count_before","filter_count_after","kill_on_parent_exit",
              "environment","startup","affinity")


def memory(d):
    for name in ("threads","vm_peak_bytes","vm_size_bytes","vm_hwm_bytes","vm_rss_bytes","max_rss_bytes"):
        must(type(d[name]) is int and d[name]>0,"invalid observation: "+name)
    must(d["vm_size_bytes"]<=d["vm_peak_bytes"]<=LIMIT and
         d["vm_rss_bytes"]<=d["vm_hwm_bytes"],"address space or RSS observation")


def receipt(data,action,folder):
    verify_body(data)
    e=data["execution_audit"]
    must(data["action"]==action and data["backend"]==e["backend"]==BACKEND
         and data["run_id"]==ctl.RUN_ID,"Linux backend identity")
    for name in ("worker_pid","controller_pid","exit_code","wall_limit_s","filter_count_before",
                 "filter_count_after","rlimit_as_soft_bytes","rlimit_as_hard_bytes","seccomp_api",
                 "seccomp_arch","clone_flags_exact","clone3_errno","fork_exec_errno"):
        must(type(e[name]) is int,"integer receipt field: "+name)
    must(type(data["wall_limit_s"]) is int and e["exit_code"]==0 and
         0<e["worker_pid"]!=e["controller_pid"]>0 and
         all(_positive_time(t) for t in (data["wall_time_s"],e["wall_time_s"],e["cpu_time_s"]))
         and data["wall_time_s"]<=e["wall_time_s"]<=e["wall_limit_s"]==data["wall_limit_s"],
         "invalid exit, PID, or wall deadline")
    must(e["environment"]==g.ENV and e["filter_count_after"]==e["filter_count_before"]+1
         and e["filter_count_before"]>=0 and e["rlimit_as_soft_bytes"]==e["rlimit_as_hard_bytes"]==LIMIT
         and e["clone_flags_exact"]==g.THREAD_FLAGS and e["clone3_errno"]==errno.ENOSYS
         and e["fork_exec_errno"]==errno.EPERM and e["seccomp_arch"]==0xc000003e
         and e["seccomp_api"]>=3 and _digest(e["seccomp_bpf_sha256"])
         and all(e[k] is True for k in ("tsync","preimport_guard","kill_on_parent_exit","threads_only",
                                        "seccomp_filter","parent_checked")),"guard proof incomplete")
    must(data["guard_fingerprint"]==fingerprint({k:e[k] for k in PROOF_FIELDS}),
         "worker and parent guard proof mismatch")
    memory(e["startup"])
    memory(data["native_resources"])
    memory(e)
    must(e["startup"]["threads"]==1 and 0<e["startup"]["vm_peak_bytes"]<=e["vm_peak_bytes"] and
         all(e[k]==data["native_resources"][k]
             for k in ("vm_peak_bytes","vm_size_bytes","vm_hwm_bytes","vm_rss_bytes","threads")),
         "memory records disagree")
    bound=data["input_manifest"]
    rt=bound["runtime"]
    must(len(e["affinity"])==4 and all(type(t) is int and t>=0 for t in e["affinity"])
         and sorted(set(e["affinity"]))==e["affinity"]==rt["cpus"]
         and data["code_sha256"]==rt["code_sha256"]==code_hashes()
         and data["input_fingerprint"]==e["input_fingerprint"]==fingerprint(bound),"runtime fingerprint")
    if action!="guard":
        must(rt["backend"]==BACKEND and rt["torch_wheel_name"]==WHEEL and rt["torch_wheel_sha256"]==WHEEL_SHA
             and rt["torch"]==TORCH and rt["python"].startswith("3.12.")
             and rt["environment"]==g.ENV and rt["source_manifest_sha256"]==MANIFEST and
             all(_digest(rt[k]) for k in ("python_sha256","dependencies_sha256","torch_record_sha256")),
             "runtime wheel or dependency fingerprint")
    for k in ("PeakWorkingSetSize","PeakJobMemoryUsed","PeakPagefileUsage","attached_suspended",
              "process_and_job_commit_limit_bytes","peak_private_memory_bytes"):
        must(k not in data and k not in e,"misleading Windows receipt in Linux result")
    lock=regular(folder/ctl.RESERVE)
    audit=regular(folder/ctl.AUDIT)
    raw=folder/"worker_complete.json"
    raw=regular(raw if raw.exists() else folder/ctl.PENDING)
    d=parse(lock.read_bytes())
    must(canonical(parse(audit.read_bytes()))==canonical(e) and e["reservation_sha256"]==digest(lock)
         and d["status"]=="INCOMPLETE" and all(canonical(data[k])==canonical(v)
             for k,v in d.items() if k!="status"),"audit or reservation mismatch")
    must(digest(raw)==e["worker_bytes_sha256"] and fingerprint(parse(raw.read_bytes()))==e["worker_body_sha256"],
         "worker sidecar changed")


def denial_checks(c):
    expected={"clone3":errno.ENOSYS,**{k:errno.EPERM for k in
              ("clone_invalid","execve","execveat","prlimit_write","parent_death_reset")}}
    must(canonical(c)==canonical(dict(probes=expected,thread_inherits_guard=True,fork_errno=errno.EPERM,
                                      real_thread_created=True,oversize_mmap_errno=errno.ENOMEM)),
         "negative guard probes failed")


def check_guard(data,folder):
    receipt(data,"guard",folder)
    denial_checks(data["checks"])
    must(data["execution_audit"]["permit_sha256"] is None,"unexpected permit")
    return dict(threads_only=True,historical_fits=0,network=False)


def check_smoke(data,runtime,folder):
    receipt(data,"smoke",folder)
    s=data["synthetic"]
    denial_checks(s["checks"])
    must(data["execution_audit"]["permit_sha256"] is None and
         canonical(data["input_manifest"])==canonical(dict(runtime=runtime,scope="smoke")),
         "smoke not bound to current manifest")
    expected=dict(scope="SYNTHETIC_ONLY",historical_fits=0,historical_updates=0,checkpoint_reads=0,
                  synthetic_updates=1,maximum_mapped_packet_bytes=MAPPING,compact_bytes=BITS[FULL],
                  torch_version=TORCH,torch_intra=4,torch_interop=1)
    must(canonical({k:s[k] for k in expected})==canonical(expected)
         and _positive_time(s["grad_norm"]) and _positive_time(s["synthetic_loss"]),
         "synthetic scope or numerical failure")
    for view in (FULL,FIRST):
        for q in ("fp32","bf16"):
            must(_digest(s["synthetic_packet_sha256"][view][q]) and _digest(s["outputs_sha256"][view+"/"+q]),
                 "synthetic output missing")
    must(len(set(s["outputs_sha256"].values()))==4 and
         set(s["resources"])=={"imports","compact_4096_mapped_and_owned","single_adamw_step","pre_mapping",
                              "one_materialized_1024","paired_eval","cleanup"},"synthetic phases")
    for point in s["resources"].values():
        memory(point)
        must(point["vm_peak_bytes"]<=data["execution_audit"]["vm_peak_bytes"],"peak not recorded")
    must(s["resources"]["one_materialized_1024"]["vm_size_bytes"]>=MAPPING,"mapped resource test missing")
    return expected


def check_admission(data,archive,verify,folder):
    receipt(data,"admit",folder)
    must(data["schema"]=="phase2_v2j_linux_admission_v1" and "permit_sha256" not in data
         and data["execution_audit"]["permit_sha256"] is None and data["endpoints"]=={}
         and type(data["historical_fits"]) is type(data["historical_updates"]) is int
         and data["historical_fits"]==data["historical_updates"]==0 and data["optimizer_forbidden"] is True
         and not any(k in data for k in ("progress","failure","scores","fit")),"not a zero-update admission")
    must(all(canonical(data[k])==canonical(value) for k,value in POLICY.items()) and
         data["baseline_head"]==PIN and data["protocol_head"]==PREREG and data["head"] in (PIN,PREREG)
         and data["U_sha256"]==U and canonical(data["beta_r"])==canonical(BETA)
         and data["checkpoint_sha256"]==WEIGHTS and data["provenance"]==archive["provenance"]
         and data["source_sha256"]==verify.rt.sources("screen") and
         data["reference_sha256"]==archive["provenance"]["raw_history_sha256"]
         and canonical(data["protocol"])==canonical(protocol()),"admission input mismatch")
    check_parity(data["factored_parity"],archive)
    pre=data["pre_admission"]
    expected={ep+"/"+k for ep in SPLITS for k in (TRAIN,*SPLITS[ep])}
    must(pre["passed"] is True and type(pre["historical_updates_before_admission"]) is int
         and pre["historical_updates_before_admission"]==0 and len(expected)==13
         and set(pre["slices"])==set(pre["summaries"])==expected,"incomplete admission inventory")
    for name in expected:
        ep,key=name.split("/")
        s=pre["summaries"][name]
        pin=archive["refs"][ep]["slices"][key]
        must(_digest(pre["slices"][name]) and all(canonical(s[k])==canonical(pin[k])
             for k in ("seed","pairs","sha256_x","coord_sha256")) and
             s["H_sha256"]==pin["H_sha256"][C25] and s["archived_fields"]==sorted(pin)
             and s["role_sha256"]==pin.get("roles",{}).get("digest")
             and s["historical_92_reference"] is False and s["archived_training_targets"] is False,
             "nonmatching archived slice")
        if key!=TRAIN:
            must(s["targets_sha256"]==fingerprint(pin["targets"]),"label mismatch")
        must(all(_digest(s[k]) for k in ("mask_sha256","targets_sha256","ordered_members_sha256",
                         "coord92_sha256","mask92_sha256")) and
             all(_digest(s["packet_sha256"][view][q]) for view in (FULL,FIRST)
                 for q in ("fp32","bf16")),"missing repeat check")
    return dict(verified_slices=13,historical_fits=0,historical_updates=0,optimizer_forbidden=True)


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
    must(type(record["rss_peak_so_far_bytes"]) is int and record["rss_peak_so_far_bytes"]>0,"missing fit RSS")
    fit = record["fit"]
    must(all(type(value) is int for value in (record["seed"],record["input_rows"],fit["seed"],
          fit["n_params"],fit["total_steps"],record["vm_peak_so_far_bytes"],fit["calib"]["valid_token_count"])),
          "non-integer fit record")
    must(_positive_time(record["fit_wall_s"]) and type(fit["train_final_loss"]) in (int,float),
         "non-numeric fit measurements")
    must((record["seed"],record["variant"],record["design"],record["input_rows"])==
         (s,C25,f.design,WIDTHS[v]),"wrong fit identity")
    must(fit["seed"]==s and fit["endpoint"]==ep and fit["total_steps"]==1280
         and 0<=fit["train_final_loss"]<math.inf and 0<record["fit_wall_s"]<math.inf
         and 0<record["vm_peak_so_far_bytes"]<=LIMIT and HEX.fullmatch(record["reader_sha256"]),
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
    must(data["schema"]==SCHEMA and data["status"]=="COMPLETE" and data["run_id"]==ctl.RUN_ID
         and data["head"] in (PIN,PREREG) and data["baseline_head"]==PIN and data["protocol_head"]==PREREG,
         "not a sealed V2-J A output")
    must(all(data[k]==v and type(data[k]) is type(v) for k,v in POLICY.items())
         and not any(data.get(k) for k in ("progress","errors","failed_fits","dropped_fits")),
         "policy or completion mismatch")
    must(canonical(data["protocol"])==canonical(protocol()) and data["torch_version"]==TORCH
         and type(data["threads"]) is int and data["device"]=="cpu"
         and data["threads"]==4 and data["checkpoint_sha256"]==WEIGHTS and data["U_sha256"]==U
         and data["beta_r"]==BETA and data["code_sha256"]==code_hashes()
         and data["reference_sha256"]==archive["provenance"]["raw_history_sha256"]
         and data["provenance"]==archive["provenance"] and HEX.fullmatch(data["permit_sha256"])
         and data["source_sha256"]==verify.rt.sources("screen"),"invalid provenance")
    must(set(data["orthogonality"])=={"global_recon_only","const_nuisance"} and
         all(r["passed"] and max(r["max_isometry_error"],r["max_cross_u_error"])<1e-4
             for r in data["orthogonality"].values()),"orthogonality")
    receipt(data,"run",proof_dir)
    bound=data["input_manifest"]
    rt=bound["runtime"]
    must(data["execution_audit"]["permit_sha256"]==data["permit_sha256"]
         and _digest(data["permit_sha256"]) and _digest(bound["smoke_sha256"])
         and _digest(bound["archived_protocol_sha256"]) and
         all(data["execution_audit"][k]==bound["smoke_guard"][k]
             for k in ("seccomp_api","seccomp_bpf_sha256")),"historical authority or smoke drift")
    expected=dict(runtime=rt,repo=dict(head=data["head"],tree_pins=46+int(data["head"]==PREREG),
                     clean_tracked_tree=True),baseline_head=PIN,protocol_head=PREREG,
                run_id=ctl.RUN_ID,backend=BACKEND,scope="historical_cpu_A_linux_only",
                checkpoint_sha256=WEIGHTS,provenance=data["provenance"],caps=CAPS,
                protocol_sha256=fingerprint(protocol()),archived_protocol_sha256=bound["archived_protocol_sha256"],
                smoke_sha256=bound["smoke_sha256"],smoke_guard=bound["smoke_guard"],
                admission_sha256=bound["admission_sha256"],admission_proof_sha256=bound["admission_proof_sha256"])
    must(_digest(bound["admission_sha256"]) and bound["admission_proof_sha256"]==
         fingerprint(data["pre_admission"]),"admission digest missing or altered")
    must(canonical(bound)==canonical(expected),"historical envelope changed")
    pre=data["pre_admission"]
    must(pre["passed"] is True and type(pre["historical_updates_before_admission"]) is int
         and pre["historical_updates_before_admission"]==0 and len(pre["slices"])==13,
         "incomplete historical admission")
    check_parity(data["factored_parity"],archive)
    counts = Counter()
    must(set(data["endpoints"])==set(SPLITS), "endpoint inventory")
    for ep,keys in SPLITS.items():
        row = data["endpoints"][ep]
        must(list(row["slices"])==[TRAIN,*keys], "unexpected split or order")
        for key,info in row["slices"].items():
            pin = archive["refs"][ep]["slices"][key]
            equal_slices(pin,info)
            must(pre["slices"][ep+"/"+key]==fingerprint(info) and _digest(info["ordered_members_sha256"])
                 and all(type(x) is int for x in (info["pairs"],info["seed"],info["valid_rows"][FULL],
                     info["valid_rows"][FIRST])),"replayed data not pre-admitted")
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
            must(row[f.view][f.tag]["vm_peak_so_far_bytes"]<=data["execution_audit"]["vm_peak_bytes"],"fit VM outside audit")
            counts["new_fits"]+=1
    must(counts == Counter(new_fits=35,reused=10,paired_vectors=610,orientation_records=240,
                            odd_records=80,factorials=1), "replay inventory mismatch")
    return dict(counts)
